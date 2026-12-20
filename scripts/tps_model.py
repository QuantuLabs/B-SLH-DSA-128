"""Throughput model of the token-transfer example, from the measurements of `scripts/tps.sh`.

Usage: python3 scripts/tps_model.py [RUN_DIR]. Reads the published measurements and optional run files. Prints the
computed figures with their inputs. The limits are those of Agave 4.5.0-rc.1 (runtime/src/slot_params.rs, 200 ms slot
regime, raise_block_limits_to_100m) and of the Anza thread of 2026-12-16.
"""
import glob
import json
import os
import sys
from statistics import mean as avg, median_high as med

SLOT_S = 0.2                       # reduce_slot_time_to_200ms
MAINNET_SLOT_S = 0.217             # mainnet average on 18 December 2026 (getRecentPerformanceSamples)
BLOCK_CU = 30_000_000 * 100 // 60  # 50M cost units per block
ACCOUNT_CU = 12_000_000 * 100 // 60  # 20M per writable account per block
ENTRY_BYTES = 10_485_760           # max_entry_bytes_per_slot
DATA_SHREDS = 16_384               # max_data_shreds_per_slot
SHRED_PAYLOAD = 1203 - 88 - 32 - 6 * 20  # data shred payload, 32:32 chained Merkle batch, Ed25519-signed shreds
V1_TRANSFER_MESSAGE = 42 + 8 + 3 * 32 + (4 + 2 + 12)  # fixed, both limits, addresses, System transfer
SIGNERS = {  # SIMD-0759 typed signer: scheme (1) + bump (1) + public key + signature
    "ML-DSA-44": 1 + 1 + 1312 + 2420,
    "SLH-DSA-128s": 1 + 1 + 32 + 7856,
    "Falcon-512": 1 + 1 + 897 + 666,
    "B_SLH_DSA_128": 1 + 1 + 32 + 3692,
}
ANZA = {"ML-DSA-44": 21_000, "SLH-DSA-128s": 11_000, "Falcon-512": 18_400}


def rows(path):
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def lane(r, name):
    return next((x for x in r.get("results", []) if x["lane"] == name), None)


def anza_model():
    print("## Native signatures, Anza's model (computed)\n")
    print(f"TPS = {DATA_SHREDS} data shreds x {SHRED_PAYLOAD} B / transfer bytes / {SLOT_S} s;"
          f" transfer = typed signer + {V1_TRANSFER_MESSAGE} B v1 message.\n")
    print("| scheme | transfer B | model TPS | Anza TPS | model / Anza |")
    print("|---|---:|---:|---:|---:|")
    for name, signer in SIGNERS.items():
        b = signer + V1_TRANSFER_MESSAGE
        payload = SHRED_PAYLOAD - (666 - 64 if name == "Falcon-512" else 0)  # Falcon run: Falcon-signed shreds
        tps = DATA_SHREDS * payload / b / SLOT_S
        a = ANZA.get(name)
        print(f"| {name} | {b:,} | {tps:,.0f} | {a:,} | {tps / a:.3f} |" if a else f"| {name} | {b:,} | {tps:,.0f} | | |")
    b, ml = SIGNERS["B_SLH_DSA_128"] + V1_TRANSFER_MESSAGE, SIGNERS["ML-DSA-44"] + V1_TRANSFER_MESSAGE
    print(f"\nFalcon-512: the run of 2026-12-01 also signed shreds with Falcon-512; the row assumes each data shred carried"
          f" a 666-B signature instead of 64 B, leaving {SHRED_PAYLOAD - 602} B of entries per shred.")
    print(f"Scaled from Anza's ML-DSA-44 ceiling by bytes: {ANZA['ML-DSA-44']:,} x {ml:,} / {b:,} = "
          f"{ANZA['ML-DSA-44'] * ml / b:,.0f} TPS.\n")


def speed(run):
    p = os.path.join(run, "speed.jsonl")
    if not os.path.exists(p):
        return
    print("## Native verification on this machine (measured locally)\n")
    print("| scheme | implementation | us per verification (1 core, CPU time) | verifications/s all cores (wall) |"
          " cores needed for 21k TPS | load |")
    print("|---|---|---:|---:|---:|---|")
    for r in rows(p):
        us = r["one_core"]["us_per_verification"]
        print(f"| {r['scheme']} | {r['impl']} | {us:.1f} | {r['all_cores']['per_wall_s']:,.0f} |"
              f" {21_000 * us / 1e6:.2f} | {r['load_before']:.1f}-{r['load_after']:.1f} |")
    print()


def rpc_outcome(rpc):
    if rpc.get("result"):
        return f"accepted submission (unconfirmed): {rpc['result']}"
    message = (rpc.get("error") or {}).get("message", "")
    kind = "size rejection" if "too large" in message.lower() else "other RPC error"
    return f"{kind}: {message}"


def positive(value):
    return type(value) is int and value > 0


def published_local(rs):
    ops = ("sol", "transfer", "transfer_checked", "t22_transfer", "t22_transfer_checked", "t22_fee", "t22_hook", "t22_memo")
    local = []
    for op in ops:
        sample = [r for r in rs if r.get("set") == "B_SLH_DSA_128" and r.get("op") == op]
        summaries = [r for r in sample if r.get("summary") == "transfer"]
        if len(summaries) != 1 or not positive(summaries[0].get("cases")):
            raise ValueError(f"transfer {op}: missing or empty summary")
        summary = summaries[0]
        cases = [lane(r, "chain") for r in sample if r.get("group") == "transfer"]
        if len(cases) != summary["cases"] or any(not c or c.get("err", True) is not None for c in cases):
            raise ValueError(f"transfer {op}: missing or failed cases")
        if not positive(summary.get("cost_units_median")) or any(
                not positive((c.get("extra") or {}).get("cost_units")) for c in cases):
            raise ValueError(f"transfer {op}: expected positive cost units")
        rows_b = {r.get("tx_bytes") for r in sample if r.get("group") == "transfer"}
        if (med([c["extra"]["cost_units"] for c in cases]) != summary["cost_units_median"]
                or med([c.get("cu") for c in cases]) != summary.get("cu_median") or rows_b != {summary.get("tx_bytes")}):
            raise ValueError(f"transfer {op}: summary disagrees with its cases")
        local.append(summary)
    print("## B_SLH_DSA_128, localnet.jsonl (upper medians, independent writable accounts)\n")
    print("| Transfer | Bytes | Compute units | Cost units | Per block, 50M | Per second | Per block, 100M | Per second |")
    print("| --- | --- | --- | --- | --- | --- | --- | --- |")
    names = {"sol": "SOL", "transfer": "SPL Token `Transfer`", "transfer_checked": "SPL Token `TransferChecked`"}
    for r in local:
        cost = r["cost_units_median"]
        n, m = BLOCK_CU // cost, 2 * BLOCK_CU // cost
        print(f"| {names.get(r['op'], r['op'])} | {r['tx_bytes']:,} | {r['cu_median']:,} | {cost:,} | {n:,} |"
              f" {n / SLOT_S:,.0f} / {n / MAINNET_SLOT_S:,.0f} | {m:,} | {m / SLOT_S:,.0f} / {m / MAINNET_SLOT_S:,.0f} |")
    print("\nOne wallet, localnet estimates per block and per second at 200 ms / 217 ms:")
    for r in local:
        wallet(r["op"], r["cost_units_median"])


def published_devnet(rs):
    required = {("transfer", op): list(range(10))
                for op in ("sol", "transfer", "transfer_checked", "t22_transfer_checked", "t22_fee")}
    required["ata_2tx", "transfer"] = [0, 2, 4, 6, 8]
    required["ata_2tx", "transfer_checked"] = [1, 3, 5, 7, 9]
    samples = {}
    for (group, op), cases in required.items():
        sample = [r for r in rs if r.get("what") == group and r.get("op") == op and r.get("set") == "B_SLH_DSA_128"]
        if sorted(r.get("case", -1) for r in sample) != cases or any(r.get("err", True) is not None for r in sample):
            raise ValueError(f"{group} {op}: missing, duplicate or failed cases")
        if not all(positive(r.get("cost_units")) for r in sample):
            raise ValueError(f"{group} {op}: expected positive cost units")
        samples[group, op] = sample
    print("\nB_SLH_DSA_128, devnet.jsonl (upper medians by sample and operation):")
    for r in rs:
        if "oversized" in r:
            print(f"{r['oversized']} + account creation: {rpc_outcome(r['rpc'])}")
    for (group, op), sample in samples.items():
        print(f"{group} {op} (n={len(sample)}): {sample[0]['tx_bytes']:,} bytes, "
              f"{med([r['cu'] for r in sample]):,} CU, {med([r['cost_units'] for r in sample]):,} cost units")
    print()


def published():
    directory = os.path.join(os.path.dirname(__file__), "..", "examples", "token-transfer")
    ok = True
    for name, show in (("localnet.jsonl", published_local), ("devnet.jsonl", published_devnet)):
        path = os.path.join(directory, name)
        try:
            rs = rows(path)
            for r in rs:
                if "failure" in r:
                    reason = str(r["failure"]).split("\n", 1)[0]
                    raise ValueError(f"failed capture: {reason}")
            show(rs)
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as e:
            print(f"{path}: B_SLH_DSA_128 published results unavailable: {e}", file=sys.stderr)
            ok = False
    return ok


def wallet(op, cost):
    n = ACCOUNT_CU // cost
    print(f"{op}: {n:,} per block, {n / SLOT_S:,.0f} / {n / MAINNET_SLOT_S:,.0f} per second")


def devnet(run):
    p = os.path.join(run, "devnet.jsonl")
    if not os.path.exists(p):
        p = os.path.join(run, "devnet-rehearsal.jsonl")
        if not os.path.exists(p):
            return None
    rs = rows(p)
    if any("what" in r for r in rs) and not any("results" in r for r in rs):
        print(f"{p}: landed export, raw run estimates require client records.")
        return None
    label = "measured on devnet" if p.endswith("devnet.jsonl") else "rehearsal on the local validator"
    print(f"## Transactions ({label}; {os.path.basename(p)})\n")
    print("| what | signature | slot | bytes | CU | LiteSVM CU | cost units | fee | CU limit | loaded limit | confirm ms | error |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|")
    per_op, base = {}, {}
    for r in rs:
        what = r.get("setup") or (r.get("negative") and f"{r['op']} {r['negative']}") or (
            "group" in r and "case" in r and f"{r['group']} {r['op']} {r['case']}")
        c, l = lane(r, "chain"), lane(r, "litesvm")
        if not what or not c:
            if "oversized" in r:
                print(f"| {r['oversized']} + account creation | {rpc_outcome(r['rpc'])} |"
                      f" | {r['tx_bytes']} | | | | | | | | |")
            continue
        e = c.get("extra") or {}
        print(f"| {what} | {e.get('signature', '')} | {e.get('slot', '')} | {r.get('tx_bytes', '')} | {c['cu']} |"
              f" {l['cu'] if l else ''} | {e.get('cost_units', '')} | {e.get('fee', '')} | {r.get('cu_limit', '')} |"
              f" {r.get('loaded_limit', '')} | {e.get('confirm_ms', '')} | {json.dumps(c.get('err')) if c.get('err') else ''} |")
        if not positive(e.get("cost_units")) or e.get("fee") is None:
            print(f"{p}: missing or invalid cost or fee for {what}, excluded from estimates", file=sys.stderr)
            continue
        if r.get("group") in ("transfer", "ata_2tx") and not c.get("err"):
            per_op.setdefault((r["group"], r["op"]), []).append((r["tx_bytes"], c["cu"], e["cost_units"], e["fee"]))
        if r.get("setup", "").startswith("ed25519"):
            base.setdefault(r["setup"].rsplit(" ", 1)[0], []).append((r["tx_bytes"], c["cu"], e["cost_units"], e["fee"]))
    print()
    if not per_op:
        print(f"{p}: no usable raw transfer records", file=sys.stderr)
        return None
    return label, per_op, base


def ceilings(found):
    if not found:
        return
    label, per_op, base = found
    print(f"## Today's network, verified by a program (computed from the {label} figures)\n")
    print("Upper medians by sample and operation. Aggregate rates assume independent writable accounts.")
    print(f"Limits: {BLOCK_CU:,} cost units per block, then twice that, and {ACCOUNT_CU:,} per writable account (block),"
          f" {ENTRY_BYTES:,} entry bytes and {DATA_SHREDS:,} data shreds per slot; slots of {SLOT_S * 1000:.0f} ms (nominal)"
          f" and {MAINNET_SLOT_S * 1000:.0f} ms (mainnet average); votes are not in blocks (Alpenglow).\n")
    print("| transfer | bytes | CU | cost units | per block by CU | by entry bytes | by data shreds | binding |"
          f" TPS at {SLOT_S * 1000:.0f} ms | at {MAINNET_SLOT_S * 1000:.0f} ms | per block, CU limit doubled | binding |"
          f" TPS at {SLOT_S * 1000:.0f} ms | at {MAINNET_SLOT_S * 1000:.0f} ms | fee (lamports) | CU / Ed25519 | cost / Ed25519 |")
    print("|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---|---:|---:|---:|---:|---:|")
    ed = {k: (med([x[1] for x in v]), med([x[2] for x in v])) for k, v in base.items()}
    wallet_costs = []
    for (group, op), v in per_op.items():
        b, cu, cost, fee = max(x[0] for x in v), med([x[1] for x in v]), med([x[2] for x in v]), med([x[3] for x in v])
        limits = {"block CU": int(BLOCK_CU // cost) if cost else 0, "entry bytes": ENTRY_BYTES // b,
                  "data shreds": DATA_SHREDS * SHRED_PAYLOAD // b}
        binding = min(limits, key=limits.get)
        doubled = dict(limits, **{"block CU": int(2 * BLOCK_CU // cost) if cost else 0})
        binding2 = min(doubled, key=doubled.get)
        n, n2 = limits[binding], doubled[binding2]
        ref = ed.get("ed25519 " + op)
        ratios = f"{cu / ref[0]:,.0f} | {cost / ref[1]:.1f}" if ref else " | "
        wallet_costs.append((f"{group} {op}", cost))
        print(f"| {group} {op} | {b:,} | {cu:,.0f} | {cost:,.0f} | {limits['block CU']:,} | {limits['entry bytes']:,} |"
              f" {limits['data shreds']:,} | {binding} | {n / SLOT_S:,.0f} | {n / MAINNET_SLOT_S:,.0f} | {n2:,} | {binding2} |"
              f" {n2 / SLOT_S:,.0f} | {n2 / MAINNET_SLOT_S:,.0f} | {fee:,.0f} | {ratios} |")
    for k, v in base.items():
        b, cost = max(x[0] for x in v), med([x[2] for x in v])
        print(f"| {k} (baseline) | {b:,} | {med([x[1] for x in v]):,.0f} | {cost:,.0f} | {BLOCK_CU // cost:,.0f} |"
              f" {ENTRY_BYTES // b:,} | {DATA_SHREDS * SHRED_PAYLOAD // b:,} | | | | | | | | {med([x[3] for x in v]):,.0f} | 1 | 1 |")
    print("\nOne wallet, estimates per block and per second at 200 ms / 217 ms:")
    for name, cost in wallet_costs:
        wallet(name, cost)


def datapoints(path):
    """Fields of the validator's `cost_tracker_stats`, `broadcast-process-shreds-stats` and scheduler datapoints, by slot."""
    by_slot = {}
    if not os.path.exists(path):
        return by_slot
    for line in open(path):
        name, _, rest = line.partition("datapoint: ")[2].partition(" ")
        name = name.split(",")[0]
        if name not in ("cost_tracker_stats", "broadcast-process-shreds-stats", "banking_stage_scheduler_slot_counts"):
            continue
        f = {}
        for kv in rest.split():
            k, _, v = kv.partition("=")
            if v.endswith("i") and v[:-1].lstrip("-").isdigit():
                f[k] = int(v[:-1])
        slot = f.get("bank_slot", f.get("slot"))
        by_slot.setdefault(slot, {}).update({f"{name}.{k}": v for k, v in f.items()})
    return by_slot


def load(run):
    files = sorted(glob.glob(os.path.join(run, "load-*.jsonl")))
    if not files:
        return
    print("## Sustained rate on one local validator (measured locally; one node on a laptop, not a network)\n")
    print("Full blocks: blocks whose cost reached 90% of the block limit. TPS at 200 ms = transfers per full block / 0.2 s.\n")
    print("| run | block limit | slot ms | tx sent | sent per s | landed ok | failed | full blocks |"
          " transfers per full block | cost units per full block | data shreds per full block | shreds per transfer |"
          f" entry bytes per shred | retried (did not fit) | TPS at the local slot | TPS at {SLOT_S * 1000:.0f} ms |"
          f" TPS at {MAINNET_SLOT_S * 1000:.0f} ms | load |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|")
    for p in files:
        rs = rows(p)
        s = next((r for r in rs if r.get("summary") == "load"), None)
        if (not s or not s.get("complete", True) or s.get("missing_blocks") or s.get("not_seen")
                or s["transactions"] != s["landed_ok"] + s["landed_failed"]):
            print(f"{p}: incomplete run excluded", file=sys.stderr)
            continue
        tag = os.path.basename(p)[5:-6]
        limit = 2 * BLOCK_CU if "raised" in tag else BLOCK_CU
        dp = datapoints(os.path.join(run, f"validator-{tag}.datapoints"))
        full = [r for r in rs if "block" in r and r.get("cost_units", 0) >= 0.9 * limit]
        n = len(full)
        mean = lambda key: avg([r[key] for r in full]) if full else 0
        def total(key):
            values = [dp.get(r["block"], {}).get(key) for r in full]
            return sum(values) if values and None not in values else None

        shreds = total("broadcast-process-shreds-stats.num_data_shreds")
        data = total("broadcast-process-shreds-stats.data_bytes")
        retried = total("banking_stage_scheduler_slot_counts.num_retryable")
        per_block = mean("ours_ok")
        txs = mean("txs")
        sh = f"{shreds / n:,.0f}" if shreds is not None else "missing"
        ratio = f"{shreds / (n * txs):.2f}" if shreds is not None and txs else "missing"
        payload = f"{data / shreds:,.0f}" if shreds and data is not None else "missing"
        retries = f"{retried:,}" if retried is not None else "missing"
        print(f"| {tag} | {limit:,} | {s['slot_ms']:.0f} | {s['transactions']:,} | {s.get('send_rate', 0):,.0f} |"
              f" {s['landed_ok']:,} | {s['landed_failed']:,} | {n} | {per_block:,.0f} ({txs:,.0f} total in block) |"
              f" {mean('cost_units'):,.0f} | {sh} | {ratio} |"
              f" {payload} | {retries} |"
              f" {per_block / s['slot_ms'] * 1000:,.0f} | {per_block / SLOT_S:,.0f} | {per_block / MAINNET_SLOT_S:,.0f} |"
              f" {s['load_avg'][0]:.1f}-{s['load_avg'][1]:.1f} |")
    print()
    for p in files:
        rs = rows(p)
        tag = os.path.basename(p)[5:-6]
        print(f"{tag} blocks holding transfers of the run (slot: transactions, of which ours ok, cost units, bytes):")
        print("  " + "; ".join(f"{r['block']}: {r['txs']}, {r['ours_ok']}, {r['cost_units']:,}, {r['bytes']:,}"
                               for r in rs if "block" in r and r.get("ours")))
        f = next((r for r in rs if "fails" in r), None)
        if f and f["fails"]:
            ws = {}
            for x in f["fails"]:
                ws.setdefault(x["wallet"], []).append(x["nonce"])
            print(f"  failed: {len(ws)} wallets, first failed nonce per wallet: "
                  + ", ".join(f"{w}:{min(v)}" for w, v in sorted(ws.items())))
    print()


if __name__ == "__main__":
    ok = published()
    anza_model()
    if len(sys.argv) > 1:
        run = sys.argv[1]
        speed(run)
        ceilings(devnet(run))
        load(run)
    sys.exit(0 if ok else 1)
