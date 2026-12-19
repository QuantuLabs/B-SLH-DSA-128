"""Throughput model of the token-transfer example, from the measurements of `scripts/tps.sh`.

Usage: python3 scripts/tps_model.py RUN_DIR. Reads RUN_DIR/{devnet,load-*,speed}.jsonl when present and prints the
computed figures with their inputs. The limits are those of Agave 4.5.0-rc.1 (runtime/src/slot_params.rs, 200 ms slot
regime, raise_block_limits_to_100m) and of the Anza thread of 2026-12-16.
"""
import glob
import json
import os
import statistics
import sys

SLOT_S = 0.2                       # reduce_slot_time_to_200ms
MAINNET_SLOT_S = 0.217             # mainnet average on 18 December 2026 (getRecentPerformanceSamples)
BLOCK_CU = 30_000_000 * 100 // 60  # 50M cost units per block
ACCOUNT_CU = 12_000_000 * 100 // 60  # 20M per writable account per block
ENTRY_BYTES = 10_485_760           # max_entry_bytes_per_slot
DATA_SHREDS = 16_384               # max_data_shreds_per_slot
SHRED_PAYLOAD = 1203 - 88 - 32 - 6 * 20  # data shred payload, 32:32 chained Merkle batch, Ed25519-signed shreds
V1_TRANSFER_MESSAGE = 42 + 3 * 32 + (4 + 2 + 12)  # v1 message of a System transfer: fixed part, 3 addresses, 1 instruction
SIGNERS = {  # SIMD-0759 typed signer: scheme (1) + bump (1) + public key + signature
    "ML-DSA-44": 1 + 1 + 1312 + 2420,
    "SLH-DSA-128s": 1 + 1 + 32 + 7856,
    "Falcon-512": 1 + 1 + 897 + 666,
    "B34_37C": 1 + 1 + 32 + 3692,
}
ANZA = {"ML-DSA-44": 21_000, "SLH-DSA-128s": 11_000, "Falcon-512": 18_400}


def rows(path):
    with open(path) as f:
        return [json.loads(line) for line in f if line.strip()]


def lane(r, name):
    return next((x for x in r.get("results", []) if x["lane"] == name), None)


def med(v):
    return statistics.median(v) if v else 0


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
    b, ml = SIGNERS["B34_37C"] + V1_TRANSFER_MESSAGE, SIGNERS["ML-DSA-44"] + V1_TRANSFER_MESSAGE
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


def devnet(run):
    p = os.path.join(run, "devnet.jsonl")
    if not os.path.exists(p):
        p = os.path.join(run, "devnet-rehearsal.jsonl")
        if not os.path.exists(p):
            return None
    rs = rows(p)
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
                print(f"| {r['oversized']} + account creation | not sent: {json.dumps(r['rpc'].get('error', r['rpc']))[:90]} |"
                      f" | {r['tx_bytes']} | | | | | | | | |")
            continue
        e = c.get("extra") or {}
        print(f"| {what} | {e.get('signature', '')} | {e.get('slot', '')} | {r.get('tx_bytes', '')} | {c['cu']} |"
              f" {l['cu'] if l else ''} | {e.get('cost_units', '')} | {e.get('fee', '')} | {r.get('cu_limit', '')} |"
              f" {r.get('loaded_limit', '')} | {e.get('confirm_ms', '')} | {json.dumps(c.get('err')) if c.get('err') else ''} |")
        if "group" in r and r["group"] in ("transfer", "ata_2tx") and not c.get("err"):
            per_op.setdefault(r["op"], []).append((r["tx_bytes"], c["cu"], e.get("cost_units") or 0, e.get("fee") or 0,
                                                   e.get("confirm_ms") or 0))
        if r.get("setup", "").startswith("ed25519"):
            base.setdefault(r["setup"].rsplit(" ", 1)[0], []).append((r["tx_bytes"], c["cu"], e.get("cost_units") or 0,
                                                                       e.get("fee") or 0))
    print()
    return label, per_op, base


def ceilings(found):
    if not found:
        return
    label, per_op, base = found
    print(f"## Today's network, verified by a program (computed from the {label} figures)\n")
    print(f"Limits: {BLOCK_CU:,} cost units per block, then twice that, and {ACCOUNT_CU:,} per writable account (block),"
          f" {ENTRY_BYTES:,} entry bytes and {DATA_SHREDS:,} data shreds per slot; slots of {SLOT_S * 1000:.0f} ms (nominal)"
          f" and {MAINNET_SLOT_S * 1000:.0f} ms (mainnet average); votes are not in blocks (Alpenglow).\n")
    print("| transfer | bytes | CU | cost units | per block by CU | by entry bytes | by data shreds | binding |"
          f" TPS at {SLOT_S * 1000:.0f} ms | at {MAINNET_SLOT_S * 1000:.0f} ms | per block, CU limit doubled | binding |"
          f" TPS at {SLOT_S * 1000:.0f} ms | at {MAINNET_SLOT_S * 1000:.0f} ms | fee (lamports) | CU / Ed25519 | cost / Ed25519 |")
    print("|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---|---:|---:|---:|---:|---:|")
    ed = {k: (med([x[1] for x in v]), med([x[2] for x in v])) for k, v in base.items()}
    for op, v in per_op.items():
        b, cu, cost, fee = max(x[0] for x in v), med([x[1] for x in v]), med([x[2] for x in v]), med([x[3] for x in v])
        limits = {"block CU": int(BLOCK_CU // cost) if cost else 0, "entry bytes": ENTRY_BYTES // b,
                  "data shreds": DATA_SHREDS * SHRED_PAYLOAD // b}
        binding = min(limits, key=limits.get)
        doubled = dict(limits, **{"block CU": int(2 * BLOCK_CU // cost) if cost else 0})
        binding2 = min(doubled, key=doubled.get)
        n, n2 = limits[binding], doubled[binding2]
        ref = ed.get("ed25519 " + op)
        ratios = f"{cu / ref[0]:,.0f} | {cost / ref[1]:.1f}" if ref else " | "
        print(f"| {op} | {b:,} | {cu:,.0f} | {cost:,.0f} | {limits['block CU']:,} | {limits['entry bytes']:,} |"
              f" {limits['data shreds']:,} | {binding} | {n / SLOT_S:,.0f} | {n / MAINNET_SLOT_S:,.0f} | {n2:,} | {binding2} |"
              f" {n2 / SLOT_S:,.0f} | {n2 / MAINNET_SLOT_S:,.0f} | {fee:,.0f} | {ratios} |")
    for k, v in base.items():
        b, cost = max(x[0] for x in v), med([x[2] for x in v])
        print(f"| {k} (baseline) | {b:,} | {med([x[1] for x in v]):,.0f} | {cost:,.0f} | {BLOCK_CU // cost:,.0f} |"
              f" {ENTRY_BYTES // b:,} | {DATA_SHREDS * SHRED_PAYLOAD // b:,} | | | | | | | | {med([x[3] for x in v]):,.0f} | 1 | 1 |")
    one = max((med([x[2] for x in v]) for v in per_op.values()), default=0)
    if one:
        print(f"\nOne wallet (its state account is written by each of its transfers): at most {ACCOUNT_CU // one:,.0f}"
              f" transfers per block, {ACCOUNT_CU // one / SLOT_S:,.0f} per second.\n")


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
        if not s:
            continue
        tag = os.path.basename(p)[5:-6]
        limit = 2 * BLOCK_CU if "raised" in tag else BLOCK_CU
        dp = datapoints(os.path.join(run, f"validator-{tag}.datapoints"))
        full = [r for r in rs if "block" in r and r.get("cost_units", 0) >= 0.9 * limit]
        n = len(full)
        mean = lambda key: statistics.mean([r[key] for r in full]) if full else 0
        shreds = [dp.get(r["block"], {}).get("broadcast-process-shreds-stats.num_data_shreds", 0) for r in full]
        data = [dp.get(r["block"], {}).get("broadcast-process-shreds-stats.data_bytes", 0) for r in full]
        retried = sum(dp.get(r["block"], {}).get("banking_stage_scheduler_slot_counts.num_retryable", 0) for r in full)
        per_block = mean("ours_ok")
        txs = mean("txs")
        sh = statistics.mean(shreds) if shreds else 0
        print(f"| {tag} | {limit:,} | {s['slot_ms']:.0f} | {s['transactions']:,} | {s.get('send_rate', 0):,.0f} |"
              f" {s['landed_ok']:,} | {s['landed_failed']:,} | {n} | {per_block:,.0f} ({txs:,.0f} with failed) |"
              f" {mean('cost_units'):,.0f} | {sh:,.0f} | {sh / txs if txs else 0:.2f} |"
              f" {sum(data) / sum(shreds) if sum(shreds) else 0:,.0f} | {retried:,} |"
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
    run = sys.argv[1]
    anza_model()
    speed(run)
    ceilings(devnet(run))
    load(run)
