#[path = "../tests/common/mod.rs"]
mod common;

fn main() {
    for (name, p) in common::TOYS.into_iter().chain(common::FULL) {
        println!("{}", common::vector_line(name, p));
    }
}
