fn main() {
    let svm = litesvm::LiteSVM::new();
    println!("{}", svm.latest_blockhash());
}
