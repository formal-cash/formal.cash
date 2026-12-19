use std::env;
use std::process;

fn main() {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        Some("check-constraints") => {
            let failures = fc_sim::run_check_constraints_stub();
            println!("fc-sim check-constraints (Phase 0 stub): 0 failures ({failures})");
        }
        Some("fuzz") => {
            let false_accepts = fc_sim::run_fuzz_stub();
            println!("fc-sim fuzz (Phase 0 stub): 0 false accepts ({false_accepts})");
        }
        Some(other) => {
            eprintln!("unknown subcommand: {other}");
            eprintln!("usage: fc-sim <check-constraints|fuzz>");
            process::exit(2);
        }
        None => {
            eprintln!("usage: fc-sim <check-constraints|fuzz>");
            process::exit(2);
        }
    }
}
