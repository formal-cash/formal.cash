# All recipes work without just via `python3 scripts/dev.py <tier>`.
default:
    @just --list

fast:
    python3 scripts/dev.py fast

formal:
    python3 scripts/dev.py formal

sim:
    python3 scripts/dev.py sim

prove:
    python3 scripts/dev.py prove

zcash:
    python3 scripts/dev.py zcash
