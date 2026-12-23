# aizelin-matching

[Français](README.fr.md) · **English**

Aizelin project 7: proved order-matching engine (limit order book, price-time priority). Scoping: [docs/cadrage.en.md](docs/cadrage.en.md). License: [Apache-2.0](LICENSE).

## Status
- `spec/Matching.v`: functional specification (`step`, `run`) and proofs, axiom-free: book invariant (sorting, quantities, identifiers, no crossing), quantity conservation, price-time priority, cancellation. `spec/Priority.v`: per-order conservation, strict priority, maker price, exhaustion by a market order. `spec/Capacity.v`: fixed-capacity specification (`step_cap`, `run_cap`). `spec/TestMatching.v`: computed scenarios.
- `src/`, `proofs/`: bedrock2 code for matching, insertion, cancellation, the `book_step` glue and the `book_run` event sequence, proved to refine `match_`, `insert`, `rm`, `step_cap` and `run_cap`, full sides included (axiom-free); compiled to RV32IM (1,493 instructions, 5,972 bytes): [docs/implantation.en.md](docs/implantation.en.md).
- Execution: cross-check under QEMU RV32IM and on the Aizelin RTL (Verilator, complete system), identical to the specification on 4,000 events, with `book_step` and with `book_run` in batches of 10 (`tools/match-test`, `tools/match-rtl`).

## Building
- Specification: `bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`).
- Implementation and proofs: `bash scripts/build-impl.sh` (fiat-crypto already built, variable `F`).
- Documentation: `python3 scripts/check-docs.py`.

## Limits
Fixed book capacity (a limit order is refused when its side is full), 32-bit bounds, compiler correctness theorem not instantiated (the theorems do not cover the binary), hardware execution tested rather than proved: see [docs/implantation.en.md](docs/implantation.en.md#limits).

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
