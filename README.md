<div align="center">

# aizelin-matching

[Français](README.fr.md) · **English**

**An order-matching engine, proved in Rocq.**<br/>
Price first, then time; quantities are conserved; the book never crosses.

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[How it works](#how-it-works) · [Status](#status) · [Building](#building) · [Limits](#limits)

</div>

---

## How it works

<p align="center">
  <img alt="aizelin-matching: orders go to a specification proved to respect price-time priority and conserve quantities; the bedrock2 code is proved to refine it; the binary is not covered by the theorems" src="docs/img/how-it-works.en.svg" width="640">
</p>

## Status
- `spec/Matching.v`: functional specification (`step`, `run`) and proofs, axiom-free: book invariant (sorting, quantities, identifiers, no crossing), quantity conservation, price-time priority, cancellation. `spec/Priority.v`: per-order conservation on the consumed side, strict priority, maker price, exhaustion by a market order. `spec/Capacity.v`: fixed-capacity specification (`step_cap`, `run_cap`). `spec/TestMatching.v`: computed scenarios.
- `src/`, `proofs/`: bedrock2 code for matching, insertion, cancellation, the `book_step` glue and the `book_run` event sequence, proved to refine `match_`, `insert`, `rm`, `step_cap` and `run_cap`, full sides included (axiom-free); compiled to RV32IM (1,493 instructions, 5,972 bytes): [docs/implantation.en.md](docs/implantation.en.md).
- Execution: cross-check under QEMU RV32IM and on the Aizelin RTL (Verilator, complete system), identical to a Python rewrite of the specification on 4,000 events, with `book_step` and with `book_run` in batches of 10 (`tools/match-test`, `tools/match-rtl`).

## Building
- Specification: `bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`).
- Implementation and proofs: `bash scripts/build-impl.sh` (fiat-crypto already built, variable `F`).
- Documentation: `python3 scripts/check-docs.py`.

## Limits
Fixed book capacity (a limit order is refused when its side is full), 32-bit bounds, compiler correctness theorem not instantiated (the theorems do not cover the binary), hardware execution tested rather than proved: see [docs/implantation.en.md](docs/implantation.en.md#limits).
The proofs were rebuilt from a fresh clone for this release, and the RTL simulation tests were replayed; the emulator test was replayed under qemu-user, with output through a system call, not with `tools/match-test/run.sh` (system QEMU). These tests give cancel events a random side word, a case that the hypotheses of `book_step_ok` exclude in this version.

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
