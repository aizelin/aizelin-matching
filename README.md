<div align="center">

# aizelin-matching

[Français](README.fr.md) · **English**

**An order-matching engine, proved in Rocq.**<br/>
Price first, then time; quantities are conserved; the book never crosses.

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq: 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![RV32IM: bedrock2](https://img.shields.io/badge/RV32IM-bedrock2-283272)

[How it works](#how-it-works) · [Status](#status) · [Machine code](#machine-code-rv32im) · [Building](#building) · [Limits](#limits)

</div>

---

## How it works

<p align="center">
  <img alt="aizelin-matching: orders go to a specification proved to respect price-time priority and conserve quantities; the bedrock2 code is proved to refine it; the RV32IM binary is proved to return the same results on the riscv-coq machine model; execution on the RTL is tested, not proved" src="docs/img/how-it-works.en.svg" width="640">
</p>

## Status
Scoping, properties and state of the art: [docs/cadrage.en.md](docs/cadrage.en.md).

- `spec/Matching.v`: functional specification (`step`, `run`) and proofs, axiom-free: book invariant (sorting, quantities, identifiers, no crossing), quantity conservation, price-time priority, cancellation. `spec/Priority.v`: per-order conservation on the consumed side, strict priority, maker price, exhaustion by a market order, acceptance of a valid limit order, cancellation of the named order only, a refused limit order has no effect, queue kept (after a step, what remains of the consumed side is a suffix of the queue whose first order alone may be reduced: a partly filled maker stays at the front, at its price). `spec/BookProps.v`: guarantees over a whole event sequence, from the empty book, for `step` and `step_cap`: every trade at the limit price of a maker order submitted before the event that produces it, a price that this event accepts; exact accounts per identifier (submitted = traded + resting + returned); no order filled beyond its quantity, and price-time priority (a resting order is served only once the orders with priority over it, neither refused nor cancelled, are fully filled), these last two when every order has a fresh identifier; renaming identifiers by an injective function changes nothing else. Each property is refuted there by a faulty engine. These guarantees are about the specification only: no theorem carries them to the bedrock2 code (`book_linked`); scope: [docs/cadrage.en.md](docs/cadrage.en.md#guarantees-over-an-event-sequence). `spec/Capacity.v`: fixed-capacity specification (`step_cap`, `run_cap`). `spec/TestMatching.v`: computed scenarios and a counter-example (a partly filled maker sent to the back of its price level does not keep the queue).
- `src/`, `proofs/`: bedrock2 code for matching, insertion, cancellation, the `book_step` glue and the `book_run` event sequence, proved to refine `match_`, `insert`, `rm`, `step_cap` and `run_cap`, full sides included, calls linked (`book_linked`, axiom-free); compiled to RV32IM (1,493 instructions, 5,972 bytes): [docs/implantation.en.md](docs/implantation.en.md).
- Execution, compared with a Python rewrite of the specification on 4,000 events: C emitted by bedrock2 and compiled by gcc under QEMU RV32IM (`tools/match-test`); binary of the proved compiler on the Aizelin RTL (Verilator, complete system), with `book_step` and with `book_run` in batches of 10, by digests (`tools/match-rtl`).

## Machine code (RV32IM)
`proofs/MatchE2E.v` composes the correctness theorem of bedrock2's verified compiler with `book_linked`. The binary of the twenty-four functions (5,972 bytes, 165-word stack), called at `book_step` or `book_run` and run by the riscv-coq semantics (`Run.run1 RV32IM`), returns to the caller after finitely many steps without failure:
- `book_step_binary`: the book, trades and result in memory are those of `step_cap capn b e`;
- `book_run_binary`: the book and trades are those of `run_cap capn b es`; the final content of the result area is not specified.

Hypotheses: binary, stack, book, work areas and the rest of memory disjoint; a stack of at least 165 words whose size is a multiple of 4; executable code at a multiple of 4, return address a multiple of 4; registers per the ABI, `nextPc = pc + 4`; all 31 registers defined; a leakage trace present in the initial state (`getTrace initial <> None`); preconditions of `book_step` / `book_run` (`step_args`, `run_args`: book invariant, capacities, a large enough trade area, 32-bit bounds). They are satisfiable: `proofs/MatchWitness.v` builds an initial state (empty book, 2 slots per side, 3 events), applies both theorems to it and runs the binary by computation, without them. Axioms (`Print Assumptions`, inherited from bedrock2): `propositional_extensionality`, `functional_extensionality_dep`.

## Building
- Specification: `bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`, under `scripts/rocq-guard.py`).
- Implementation and proofs: `bash scripts/build-impl.sh` (fiat-crypto already built, variable `F`).
- Documentation: `python3 scripts/check-docs.py`.

## Limits
Fixed book capacity (a limit order is refused when its side is full), 32-bit bounds, the binary theorems are stated for the riscv-coq machine (flat memory, no privilege levels or interrupts): neither the RTL, the loading, nor the calling code is covered, hardware execution tested rather than proved: see [docs/implantation.en.md](docs/implantation.en.md#limits).
The proofs were rebuilt from a fresh clone for this release, and the RTL simulation tests were replayed; the emulator test was replayed under qemu-user, with output through a system call, not with `tools/match-test/run.sh` (system QEMU). These tests give cancel events a random side word, a case that the hypotheses of `book_step_ok` cover.

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
