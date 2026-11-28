# bedrock2 implementation (milestone 2): status

[Français](implantation.md)

## Done (axiom-free)
- **Representation**: one side of the book is an array of 3-word 32-bit orders (id, price, quantity), best order last; consuming the specification's head pops the last entry. Trades go to a 4-word-per-record array (taker, maker, price, quantity). The matching state is 4 words (remaining quantity, trade count, stop flag, popped-order count).
- **State model** (`spec/MatchingImpl.v`): `mstep` consumes at most one resting order; `iter_match`: n steps, n at least the queue length, equal `match_` exactly (remainder, trades, quantity).
- **Code** (`src/MatchCode.v`): matching `ms_stop`, `ms_full`, `ms_part`, `match_step`, `match_run`; insertion `ins_stop`, `ins_move`, `ins_step`, `ins_put`, `ins_run`; cancellation `cx_copy`, `cx_step`, `cx_run`.
- **Proofs** (`proofs/`, bedrock2 leakage semantics, separation logic): `match_step` refines `mstep` (`MatchStep.v`); `match_run` refines `match_`: final memory holds the specification's remaining side and trades (`MatchRun.v`); loop invariants (`LoopInv.v`).
- **Insertion** (`spec/InsertImpl.v`, `proofs/InsertStep.v`): `ins_run` refines `insert` (`iiter_insert`); **cancellation** (`spec/CancelImpl.v`, `proofs/CancelStep.v`): `cx_run` refines `rev (rm i l)` and `rmq` under distinct ids (`cancel_model`).
- **Theorem hypotheses**: order fields, taker quantity, prices and order count < 2^32; trade-array capacity > number of orders on the consumed side.
- **Size** (bedrock2's proved compiler, RV32IM; `proofs/MatchSize.v`): 1,327 instructions = 5,308 bytes for all twenty-three functions, required stack 114 words. `limit` and `book_step` take pointers to in-memory structs (compiler 8-argument limit).
- `Print Assumptions` (`proofs/MatchAssumptions.v`): "Closed under the global context" for `iter_match`, `ms_stop_ok`, `ms_full_ok`, `ms_part_ok`, `match_step_ok`, `match_run_ok`, `iiter_insert`, `ins_step_ok`, `ins_put_ok`, `ins_run_ok`, `cancel_model`, `cx_copy_ok`, `cx_step_ok`, `cx_run_ok`.

## Remaining
- Step function (`step`: limit, market, cancel) on the book structure (glue between `match_run`, `ins_run`, `cx_run`, `has_run`) and its refinement theorem.
- Rejection on full capacity.
- Execution of the compiled binary on the Aizelin processor RTL (milestone 3).
- **Glue** (`src/GlueCode.v`, `proofs/Glue.v`, `proofs/GlueSpec.v`): `lim_check`, `lim_match`, `lim_rest`, `limit`, `market`, `cancel_side`, `cancel`, `book_step`. **`book_step_ok`**: for an event `e` (limit, market, cancel) and a book `b` satisfying `Inv`, final memory holds both sides of `rbook (step b e)`, the trades `rtrades (step b e)` and the result `[trade count; rested; dropped; 0]`. Hypothesis: room for the remainder on the resting side (`room`); `limit` otherwise refuses (status 2, nothing modified, `limit_ok`). No axiom.

## Remaining
- Execution of the compiled binary on the Aizelin processor RTL (milestone 3).
- Capacity lengths of the consumed side are not tracked (`book_step_ok` gives no `|O'| + |OS'| = capacity`).
- Execution of the compiled binary on the Aizelin processor RTL (milestone 3).

## Cross-check by execution
`bash tools/match-test/run.sh` (WSL: riscv64-unknown-elf-gcc, qemu-system-riscv32, python3): the C emitted by bedrock2's `ToCString` back end (`src/match.gen.c`, `proofs/MatchC.v`) is built for RV32IM and run under QEMU on 4,000 pseudo-random events (1,562 with trades, 1,526 rested remainders, 73 "side full" refusals, 18 effective cancels); outputs are identical to `tools/match-test/ref.py` (the specification in Python). This is not an execution on the Aizelin processor's RTL: the proved compiler's output (5,308 bytes) has not been run on the RTL bench.
