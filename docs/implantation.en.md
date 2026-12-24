# bedrock2 implementation (milestone 2): status

[Français](implantation.md) · **English**

## Done (axiom-free)
- **Representation**: one side of the book is an array of 3-word 32-bit orders (id, price, quantity), best order last; consuming the specification's head pops the last entry. Trades go to a 4-word-per-record array (taker, maker, price, quantity). The matching state is 4 words (remaining quantity, trade count, stop flag, popped-order count).
- **State model** (`spec/MatchingImpl.v`): `mstep` consumes at most one resting order; `iter_match`: n steps, n at least the queue length, equal `match_` exactly (remainder, trades, quantity).
- **Code** (`src/MatchCode.v`): matching `ms_stop`, `ms_full`, `ms_part`, `match_step`, `match_run`; insertion `ins_stop`, `ins_move`, `ins_step`, `ins_put`, `ins_run`; cancellation `cx_copy`, `cx_step`, `cx_run`.
- **Proofs** (`proofs/`, bedrock2 leakage semantics, separation logic): `match_step` refines `mstep` (`MatchStep.v`); `match_run` refines `match_`: final memory holds the specification's remaining side and trades (`MatchRun.v`); loop invariants (`LoopInv.v`).
- **Insertion** (`spec/InsertImpl.v`, `proofs/InsertStep.v`): `ins_run` refines `insert` (`iiter_insert`); **cancellation** (`spec/CancelImpl.v`, `proofs/CancelStep.v`): `cx_run` refines `rev (rm i l)` and `rmq` under distinct ids (`cancel_model`).
- **Theorem hypotheses**: order fields, taker quantity, prices and order count < 2^32; trade-array capacity > number of orders on each side.
- **Size** (bedrock2's proved compiler, RV32IM; `proofs/MatchSize.v`): 1,493 instructions = 5,972 bytes for all twenty-four functions, required stack 165 words. `limit` and `book_step` take pointers to in-memory structs (compiler 8-argument limit).
- `Print Assumptions` (`proofs/MatchAssumptions.v`): "Closed under the global context" for `iter_match`, `ms_stop_ok`, `ms_full_ok`, `ms_part_ok`, `match_step_ok`, `match_run_ok`, `iiter_insert`, `ins_step_ok`, `ins_put_ok`, `ins_run_ok`, `cancel_model`, `cx_copy_ok`, `cx_step_ok`, `cx_run_ok`.

- **Glue** (`src/GlueCode.v`, `proofs/Glue.v`, `proofs/GlueSpec.v`): `lim_check`, `lim_match`, `lim_rest`, `limit`, `market`, `cancel_side`, `cancel`, `book_step`. **`book_step_ok`**: for an event `e` (limit, market, cancel) and a book `b` satisfying `Inv`, final memory holds both sides of `rbook (step_cap C b e)`, the trades `rtrades (step_cap C b e)` and the result `[trade count; rested; dropped; status]`, where `C` is the capacity; a full side gives status 2, without modifying the book or producing a trade. No room hypothesis. No axiom. **Capacity**: `book_step_ok` also gives, for each side, `|O'| + |OS'| = capacity` after the event (propagated through `match_step`, `match_run`, `lim_match`, `limit`, `market`).
- **Event sequence** (`src/RunCode.v`, `proofs/RunPure.v`, `proofs/Run.v`): `book_run` calls `book_step` on an array of `n` 5-word events and advances the output pointer by the number of trades produced. **`book_run_ok`**: final memory holds both sides of `fst (run_cap C b es)` and the trades `snd (run_cap C b es)` laid end to end in the output area. Hypotheses: `Inv`, output area > `n × capacity + capacity`. No axiom.


## Cross-check by execution
`bash tools/match-test/run.sh` (WSL: riscv64-unknown-elf-gcc, qemu-system-riscv32, python3): the C emitted by bedrock2's `ToCString` back end (`src/match.gen.c`, `proofs/MatchC.v`) is built for RV32IM and run under QEMU on 4,000 pseudo-random events (1,562 with trades, 1,526 rested remainders, 73 "side full" refusals, 18 effective cancels); outputs are identical to `tools/match-test/ref.py` (the specification in Python). 

## Execution on the RTL
`bash tools/match-rtl/run.sh` (WSL: verilator, riscv64-unknown-elf-gcc): the binary encoded by `proofs/MatchSize.v` (1,493 instructions, 5,972 bytes, at 0x2000), linked behind a C harness (`tools/match-rtl/`), runs on the complete system (`system.v` + `mkTop`, IADDR=12) in Verilator simulation. 4,000 events: check digests (FNV-1a, 41 points) identical to those of `tools/match-test/ref.py`. `RUN=1 bash tools/match-rtl/run.sh`: same binary, one `book_run` call per batch of 10 events (`harness_run.c`, `refhash.py 10`); same 41 digests (117 s).

## Regenerating `src/match.gen.c`
Output of `proofs/MatchC.v` (`match_c_out.out`, in `build-impl.sh`'s work directory): strip the `     = "` prefix, the trailing `"` and `: string`, then replace `""` with `"`.

## Limits
- **Capacity**: the book is a fixed-capacity array. A limit order is refused (status 2) when its resting side is full, even if it would have filled entirely: the test precedes matching. This refusal is that of `step_cap` (`spec/Capacity.v`), which `book_step_ok` and `book_run_ok` refine; `run_cap` equals the unbounded specification `run` as long as no side is full (`run_cap_run`).
- **32-bit bounds**: order fields, prices, quantities, order and event counts < 2^32 (theorem hypotheses).
- **Events**: an event is 5 words; after each event the output pointer advances by `res[0] × 16` bytes.
- **Trusted base**: the theorems cover the bedrock2 semantics. The proved compiler's correctness theorem is not instantiated on these functions: no theorem covers the RV32IM binary; execution on the RTL and under QEMU is a cross-check (4,000 events, 41 digests), not a proof of the binary's hardware execution.
- **Model**: natural numbers, a single instrument, no iceberg orders or timestamps: book order is arrival order.
