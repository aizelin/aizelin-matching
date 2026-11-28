# bedrock2 implementation (milestone 2): status

[Français](implantation.md)

## Done (axiom-free)
- **Representation**: one side of the book is an array of 3-word 32-bit orders (id, price, quantity), best order last; consuming the specification's head pops the last entry. Trades go to a 4-word-per-record array (taker, maker, price, quantity). The matching state is 4 words (remaining quantity, trade count, stop flag, popped-order count).
- **State model** (`spec/MatchingImpl.v`): `mstep` consumes at most one resting order; `iter_match`: n steps, n at least the queue length, equal `match_` exactly (remainder, trades, quantity).
- **Code** (`src/MatchCode.v`): `ms_stop`, `ms_full`, `ms_part`, `match_step`, `match_run`.
- **Proofs** (`proofs/`, bedrock2 leakage semantics, separation logic): `match_step` refines `mstep` (`MatchStep.v`); `match_run` refines `match_`: final memory holds the specification's remaining side and trades (`MatchRun.v`); loop invariants (`LoopInv.v`).
- **Theorem hypotheses**: order fields, taker quantity, prices and order count < 2^32; trade-array capacity > number of orders on the consumed side.
- **Size** (bedrock2's proved compiler, RV32IM; `proofs/MatchSize.v`): 282 instructions = 1,128 bytes for the five functions, required stack 45 words.
- `Print Assumptions` (`proofs/MatchAssumptions.v`): "Closed under the global context" for `iter_match`, `ms_stop_ok`, `ms_full_ok`, `ms_part_ok`, `match_step_ok`, `match_run_ok`.

## Remaining
- Resting-remainder insertion (shift in the sorted array) and cancellation in bedrock2, with refinement proofs of `insert` and `rm`.
- Full step function (`step`: limit, market, cancel) and its refinement theorem, then rejection on full capacity.
- Execution on the Aizelin processor (milestone 3).
