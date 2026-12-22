# Scoping: proved matching engine (project 7)

[Français](cadrage.md) · **English**

## Semantics
Limit order book: two lists of resting orders, bids (descending price) and asks (ascending price); at equal price, list order is arrival order (price-time priority). A resting order has an id, a price and a quantity > 0 (natural numbers, no floats).

Events:
- `Limit s i p q`: matches against the opposite side while its price crosses the limit `p`, in book order; the remainder rests behind all orders of the same price. Rejected (no effect, quantity "dropped") if `q = 0` or id `i` is already in the book.
- `Market s i q`: matches against the opposite side with no price limit; the remainder is dropped, never rested.
- `Cancel i`: removes order `i` from the book; no effect if absent.

Each trade is at the maker's (resting order's) price, for `min(remaining, maker quantity)`; a partial fill leaves the maker at the head of its queue with a reduced quantity. A step returns the new book, the ordered trade list, the rested quantity and the dropped quantity.

## Properties (milestone 1: all proved, `spec/Matching.v`)
- **Invariant** `Inv`, preserved by every step and every event sequence from the empty book: sorted lists, quantities > 0, distinct ids (disjoint across sides), **no crossing** (every bid price < every ask price).
- **Conservation**: for limit/market, traded + rested + dropped = incoming quantity, and book total after + traded = before + rested; for cancel, total after + removed = before; the cancelled order is gone.
- **Priority**: trade makers form a prefix of the opposite queue (`step_fifo`); trade prices are monotone and within the taker's limit (`step_price_priority`); the rested remainder goes after every order of equal or better price and before all others (`rest_time_priority_*`).
- **Order by order** (`spec/Priority.v`): the resting quantity under each id decreases only by what the trades record in its name (`step_conserve_per_order`); an order trades only if every order ahead of it is fully filled (`step_strict_priority`); each trade carries the taker, a maker from the opposite side and that maker's price (`step_trade_maker_price`); a market order drops quantity only if the opposite side is emptied (`step_market_exhausts`).
- **Capacity** (`spec/Capacity.v`): `step_cap C` refuses (status 2, quantity dropped) a limit order whose resting side already holds `C` orders, before any matching, and equals `step` otherwise. The invariant is preserved and no side exceeds `C` (`reachable_cap`); `run_cap C` equals `run` if no side is found full (`run_cap_run`), in particular if `C` covers the resting orders plus one per event (`run_cap_large`).
- **Determinism**: `step` is a total Rocq function; price ties are broken only by list order.
- No axiom (`Print Assumptions`: "Closed under the global context").

## Implementation route
As `aizelin-secure-boot`: a bedrock2 program refining `step`, correctness proved against `spec/`, compiled by the proved compiler to RV32IM, run on the Aizelin processor. The book will be a fixed-capacity in-memory array (no dynamic allocation) kept sorted by insertion. Bounded capacity (full book, order rejected) is part of the implementation's specification (`spec/Capacity.v`).

## State of the art
Garg and Sarswat, *The Design and Regulation of Exchanges: A Formal Approach* (arXiv 2210.05447, FSTTCS 2022): Coq specification (~6,000 lines) of continuous double auctions; price-time priority, positive spread and conservation determine the behaviour uniquely; a proved algorithm, extracted to OCaml as a trade-log checker. No iceberg orders, no implementation on a verified processor. Here: same family of properties on a minimal executable model, aiming at an end-to-end bedrock2/RV32IM implementation.

## Milestones
0 scoping (this document) · 1 Rocq specification and invariants (done) · 2 bedrock2 program and refinement proof · 3 RV32IM and execution on Aizelin.
