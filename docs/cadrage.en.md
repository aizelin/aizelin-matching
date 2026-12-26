# Scoping: proved matching engine (project 7)

[Français](cadrage.md) · **English**

## Semantics
Limit order book: two lists of resting orders, bids (descending price) and asks (ascending price); at equal price, list order is arrival order (price-time priority). A resting order has an id, a price and a quantity > 0 (natural numbers, no floats).

Events:
- `Limit s i p q`: matches against the opposite side while its price crosses the limit `p`, in book order; the remainder rests behind all orders of the same price. Rejected (no effect, quantity "dropped") if `q = 0` or id `i` is already in the book.
- `Market s i q`: matches against the opposite side with no price limit; the remainder is dropped, never rested.
- `Cancel i`: removes order `i` from the book; no effect if absent.

Each trade is at the maker's (resting order's) price, for `min(remaining, maker quantity)`; a partial fill leaves the maker at the head of its queue with a reduced quantity. A step returns the new book, the ordered trade list, the rested quantity and the dropped quantity.

## Properties (milestone 1: all proved; `spec/Matching.v` unless stated)
The priority theorems and those that follow an identifier (`step_fifo`, `step_price_priority`, `step_conserve_per_order`, `step_strict_priority`, `step_cancel_only`, `cancel_removes`) assume `Inv` on the starting book; `rest_time_priority_buy` and `rest_time_priority_sell` only assume a sorted list.
- **Invariant** `Inv`, preserved by every step and every event sequence from the empty book: sorted lists, quantities > 0, distinct ids (disjoint across sides), **no crossing** (every bid price < every ask price).
- **Conservation**: for limit/market, traded + rested + dropped = incoming quantity, and book total after + traded = before + rested; for cancel, total after + removed = before; the cancelled order is gone.
- **Priority**: trade makers form a prefix of the opposite queue (`step_fifo`); trade prices are monotone and within the taker's limit (`step_price_priority`); the rested remainder goes after every order of equal or better price and before all others (`rest_time_priority_*`).
- **Order by order** (`spec/Priority.v`): on the consumed side, the resting quantity under each id decreases only by what the trades record in its name (`step_conserve_per_order`); a resting order trades only if every order ahead of it in the queue is fully filled (`step_strict_priority`); each trade carries the taker, a maker from the opposite side and that maker's price (`step_trade_maker_price`); a market order drops quantity only if the opposite side is emptied (`step_market_exhausts`); a limit order with a non-zero quantity and a free id drops nothing and rests its remainder (`step_limit_accept`); a market order leaves its own side unchanged (`step_market_own_side`); a cancel removes the named order only (`step_cancel_only`); a refused limit order leaves the book unchanged (`step_limit_refuse`); after a step, the consumed side is a suffix of the queue whose first order alone may have a reduced quantity, with the same identifier and price (`step_queue_kept`).
- **Capacity** (`spec/Capacity.v`): `step_cap C` refuses (status 2, quantity dropped) a limit order whose resting side already holds `C` orders, before any matching, and equals `step` otherwise. The invariant is preserved and no side exceeds `C` from the empty book (`reachable_cap`); `run_cap C` equals `run` if no side is found full (`run_cap_run`), in particular if `C` covers the resting orders plus one per event (`run_cap_large`).
- **Determinism**: `step` is a total Rocq function; price ties are broken only by list order.
- No axiom (`Print Assumptions`: "Closed under the global context").

## Guarantees over an event sequence
`spec/BookProps.v`, from the empty book, for `step` and `step_cap C`: execution price, accounts per identifier, no overfill, price-time priority, identifier neutrality. Scope:
- They are about the specification only: no theorem carries them to the bedrock2 code (`book_linked`).
- "Fresh identifier" (`unique`, a hypothesis of no overfill and price-time priority) applies to every order of the sequence, market orders included. The engine does not enforce it (it only refuses a limit order whose identifier is already in the book): the caller has to guarantee it. Without it, a trade's price is that of an earlier submission with the same identifier and side, not necessarily the resting order.
- Identifier neutrality over a sequence (`id_neutral`) compares the final book and the trades; the rested and dropped quantities are compared step by step (`ren_step`, `ren_step_cap`).
- `price_time` judges the state after the whole event: it does not constrain the order of the trades within one event (for `step`: `step_fifo`).
- They are safety properties: `step_cap 0`, which refuses every limit order, satisfies them.

## Implementation route
As `aizelin-secure-boot`: a bedrock2 program refining `step`, correctness proved against `spec/`, compiled by the proved compiler to RV32IM, run on the Aizelin processor. The book is a fixed-capacity in-memory array (no dynamic allocation) kept sorted by insertion. Bounded capacity (full book, order rejected) is part of the implementation's specification (`spec/Capacity.v`).

## State of the art
Garg and Sarswat, *The Design and Regulation of Exchanges: A Formal Approach* (arXiv 2210.05447, FSTTCS 2022): formal specification of continuous double auctions; three properties (price-time priority, positive bid-ask spread, conservation) completely determine the behaviour; a proved algorithm, extracted to an automated checker. Here: the same three families of properties (positive spread is the no-crossing part of `Inv`), without a uniqueness theorem, on a minimal executable model, with a bedrock2 implementation compiled to RV32IM.

## Milestones
0 scoping (this document) · 1 Rocq specification and invariants (done) · 2 bedrock2 program and refinement proof (done, [implantation.en.md](implantation.en.md)) · 3 RV32IM: theorems on the binary for the riscv-coq machine (done), execution on the Aizelin RTL (tested, not proved).
