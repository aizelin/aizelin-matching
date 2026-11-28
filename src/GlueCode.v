(** Collage des fonctions d'appariement, d'insertion, d'annulation et de recherche (src/MatchCode.v). *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** --- Collage : ordre limit (côté [same] = côté où le reliquat se pose, côté [opp] = côté consommé) --- *)

(** 1 si l'identifiant est déjà présent dans l'un des deux côtés. *)
Definition lim_check := func! (same, ns, opp, no, tmp, id) ~> r {
  has_run(same, ns, tmp, id);
  f1 = load4(tmp);
  has_run(opp, no, tmp, id);
  f2 = load4(tmp);
  r = f1 | f2
}.

(** Apparie [qty] contre [opp] ; laisse l'état dans [tmp] (4 mots) et met à jour le nombre d'ordres du côté consommé. *)
Definition lim_match := func! (opp, nop, no, out, tmp, id, price, qty, buy) {
  store4(tmp, qty);
  store4(tmp + $4, $0);
  store4(tmp + $8, $0);
  store4(tmp + $12, $0);
  match_run(opp, no, out, tmp, price, buy, id);
  pops = load4(tmp + $12);
  store4(nop, no - pops)
}.

(** Pose le reliquat [rest] (> 0) dans [same] et incrémente son compteur. *)
Definition lim_rest := func! (same, nsp, ns, tmp, id, price, rest, buy) {
  ins_run(same, ns, tmp, id, price, rest, buy);
  store4(nsp, ns + $1)
}.

(** Ordre limit complet. [res] = 4 mots : nombre d'échanges, quantité posée, quantité abandonnée, statut (0 = traité, 2 = côté plein : rien n'est modifié). *)
Definition limit := func! (same, nsp, opp, nop, out, tmp, res, id, price, qty, buy, cap) {
  ns = load4(nsp);
  no = load4(nop);
  if (ns < cap) {
    unpack! live = lim_check(same, ns, opp, no, tmp, id);
    if ((qty == $0) | live) {
      store4(res, $0);
      store4(res + $4, $0);
      store4(res + $8, qty);
      store4(res + $12, $0)
    } else {
      lim_match(opp, nop, no, out, tmp, id, price, qty, buy);
      rest = load4(tmp);
      ntr = load4(tmp + $4);
      store4(res, ntr);
      store4(res + $4, rest);
      store4(res + $8, $0);
      store4(res + $12, $0);
      if ((rest == $0) == $0) {
        lim_rest(same, nsp, ns, tmp, id, price, rest, buy)
      }
    }
  } else {
    store4(res, $0);
    store4(res + $4, $0);
    store4(res + $8, qty);
    store4(res + $12, $2)
  }
}.

(** Ordre au marché : apparie [qty] contre [opp] sans limite de prix ; le reliquat est abandonné. [res] comme pour [limit]. *)
Definition market := func! (opp, nop, out, tmp, res, id, qty, buy) {
  no = load4(nop);
  price = buy * $4294967295;
  lim_match(opp, nop, no, out, tmp, id, price, qty, buy);
  rest = load4(tmp);
  ntr = load4(tmp + $4);
  store4(res, ntr);
  store4(res + $4, $0);
  store4(res + $8, rest);
  store4(res + $12, $0)
}.

(** Annulation dans un côté : retourne la quantité de l'ordre retiré (0 s'il n'y est pas) et met à jour le compteur. *)
Definition cancel_side := func! (a, np, tmp, id) ~> q {
  n = load4(np);
  cx_run(a, n, tmp, id);
  f = load4(tmp);
  q = load4(tmp + $4);
  store4(np, n - f)
}.

Definition cancel := func! (bids, nbp, asks, nap, tmp, res, id) {
  unpack! q1 = cancel_side(bids, nbp, tmp, id);
  unpack! q2 = cancel_side(asks, nap, tmp, id);
  store4(res, $0);
  store4(res + $4, $0);
  store4(res + $8, q1 + q2);
  store4(res + $12, $0)
}.

(** Pas complet. kind : 0 limit, 1 market, 2 cancel ; side : 1 achat, 0 vente.
    Achat : le reliquat se pose dans [bids], le côté consommé est [asks] ; vente : l'inverse. *)
Definition book_step := func! (bids, nbp, asks, nap, out, tmp, res, kind, side, id, price, qty, cap) {
  if (kind == $0) {
    if (side == $0) {
      limit(asks, nap, bids, nbp, out, tmp, res, id, price, qty, side, cap)
    } else {
      limit(bids, nbp, asks, nap, out, tmp, res, id, price, qty, side, cap)
    }
  } else {
    if (kind == $1) {
      if (side == $0) {
        market(bids, nbp, out, tmp, res, id, qty, side)
      } else {
        market(asks, nap, out, tmp, res, id, qty, side)
      }
    } else {
      cancel(bids, nbp, asks, nap, tmp, res, id)
    }
  }
}.
