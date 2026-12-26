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
Definition lim_match := func! (opp, nop, out, tmp, id, price, qty, buy) {
  no = load4(nop);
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

(** Ordre limit complet. [res] = 4 mots : nombre d'échanges, quantité posée, quantité abandonnée, statut (0 = traité, 2 = côté de pose plein).
    Côté plein : [res] reçoit [0; 0; qty; 2] ; les deux côtés, leurs compteurs, la zone d'échanges et [tmp] ont le même contenu à la fin qu'au début
    ([limit_ok], proofs/Glue.v). *)
Definition limit := func! (sp, id, price, qty, buy, cap) {
  ps = load4(sp);
  pns = load4(sp + $4);
  po = load4(sp + $8);
  pno = load4(sp + $12);
  pout = load4(sp + $16);
  ptmp = load4(sp + $20);
  pres = load4(sp + $24);
  ns = load4(pns);
  no = load4(pno);
  if (ns < cap) {
    unpack! live = lim_check(ps, ns, po, no, ptmp, id);
    if ((qty == $0) | live) {
      store4(pres, $0);
      store4(pres + $4, $0);
      store4(pres + $8, qty);
      store4(pres + $12, $0)
    } else {
      lim_match(po, pno, pout, ptmp, id, price, qty, buy);
      rest = load4(ptmp);
      ntr = load4(ptmp + $4);
      store4(pres, ntr);
      store4(pres + $4, rest);
      store4(pres + $8, $0);
      store4(pres + $12, $0);
      if ((rest == $0) == $0) {
        lim_rest(ps, pns, ns, ptmp, id, price, rest, buy)
      }
    }
  } else {
    store4(pres, $0);
    store4(pres + $4, $0);
    store4(pres + $8, qty);
    store4(pres + $12, $2)
  }
}.

(** Ordre au marché : apparie [qty] contre [opp] sans limite de prix ; le reliquat est abandonné. [res] comme pour [limit]. *)
Definition market := func! (opp, nop, out, tmp, res, id, qty, buy) {
  no = load4(nop);
  price = buy * $4294967295;
  lim_match(opp, nop, out, tmp, id, price, qty, buy);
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

(** Pas complet. [bk] : 14 mots : (bids, nbids, asks, nasks, out, tmp, res) puis les mêmes avec les côtés échangés. kind : 0 limit, 1 market, 2 cancel ; side : 1 achat, 0 vente.
    Achat : le reliquat se pose dans [bids], le côté consommé est [asks] ; vente : l'inverse. *)
Definition book_step := func! (bk, kind, side, id, price, qty, cap) {
  pb = load4(bk);
  pnb = load4(bk + $4);
  pa = load4(bk + $8);
  pna = load4(bk + $12);
  po = load4(bk + $16);
  pt = load4(bk + $20);
  pr = load4(bk + $24);
  if (kind == $0) {
    if (side == $0) {
      limit(bk + $28, id, price, qty, side, cap)
    } else {
      limit(bk, id, price, qty, side, cap)
    }
  } else {
    if (kind == $1) {
      if (side == $0) {
        market(pb, pnb, po, pt, pr, id, qty, side)
      } else {
        market(pa, pna, po, pt, pr, id, qty, side)
      }
    } else {
      cancel(pb, pnb, pa, pna, pt, pr, id)
    }
  }
}.
