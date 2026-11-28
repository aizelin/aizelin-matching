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
