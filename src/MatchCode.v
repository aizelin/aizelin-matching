(** Moteur d'appariement en bedrock2 (RV32IM).
    Carnet : un côté = tableau d'ordres de 3 mots (id, prix, quantité), le MEILLEUR ordre en dernier (indice n-1) ;
    consommer la tête de la spécification = retirer le dernier.  Sortie : tableau d'échanges de 4 mots (preneur, teneur, prix, quantité).
    État de l'appariement [st] : 4 mots (q restant, nombre d'échanges, drapeau d'arrêt, nombre d'ordres retirés). *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Arrêt : le prix du meilleur ordre ne croise plus. *)
Definition ms_stop := func! (st) {
  store4(st + $8, $1)
}.

(** Le preneur (quantité q >= qty du teneur) consomme tout l'ordre [rc]. *)
Definition ms_full := func! (out, st, rc, tid) {
  q = load4(st);
  nt = load4(st + $4);
  pops = load4(st + $12);
  qty = load4(rc + $8);
  tr = out + nt * $16;
  store4(tr, tid);
  store4(tr + $4, load4(rc));
  store4(tr + $8, load4(rc + $4));
  store4(tr + $12, qty);
  store4(st, q - qty);
  store4(st + $4, nt + $1);
  store4(st + $12, pops + $1)
}.

(** Exécution partielle (q < qty du teneur) : l'ordre [rc] garde qty - q. *)
Definition ms_part := func! (out, st, rc, tid) {
  q = load4(st);
  nt = load4(st + $4);
  qty = load4(rc + $8);
  tr = out + nt * $16;
  store4(tr, tid);
  store4(tr + $4, load4(rc));
  store4(tr + $8, load4(rc + $4));
  store4(tr + $12, q);
  store4(rc + $8, qty - q);
  store4(st, $0);
  store4(st + $4, nt + $1)
}.

(** Un pas de la boucle d'appariement ([mstep] de spec/MatchingImpl.v) ; buy = 1 : le preneur achète (croise si prix teneur <= p). *)
Definition match_step := func! (a, n, out, st, p, buy, tid) {
  d = load4(st + $8);
  q = load4(st);
  pops = load4(st + $12);
  if (d == $0) {
    if ((q == $0) == $0) {
      if (pops < n) {
        rc = a + (n - pops - $1) * $12;
        mp = load4(rc + $4);
        if (buy == $0) { ok = (mp < p) == $0 } else { ok = (p < mp) == $0 };
        if (ok) {
          if (q < load4(rc + $8)) {
            ms_part(out, st, rc, tid)
          } else {
            ms_full(out, st, rc, tid)
          }
        } else {
          ms_stop(st)
        }
      }
    }
  }
}.

(** Boucle d'appariement : n pas de [match_step] (n = nombre d'ordres du côté consommé). *)
Definition match_run := func! (a, n, out, st, p, buy, tid) {
  t = $0;
  while t < n {
    match_step(a, n, out, st, p, buy, tid);
    t = t + $1
  }
}.
