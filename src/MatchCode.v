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

(** Insertion du reliquat dans un côté du carnet (tableau de n ordres et une case libre à l'indice n).
    État [st] : 2 mots (indice du trou, drapeau d'arrêt). bid = 1 : côté des achats (prix décroissants vers l'indice n-1 : le meilleur est le plus haut). *)
Definition ins_stop := func! (st) {
  store4(st + $4, $1)
}.

(** Décale l'ordre d'indice i-1 vers i et descend le trou. *)
Definition ins_move := func! (a, st) {
  i = load4(st);
  src = a + (i - $1) * $12;
  dst = src + $12;
  store4(dst, load4(src));
  store4(dst + $4, load4(src + $4));
  store4(dst + $8, load4(src + $8));
  store4(st, i - $1)
}.

Definition ins_step := func! (a, st, op, bid) {
  d = load4(st + $4);
  i = load4(st);
  if (d == $0) {
    if (i == $0) {
      ins_stop(st)
    } else {
      src = a + (i - $1) * $12;
      pr = load4(src + $4);
      if (bid == $0) { c = (op < pr) == $0 } else { c = (pr < op) == $0 };
      if (c) {
        ins_move(a, st)
      } else {
        ins_stop(st)
      }
    }
  }
}.

(** Écrit l'ordre au trou. *)
Definition ins_put := func! (a, st, id, price, qty) {
  i = load4(st);
  r = a + i * $12;
  store4(r, id);
  store4(r + $4, price);
  store4(r + $8, qty)
}.

Definition ins_run := func! (a, n, st, id, price, qty, bid) {
  store4(st, n);
  store4(st + $4, $0);
  t = $0;
  while t < n {
    ins_step(a, st, price, bid);
    t = t + $1
  };
  ins_put(a, st, id, price, qty)
}.

(** Annulation de l'ordre [id] dans un côté du carnet (n ordres) : passage de bas en haut ; après l'ordre trouvé, chaque ordre est
    recopié une case plus bas. État [st] : 2 mots (trouvé, quantité de l'ordre trouvé). *)
Definition cx_copy := func! (a, t) {
  dst = a + (t - $1) * $12;
  src = dst + $12;
  store4(dst, load4(src));
  store4(dst + $4, load4(src + $4));
  store4(dst + $8, load4(src + $8))
}.

Definition cx_step := func! (a, st, id, t) {
  f = load4(st);
  if (f == $0) {
    rc = a + t * $12;
    if (load4(rc) == id) {
      store4(st, $1);
      store4(st + $4, load4(rc + $8))
    }
  } else {
    cx_copy(a, t)
  }
}.

Definition cx_run := func! (a, n, st, id) {
  store4(st, $0);
  store4(st + $4, $0);
  t = $0;
  while t < n {
    cx_step(a, st, id, t);
    t = t + $1
  }
}.

(** Recherche d'un identifiant dans un côté (n ordres) : écrit 1 dans [st] si trouvé (st est mis à 0 au départ). *)
Definition has_step := func! (a, st, id, t) {
  rc = a + t * $12;
  if (load4(rc) == id) {
    store4(st, $1)
  }
}.

Definition has_run := func! (a, n, st, id) {
  store4(st, $0);
  t = $0;
  while t < n {
    has_step(a, st, id, t);
    t = t + $1
  }
}.
