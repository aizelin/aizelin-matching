(** Suite d'événements : [ev] pointe n événements de 5 mots (genre, côté, identifiant, prix, quantité) ; après chaque événement le
    pointeur de sortie (les deux copies dans [bk]) avance du nombre d'échanges produits, si bien que les échanges de la suite
    s'accumulent à la file dans la zone de sortie. *)
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

Definition book_run := func! (bk, ev, n, cap) {
  t = $0;
  while t < n {
    book_step(bk, load4(ev + t * $20), load4(ev + t * $20 + $4), load4(ev + t * $20 + $8), load4(ev + t * $20 + $12), load4(ev + t * $20 + $16), cap);
    store4(bk + $16, load4(bk + $16) + load4(load4(bk + $24)) * $16);
    store4(bk + $28 + $16, load4(bk + $16));
    t = t + $1
  }
}.
