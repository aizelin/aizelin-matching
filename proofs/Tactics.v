(** Fermeture de l'existence de la trace : [K = k' ++ k] où [K] est une liste d'événements de fuite. *)
Require Import bedrock2.Semantics bedrock2.LeakageSemantics.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope list_scope.

Ltac pfx X k :=
  lazymatch X with
  | k => constr:(@nil leakage_event)
  | ?l ++ k => l
  | ?a :: ?r => let p := pfx r k in constr:(a :: p)
  | ?l ++ ?r => let p := pfx r k in constr:(l ++ p)
  end.
Ltac close_trace :=
  eexists; lazymatch goal with
  | |- ?X = ?kp ++ ?k => let p := pfx X k in unify kp p; repeat (first [rewrite <-List.app_assoc | progress cbn [app]]); reflexivity
  end.
