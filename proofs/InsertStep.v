(** Preuves des fonctions d'insertion de src/MatchCode.v. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.RelationClasses.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl InsertImpl MatchCode MemOrd Tactics Loop.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_ins_stop : spec_of "ins_stop" :=
    fnspec! "ins_stop" st / (i d : word) R,
    { requires k t m := m =* wa st [i; d] * R;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\ M =* wa st [i; bits.of_Z 32 1] * R }.

  Lemma ins_stop_ok : program_logic_goal_for_function! ins_stop.
  Proof.
    repeat straightline.
    seprewrite_in wa2 H.
    repeat straightline.
    split; [close_trace|].
    subst a v. coqutil.Map.SeparationLogic.seprewrite (wa2 st i (bits.of_Z 32 1)). ecancel_assumption.
  Qed.

  Global Instance spec_of_ins_move : spec_of "ins_move" :=
    fnspec! "ins_move" a st / (Pr' : list ord) (p g : ord) (S : list ord) (d : word) R,
    { requires k t m := m =* wa a ((flat_o (rev Pr') ++ (enc_o p ++ (enc_o g ++ flat_o S)))%list) *
                           wa st [W (Datatypes.S (List.length Pr')); d] * R;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        M =* wa a ((flat_o (rev Pr') ++ (enc_o p ++ (enc_o p ++ flat_o S)))%list) * wa st [W (List.length Pr'); d] * R }.

  Lemma ins_move_ok : program_logic_goal_for_function! ins_move.
  Proof.
    repeat straightline.
    seprewrite_in wa2 H.
    seprewrite_in (wa_app a (flat_o (rev Pr')) (enc_o p ++ (enc_o g ++ flat_o S))) H.
    seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev Pr')))))) (enc_o p) (enc_o g ++ flat_o S)) H.
    seprewrite_in (wa_app (Zmod.add (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev Pr')))))) (bits.of_Z 32 (4 * Z.of_nat (List.length (enc_o p))))) (enc_o g) (flat_o S)) H.
    rewrite flat_o_length, length_rev in H.
    unfold enc_o in H. cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in H.
    seprewrite_in wa3 H. seprewrite_in wa3 H.
    rewrite <- (ins_addr a (Datatypes.length Pr')) in H.
    change (4 * 3)%Z with 12%Z in H. repeat straightline.
    split; [close_trace|].
    unfold v in *. rewrite W_pred in *. unfold enc_o. cbn [oid oprice oqty].
    coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev Pr')) ([W (oid p); W (oprice p); W (oqty p)] ++ ([W (oid p); W (oprice p); W (oqty p)] ++ flat_o S))).
    coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev Pr')))))) [W (oid p); W (oprice p); W (oqty p)] ([W (oid p); W (oprice p); W (oqty p)] ++ flat_o S)).
    coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev Pr')))))) (bits.of_Z 32 (4 * Z.of_nat (List.length [W (oid p); W (oprice p); W (oqty p)])))) [W (oid p); W (oprice p); W (oqty p)] (flat_o S)).
    rewrite flat_o_length, length_rev.
    rewrite <- (ins_addr a (Datatypes.length Pr')).
    cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ].
    rewrite W_pred. change (4 * 3)%Z with 12%Z. wa_goal. repeat (match goal with x := _ |- _ => subst x end). rewrite W_pred in *. ecancel_assumption.
  Qed.
End WithParameters.
