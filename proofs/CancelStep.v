(** Preuves des fonctions d'annulation de src/MatchCode.v. *)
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
From AizelinMatching Require Import Matching MatchingImpl CancelImpl MatchCode MemOrd Tactics Loop.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).
Definition hcell (f : bool) (g : ord) : list word := if f then enc_o g else [].

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_cx_copy : spec_of "cx_copy" :=
    fnspec! "cx_copy" a t / (D S : list ord) (g p : ord) R,
    { requires k tr m := m =* wa a ((flat_o D ++ (enc_o g ++ (enc_o p ++ flat_o S)))%list) * R /\ t = W (Datatypes.S (List.length D));
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        M =* wa a ((flat_o D ++ (enc_o p ++ (enc_o p ++ flat_o S)))%list) * R }.

  Lemma cx_copy_ok : program_logic_goal_for_function! cx_copy.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in (wa_app a (flat_o D) (enc_o g ++ (enc_o p ++ flat_o S))) Hm.
    seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o g) (enc_o p ++ flat_o S)) Hm.
    seprewrite_in (wa_app (Zmod.add (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (bits.of_Z 32 (4 * Z.of_nat (List.length (enc_o g))))) (enc_o p) (flat_o S)) Hm.
    rewrite flat_o_length in Hm. 
    assert (Hd : (Datatypes.length (flat_o D) = 3 * Datatypes.length D)%nat) by apply flat_o_length.
    rewrite <- (ins_addr a (Datatypes.length D)) in Hm.
    unfold enc_o in Hm. cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in Hm. change (4 * 3)%Z with 12%Z in Hm.
    seprewrite_in wa3 Hm. seprewrite_in wa3 Hm.
    repeat straightline.
    split; [close_trace|].
    coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o D) (enc_o p ++ (enc_o p ++ flat_o S))).
    coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o p) (enc_o p ++ flat_o S)).
    coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (bits.of_Z 32 (4 * Z.of_nat (List.length (enc_o p))))) (enc_o p) (flat_o S)).
    rewrite Hd. rewrite <- (ins_addr a (Datatypes.length D)).
    unfold enc_o. cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ]. change (4 * 3)%Z with 12%Z.
    wa_goal. repeat (match goal with x := _ |- _ => subst x end).
    ecancel_assumption.
  Qed.
End WithParameters.
