(** Preuves des fonctions bedrock2 de src/MatchCode.v contre le modèle d'état de spec/MatchingImpl.v. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl MatchCode MemOrd Tactics.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_ms_stop : spec_of "ms_stop" :=
    fnspec! "ms_stop" st / (q nt d pops : word) R,
    { requires k t m := m =* wa st [q; nt; d; pops] * R;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\ M =* wa st [q; nt; bits.of_Z 32 1; pops] * R }.

  Lemma ms_stop_ok : program_logic_goal_for_function! ms_stop.
  Proof.
    repeat straightline.
    seprewrite_in wa4 H.
    repeat straightline.
    split; [close_trace|].
    subst a v. coqutil.Map.SeparationLogic.seprewrite (wa4 st q nt (bits.of_Z 32 1) pops). ecancel_assumption.
  Qed.

  Global Instance spec_of_ms_full : spec_of "ms_full" :=
    fnspec! "ms_full" out st rc tid / (q nt d pops id price qty x0 x1 x2 x3 : word) R,
    { requires k t m := m =* wa st [q; nt; d; pops] * wa rc [id; price; qty] *
                           wa (Zmod.add out (Zmod.mul nt (bits.of_Z 32 16))) [x0; x1; x2; x3] * R;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        M =* wa st [Zmod.sub q qty; Zmod.add nt (bits.of_Z 32 1); d; Zmod.add pops (bits.of_Z 32 1)] * wa rc [id; price; qty] *
             wa (Zmod.add out (Zmod.mul nt (bits.of_Z 32 16))) [tid; id; price; qty] * R }.

  Lemma ms_full_ok : program_logic_goal_for_function! ms_full.
  Proof.
    repeat straightline.
    seprewrite_in wa4 H. seprewrite_in wa3 H.
    match type of H with context [wa (Zmod.add out (Zmod.mul nt _)) _] => seprewrite_in wa4 H end.
    repeat straightline.
    split; [|].
    { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
    wa_goal. ecancel_assumption.
  Qed.

  Global Instance spec_of_ms_part : spec_of "ms_part" :=
    fnspec! "ms_part" out st rc tid / (q nt d pops id price qty x0 x1 x2 x3 : word) R,
    { requires k t m := m =* wa st [q; nt; d; pops] * wa rc [id; price; qty] *
                           wa (Zmod.add out (Zmod.mul nt (bits.of_Z 32 16))) [x0; x1; x2; x3] * R;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        M =* wa st [bits.of_Z 32 0; Zmod.add nt (bits.of_Z 32 1); d; pops] * wa rc [id; price; Zmod.sub qty q] *
             wa (Zmod.add out (Zmod.mul nt (bits.of_Z 32 16))) [tid; id; price; q] * R }.

  Lemma ms_part_ok : program_logic_goal_for_function! ms_part.
  Proof.
    repeat straightline.
    seprewrite_in wa4 H. seprewrite_in wa3 H.
    match type of H with context [wa (Zmod.add out (Zmod.mul nt _)) _] => seprewrite_in wa4 H end.
    repeat straightline.
    split; [|].
    { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
    wa_goal. ecancel_assumption.
  Qed.
End WithParameters.
