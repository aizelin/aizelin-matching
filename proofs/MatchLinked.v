(** Les vingt-quatre fonctions liées : les spécifications des appelées sont toutes déchargées par leurs preuves. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.LeakageProgramLogic.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String.
From AizelinMatching Require Import MatchCode GlueCode RunCode MatchStep MatchRun InsertStep CancelStep HasId Glue Run.
Local Open Scope Z_scope. Local Open Scope string_scope.
Local Notation word := (bits 32).

Section Linked.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

  Theorem book_linked functions :
    map.get functions "ms_stop" = Some ms_stop ->
    map.get functions "ms_full" = Some ms_full ->
    map.get functions "ms_part" = Some ms_part ->
    map.get functions "match_step" = Some match_step ->
    map.get functions "match_run" = Some match_run ->
    map.get functions "ins_stop" = Some ins_stop ->
    map.get functions "ins_move" = Some ins_move ->
    map.get functions "ins_step" = Some ins_step ->
    map.get functions "ins_put" = Some ins_put ->
    map.get functions "ins_run" = Some ins_run ->
    map.get functions "cx_copy" = Some cx_copy ->
    map.get functions "cx_step" = Some cx_step ->
    map.get functions "cx_run" = Some cx_run ->
    map.get functions "has_step" = Some has_step ->
    map.get functions "has_run" = Some has_run ->
    map.get functions "lim_check" = Some lim_check ->
    map.get functions "lim_match" = Some lim_match ->
    map.get functions "lim_rest" = Some lim_rest ->
    map.get functions "limit" = Some limit ->
    map.get functions "market" = Some market ->
    map.get functions "cancel_side" = Some cancel_side ->
    map.get functions "cancel" = Some cancel ->
    map.get functions "book_step" = Some book_step ->
    map.get functions "book_run" = Some book_run ->
    spec_of_book_step functions /\ spec_of_book_run functions.
  Proof.
    intros H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23.
    split; repeat (first [ assumption | eapply book_run_ok | eapply book_step_ok | eapply cancel_ok | eapply cancel_side_ok | eapply market_ok | eapply limit_ok | eapply lim_rest_ok | eapply lim_match_ok | eapply lim_check_ok | eapply has_run_ok | eapply has_step_ok | eapply cx_run_ok | eapply cx_step_ok | eapply cx_copy_ok | eapply ins_run_ok | eapply ins_put_ok | eapply ins_step_ok | eapply ins_move_ok | eapply ins_stop_ok | eapply match_run_ok | eapply match_step_ok | eapply ms_part_ok | eapply ms_full_ok | eapply ms_stop_ok ]).
  Qed.
End Linked.

Print Assumptions book_linked.
