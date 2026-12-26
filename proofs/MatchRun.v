(** Preuve de [match_run] : n pas de [match_step] réalisent [match_] (spec/MatchingImpl.v : [iter_match]). *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String.
Import ListNotations.
From AizelinMatching Require Import Matching MatchingImpl MatchCode MemOrd Tactics LoopInv Loop MatchStep.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

  Global Instance spec_of_match_run : spec_of "match_run" :=
    fnspec! "match_run" a n out st p buy tid /
      (q0 : nat) (cur stale : list ord) (pad : list (word * word * word * word)) (pn tn : nat) (b : bool) R,
    { requires k t m := m =* wa a (flat_o ((rev cur ++ stale)%list)) * stm st (mkmst q0 cur [] false 0%nat) * wa out (flatw pad) * R /\
        n = W (List.length cur) /\ p = W pn /\ buy = W (b2n b) /\ tid = W tn /\
        Z.of_nat (List.length cur) < 2 ^ 32 /\ Z.of_nat pn < 2 ^ 32 /\
        Forall ord_ok cur /\ Z.of_nat q0 < 2 ^ 32 /\ (List.length cur < List.length pad)%nat;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        exists stale' pad' d, M =* wa a (flat_o ((rev (mopp (match_ (cross_of b pn) tn q0 cur)) ++ stale')%list)) *
          stm st (mkmst (mq (match_ (cross_of b pn) tn q0 cur)) (mopp (match_ (cross_of b pn) tn q0 cur))
                        (mts (match_ (cross_of b pn) tn q0 cur)) d
                        (List.length cur - List.length (mopp (match_ (cross_of b pn) tn q0 cur)))%nat) *
          wa out ((flat_t (mts (match_ (cross_of b pn) tn q0 cur)) ++ flatw pad')%list) * R /\
        (List.length (mts (match_ (cross_of b pn) tn q0 cur)) + List.length pad' = List.length pad)%nat /\
        (List.length (mopp (match_ (cross_of b pn) tn q0 cur)) + List.length stale' = List.length cur + List.length stale)%nat }.

  Lemma match_run_ok : program_logic_goal_for_function! match_run.
  Proof.
    repeat straightline.
    set (cr := cross_of b pn).
    set (s0 := mkmst q0 cur [] false 0%nat).
    assert (Hl0 : linv (Datatypes.length cur) s0).
    { unfold linv, s0. cbn. repeat split; try assumption; [lia|left; reflexivity]. }
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (Datatypes.length cur)
        (fun j m' => exists stale' pad', (wa a (flat_o ((rev (scur (iter j cr tn s0)) ++ stale')%list)) ⋆
              (stm st (iter j cr tn s0) ⋆ (wa out ((flat_t (sacc (iter j cr tn s0)) ++ flatw pad')%list) ⋆ R)))%sep m' /\
              (Datatypes.length (sacc (iter j cr tn s0)) + Datatypes.length pad')%nat = Datatypes.length pad /\ (Datatypes.length (scur (iter j cr tn s0)) + Datatypes.length stale')%nat = (Datatypes.length cur + Datatypes.length stale)%nat)
        H5 ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinv1])].
    4: { exists stale, pad. cbn [iter]. unfold s0. cbn [scur sacc]. change (flat_t []) with (@nil word). cbn [List.app]. split; [|split; [reflexivity|reflexivity]]. ecancel_assumption. }
    3: { intros j mA kA trA Hj (stale' & pad' & Hm & Hlen & Hlen2).
         destruct (linv_iter (Datatypes.length cur) cr tn s0 j Hl0) as (HL1 & HL2 & HL3 & HL4).
         pose proof (acc_len_iter cr tn s0 j) as HAL. cbn [sacc s0] in HAL.
         repeat straightline.
         straightline_call.
         { refine ((conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))).
           - ecancel_assumption.
           - reflexivity.
           - reflexivity.
           - reflexivity.
           - reflexivity.
           - symmetry. exact HL1.
           - lia.
           - assumption.
           - assumption.
           - assumption.
           - assumption.
           - lia. }
         intros (-> & -> & (kk & ->) & stale2 & pad2 & Hm' & Hlen' & Hlen2').
         repeat straightline.
         split.
         { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
         split; [reflexivity|].
         split.
         { unfold l0, l'. rewrite map.put_put_same. f_equal. unfold t. exact (eq_sym (W_S j)). }
         exists stale2, pad2. rewrite iter_S_r. change (cross_of b pn) with cr in Hm', Hlen', Hlen2'. split; [ecancel_assumption|split; [lia|lia]]. }
    2: { unfold l. repeat (rewrite map.get_put_diff by (intro; discriminate)). rewrite map.get_put_same. reflexivity. }
    1: { cbv [Morphisms.pointwise_relation Basics.impl].
         intros k1 t1 m1 l1 ((kx1 & ->) & -> & -> & stale' & pad' & Hm & Hlen & Hlen2).
         destruct (iter_match (Datatypes.length cur) cr tn cur q0 [] 0%nat ltac:(lia)) as [d Hd].
         fold s0 in Hd. rewrite Hd in Hm, Hlen, Hlen2. cbn [scur sacc] in Hm, Hlen, Hlen2.
         repeat straightline.
         split.
         { repeat (match goal with x := _ : list leakage_event |- _ => subst x end). close_trace. }
         exists stale', pad', d. split; [|split; [exact Hlen|exact Hlen2]]. cbn [List.app] in Hm. rewrite Nat.add_0_l in Hm. ecancel_assumption. }
  Qed.
End WithParameters.
