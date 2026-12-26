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
From AizelinMatching Require Import Matching MatchingImpl CancelImpl MatchCode MemOrd Tactics Loop CancelLoop.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).
Definition hcell (f : bool) (g : ord) : list word := if f then enc_o g else [].

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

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

  Global Instance spec_of_cx_step : spec_of "cx_step" :=
    fnspec! "cx_step" a st id t /
      (D r : list ord) (x g : ord) (fd : bool) (q i : nat) R,
    { requires k tr m := m =* wa a ((flat_o D ++ (hcell fd g ++ (enc_o x ++ flat_o r)))%list) * wa st [W (b2n fd); W q] * R /\
        id = W i /\ t = W (List.length D + b2n fd) /\ ord_ok x /\ Z.of_nat i < 2 ^ 32;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists g', M =* wa a ((flat_o (cd (cstep i (mkcst D (x :: r) fd q))) ++
                              (hcell (cf (cstep i (mkcst D (x :: r) fd q))) g' ++ flat_o (cr (cstep i (mkcst D (x :: r) fd q)))))%list) *
                       wa st [W (b2n (cf (cstep i (mkcst D (x :: r) fd q)))); W (cq (cstep i (mkcst D (x :: r) fd q)))] * R }.

  Lemma cx_step_ok : program_logic_goal_for_function! cx_step.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    unfold hcell in Hm. destruct fd; cbn [b2n] in *.
    - (* déjà trouvé : recopie *)
      seprewrite_in wa2 Hm.
      repeat straightline.
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
      + exfalso. apply Hv. repeat (match goal with x := _ |- _ => progress (unfold x) end). vm_compute. reflexivity.
      + repeat straightline.
        straightline_call.
        { refine (conj _ _).
          - ecancel_assumption.
          - repeat (match goal with x := _ |- _ => progress (unfold x) end). rewrite Nat.add_1_r. reflexivity. }
        intros (-> & -> & (kk & ->) & Hm').
        repeat straightline.
        split; [close_trace|].
        exists x. unfold cstep. cbn [cr cd cf cq]. unfold hcell.
        rewrite flat_o_app. change (flat_o [x]) with (enc_o x ++ []). rewrite app_nil_r.
        cbn [Datatypes.length b2n]. wa_goal. rewrite <- app_assoc. ecancel_assumption.
    - (* pas encore trouvé *)
      cbn [hcell List.app] in Hm.
      seprewrite_in wa2 Hm.
      repeat straightline.
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
      2: { exfalso. repeat (match goal with x := _ |- _ => progress (unfold x in Hv) end). vm_compute in Hv. discriminate. }
      clear Hv.
      assert (Hx : ord_ok x) by assumption. destruct Hx as (Hx1 & Hx2 & Hx3).
      seprewrite_in (wa_app a (flat_o D) (enc_o x ++ flat_o r)) Hm.
      seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o x) (flat_o r)) Hm.
      rewrite flat_o_length in Hm. rewrite <- (put_addr0 a (Datatypes.length D)) in Hm.
      change (enc_o x) with [W (oid x); W (oprice x); W (oqty x)] in Hm. seprewrite_in wa3 Hm.
      repeat straightline.
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
      + (* trouvé maintenant *)
        repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end).
        apply ub_iff in Hv2. rewrite (W_eqb (oid x) i Hx1 ltac:(assumption)) in Hv2. apply Nat.eqb_eq in Hv2.
        repeat straightline.
        split; [close_trace|].
        exists x. unfold cstep. cbn [cr cd cf cq]. rewrite (proj2 (Nat.eqb_eq _ _) Hv2). cbn [hcell cd cr cf cq b2n].
        coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o D) (enc_o x ++ flat_o r)).
        coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o x) (flat_o r)).
        rewrite flat_o_length. rewrite <- (put_addr0 a (Datatypes.length D)).
        change (enc_o x) with [W (oid x); W (oprice x); W (oqty x)]. wa_goal.
        repeat (match goal with y := _ |- _ => subst y end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
        change (W 1) with (Zmod.of_Z (2 ^ 32) 1) in *.
        ecancel_assumption.
      + (* autre *)
        repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end).
        apply ub_iff0 in Hv2. rewrite (W_eqb (oid x) i Hx1 ltac:(assumption)) in Hv2. apply Nat.eqb_neq in Hv2.
        repeat straightline.
        split; [close_trace|].
        exists g. unfold cstep. cbn [cr cd cf cq]. rewrite (proj2 (Nat.eqb_neq _ _) Hv2). cbn [hcell cd cr cf cq b2n].
        rewrite flat_o_app. change (flat_o [x]) with (enc_o x ++ []). rewrite app_nil_r. cbn [List.app]. rewrite <- app_assoc.
        coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o D) (enc_o x ++ flat_o r)).
        coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o D))))) (enc_o x) (flat_o r)).
        rewrite flat_o_length. rewrite <- (put_addr0 a (Datatypes.length D)).
        change (enc_o x) with [W (oid x); W (oprice x); W (oqty x)]. wa_goal.
        repeat (match goal with y := _ |- _ => subst y end). cbn [List.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
        ecancel_assumption.
  Qed.

  Global Instance spec_of_cx_run : spec_of "cx_run" :=
    fnspec! "cx_run" a n st id / (l : list ord) (i : nat) (x y : word) R,
    { requires k tr m := m =* wa a (flat_o (rev l)) * wa st [x; y] * R /\
        n = W (List.length l) /\ id = W i /\ Z.of_nat (List.length l) < 2 ^ 32 /\ Z.of_nat i < 2 ^ 32 /\
        Forall ord_ok l /\ NoDup (map oid l);
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists g, M =* wa a ((flat_o (rev (rm i l)) ++ hcell (hasid i l) g)%list) * wa st [W (b2n (hasid i l)); W (rmq i l)] * R }.

  Lemma cx_run_ok : program_logic_goal_for_function! cx_run.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa2 Hm.
    repeat straightline.
    set (s0 := mkcst [] (rev l) false 0%nat).
    assert (Hc0 : cinv (Datatypes.length l) 0 s0).
    { unfold cinv, s0. cbn. rewrite length_rev. repeat split; try lia. apply Forall_rev. assumption. }
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (Datatypes.length l)
        (fun j m' => exists g, (wa a ((flat_o (cd (citer j i s0)) ++ (hcell (cf (citer j i s0)) g ++ flat_o (cr (citer j i s0))))%list) ⋆
              (wa st [W (b2n (cf (citer j i s0))); W (cq (citer j i s0))] ⋆ R))%sep m')
        ltac:(assumption) ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinv1])].
    4: { exists (mkord 0 0 0). cbn [citer]. unfold s0. cbn [cd cr cf cq hcell b2n List.app]. change (flat_o []) with (@nil word). cbn [List.app].
         change (W 0) with (Zmod.of_Z (2 ^ 32) 0). wa_goal. repeat (match goal with y := _ |- _ => subst y end). ecancel_assumption. }
    3: { intros j mA kA trA Hj (g & Hm2).
         destruct (cinv_citer (Datatypes.length l) i s0 Hc0 j ltac:(lia)) as (HC1 & HC2 & HC3).
         destruct (citer j i s0) as [D R0 f0 q0] eqn:Es. cbn [cd cr cf cq] in *.
         destruct R0 as [|x0 r0]; [cbn in HC2; lia|].
         inversion HC3; subst. change (flat_o (x0 :: r0)) with (enc_o x0 ++ flat_o r0) in Hm2.
         repeat straightline.
         straightline_call.
         { refine (conj _ (conj _ (conj _ (conj _ _)))).
           - ecancel_assumption.
           - reflexivity.
           - reflexivity.
           - assumption.
           - assumption. }
         intros (-> & -> & (kk & ->) & g2 & Hm3).
         repeat straightline.
         split; [close_trace|].
         split; [reflexivity|].
         split.
         { unfold l1, l'. rewrite map.put_put_same. f_equal. unfold t. exact (eq_sym (W_S _)). }
         exists g2. rewrite citer_S_r. rewrite Es. ecancel_assumption. }
    2: { unfold l0. repeat (rewrite map.get_put_diff by (intro; discriminate)). rewrite map.get_put_same. reflexivity. }
    1: { cbv [Morphisms.pointwise_relation Basics.impl].
         intros k1 t1 mq1 lq1 ((kx1 & ->) & -> & -> & g & Hm2).
         pose proof (cancel_model (Datatypes.length l) i l ltac:(lia) ltac:(assumption)) as Hf.
         fold s0 in Hf. rewrite Hf in Hm2. cbn [cd cr cf cq] in Hm2. change (flat_o []) with (@nil word) in Hm2. rewrite app_nil_r in Hm2.
         repeat straightline.
         split; [close_trace|].
         exists g. ecancel_assumption. }
  Qed.
End WithParameters.
