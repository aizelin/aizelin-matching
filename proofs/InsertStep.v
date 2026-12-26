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
From AizelinMatching Require Import Matching MatchingImpl InsertImpl MatchCode MemOrd Tactics Loop InsertLoop.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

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
    rewrite W_pred. change (4 * 3)%Z with 12%Z. wa_goal. repeat (match goal with x := _ |- _ => subst x end). rewrite W_pred in *. try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption.
  Qed.

  Global Instance spec_of_ins_step : spec_of "ins_step" :=
    fnspec! "ins_step" a st op bid /
      (s : ist) (g o : ord) (isb : bool) R,
    { requires k t m := m =* wa a ((flat_o (rev (ipr s)) ++ (enc_o g ++ flat_o (isf s)))%list) *
                           wa st [W (List.length (ipr s)); W (b2n (idone s))] * R /\
        op = W (oprice o) /\ bid = W (b2n isb) /\ Z.of_nat (oprice o) < 2 ^ 32 /\
        Z.of_nat (List.length (ipr s)) < 2 ^ 32 /\ Forall ord_ok (ipr s);
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        exists g', M =* wa a ((flat_o (rev (ipr (istep (Rof isb) o s))) ++ (enc_o g' ++ flat_o (isf (istep (Rof isb) o s))))%list) *
                       wa st [W (List.length (ipr (istep (Rof isb) o s))); W (b2n (idone (istep (Rof isb) o s)))] * R }.

  Lemma ins_step_ok : program_logic_goal_for_function! ins_step.
  Proof.
    repeat straightline.
    destruct s as [Pr Sf dn]. cbn [ipr isf idone] in *.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa2 Hm.
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
    - destruct dn eqn:Hd; [exfalso; apply Hv; unfold v; vm_compute; reflexivity|]. clear Hv.
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
      + unfold i in Hv. apply eq0_ub in Hv; [|assumption].
        destruct Pr as [|h tl]; [|cbn in Hv; discriminate].
        repeat straightline.
        straightline_call.
        { wa_goal. try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption. }
        intros (-> & -> & (kk & ->) & Hm'). repeat straightline.
        split; [close_trace|].
        exists g. unfold istep. cbn [idone ipr isf]. cbn [List.length rev flat_o flat_map List.app].
        cbn [List.length rev flat_o flat_map List.app b2n] in *.
        try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption.
      + destruct Pr as [|h tl]; [exfalso; unfold i in Hv; vm_compute in Hv; discriminate|].
        assert (Hh : ord_ok h) by (inversion H7; assumption).
        destruct Hh as (Hh1 & Hh2 & Hh3).
        change (Datatypes.length (h :: tl)) with (S (Datatypes.length tl)) in *.
        rewrite flat_o_rev_cons2 in Hm.
        seprewrite_in (wa_app a (flat_o (rev tl)) (enc_o h ++ (enc_o g ++ flat_o Sf))) Hm.
        seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev tl)))))) (enc_o h) (enc_o g ++ flat_o Sf)) Hm.
        rewrite flat_o_length, length_rev in Hm.
        rewrite <- (ins_addr a (Datatypes.length tl)) in Hm.
        change (enc_o h) with [W (oid h); W (oprice h); W (oqty h)] in Hm.
        seprewrite_in wa3 Hm.
        repeat straightline.
        destruct isb eqn:Hb.
        { hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
          { exfalso. unfold bid in Hv2. vm_compute in Hv2. congruence. }
            repeat straightline.
            hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv3.
            - unfold c, pr, op in Hv3. apply (not_ltb_iff (oprice h) (oprice o) Hh2 H5) in Hv3.
              assert (HR : Rof true (oprice h) (oprice o) = true) by exact Hv3.
              repeat straightline.
              straightline_call.
              { cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
                coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev tl)) (enc_o h ++ (enc_o g ++ flat_o Sf))).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev tl)))))) (enc_o h) (enc_o g ++ flat_o Sf)).
                rewrite flat_o_length, length_rev. rewrite <- (ins_addr a (Datatypes.length tl)).
                change (enc_o h) with [W (oid h); W (oprice h); W (oqty h)]. wa_goal. repeat (match goal with x := _ |- _ => subst x end). try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *; ecancel_assumption. }
              intros (-> & -> & (kk & ->) & Hm'). repeat straightline.
              split; [close_trace|].
              exists h. unfold istep. cbn [idone ipr isf]. rewrite HR. cbn [ipr isf idone List.length].
              change (flat_o (h :: Sf)) with (enc_o h ++ flat_o Sf).
              cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *; try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption.
            - assert (HR : Rof true (oprice h) (oprice o) = false).
              { destruct (Rof true (oprice h) (oprice o)) eqn:E; [exfalso|reflexivity].
                unfold c, pr, op in Hv3. apply (proj2 (not_ltb_iff (oprice h) (oprice o) Hh2 H5)) in E. congruence. }
              repeat straightline.
              straightline_call.
              { wa_goal. cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *; try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption. }
              intros (-> & -> & (kk & ->) & Hm'). repeat straightline.
              split; [close_trace|].
              seprewrite_in wa2 Hm'.
              exists g. unfold istep. cbn [idone ipr isf]. rewrite HR. cbn [ipr isf idone List.length].
              cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
              rewrite flat_o_rev_cons2. change (enc_o h) with [W (oid h); W (oprice h); W (oqty h)].
              coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev tl)) ([W (oid h); W (oprice h); W (oqty h)] ++ (enc_o g ++ flat_o Sf))).
              coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev tl)))))) [W (oid h); W (oprice h); W (oqty h)] (enc_o g ++ flat_o Sf)).
              rewrite flat_o_length, length_rev. rewrite <- (ins_addr a (Datatypes.length tl)).
              wa_goal. repeat (match goal with x := _ |- _ => subst x end). cbn [List.length]. unfold b2n.
              cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *; try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption.
        }
        { hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2; [|exfalso; unfold bid in Hv2; vm_compute in Hv2; congruence].
            repeat straightline.
            hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv3.
            - unfold c, pr, op in Hv3. apply (not_ltb_iff (oprice o) (oprice h) H5 Hh2) in Hv3.
              assert (HR : Rof false (oprice h) (oprice o) = true) by exact Hv3.
              repeat straightline.
              straightline_call.
              { cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
                coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev tl)) (enc_o h ++ (enc_o g ++ flat_o Sf))).
                coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev tl)))))) (enc_o h) (enc_o g ++ flat_o Sf)).
                rewrite flat_o_length, length_rev. rewrite <- (ins_addr a (Datatypes.length tl)).
                change (enc_o h) with [W (oid h); W (oprice h); W (oqty h)]. wa_goal. repeat (match goal with x := _ |- _ => subst x end). cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *; try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption. }
              intros (-> & -> & (kk & ->) & Hm'). repeat straightline.
              split; [close_trace|].
              exists h. unfold istep. cbn [idone ipr isf]. rewrite HR. cbn [ipr isf idone List.length].
              change (flat_o (h :: Sf)) with (enc_o h ++ flat_o Sf).
              cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *; try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption.
            - assert (HR : Rof false (oprice h) (oprice o) = false).
              { destruct (Rof false (oprice h) (oprice o)) eqn:E; [exfalso|reflexivity].
                unfold c, pr, op in Hv3. apply (proj2 (not_ltb_iff (oprice o) (oprice h) H5 Hh2)) in E. congruence. }
              repeat straightline.
              straightline_call.
              { wa_goal. cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *; try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption. }
              intros (-> & -> & (kk & ->) & Hm'). repeat straightline.
              split; [close_trace|].
              seprewrite_in wa2 Hm'.
              exists g. unfold istep. cbn [idone ipr isf]. rewrite HR. cbn [ipr isf idone List.length].
              cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
              rewrite flat_o_rev_cons2. change (enc_o h) with [W (oid h); W (oprice h); W (oqty h)].
              coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev tl)) ([W (oid h); W (oprice h); W (oqty h)] ++ (enc_o g ++ flat_o Sf))).
              coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev tl)))))) [W (oid h); W (oprice h); W (oqty h)] (enc_o g ++ flat_o Sf)).
              rewrite flat_o_length, length_rev. rewrite <- (ins_addr a (Datatypes.length tl)).
              wa_goal. repeat (match goal with x := _ |- _ => subst x end). cbn [List.length]. unfold b2n.
              cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *; try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption.
        }
    - destruct dn eqn:Hd.
      + repeat straightline. split; [close_trace|]. exists g.
        unfold istep. cbn [idone ipr isf]. wa_goal. cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *; try change (W 1) with (Zmod.of_Z (2 ^ 32) 1); ecancel_assumption.
      + exfalso. unfold v in Hv. vm_compute in Hv. discriminate.
  Qed.

  Global Instance spec_of_ins_put : spec_of "ins_put" :=
    fnspec! "ins_put" a st id price qty / (Pr S : list ord) (g o : ord) (d : word) R,
    { requires k t m := m =* wa a ((flat_o (rev Pr) ++ (enc_o g ++ flat_o S))%list) * wa st [W (List.length Pr); d] * R /\
        id = W (oid o) /\ price = W (oprice o) /\ qty = W (oqty o);
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        M =* wa a ((flat_o (rev Pr) ++ (enc_o o ++ flat_o S))%list) * wa st [W (List.length Pr); d] * R }.

  Lemma ins_put_ok : program_logic_goal_for_function! ins_put.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa2 Hm.
    seprewrite_in (wa_app a (flat_o (rev Pr)) (enc_o g ++ flat_o S)) Hm.
    seprewrite_in (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev Pr)))))) (enc_o g) (flat_o S)) Hm.
    rewrite flat_o_length, length_rev in Hm.
    rewrite <- (put_addr a (Datatypes.length Pr)) in Hm.
    change (enc_o g) with [W (oid g); W (oprice g); W (oqty g)] in Hm.
    seprewrite_in wa3 Hm.
    cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
    repeat straightline.
    split; [close_trace|].
    coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev Pr)) (enc_o o ++ flat_o S)).
    coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (List.length (flat_o (rev Pr)))))) (enc_o o) (flat_o S)).
    rewrite flat_o_length, length_rev. rewrite <- (put_addr a (Datatypes.length Pr)).
    change (enc_o o) with [W (oid o); W (oprice o); W (oqty o)]. wa_goal.
    repeat (match goal with x := _ |- _ => subst x end). cbn [Datatypes.length Z.of_nat Pos.of_succ_nat Pos.succ] in *.
    ecancel_assumption.
  Qed.

  Global Instance spec_of_ins_run : spec_of "ins_run" :=
    fnspec! "ins_run" a n st id price qty bid / (l : list ord) (g o : ord) (isb : bool) (x y : word) R,
    { requires k t m := m =* wa a ((flat_o (rev l) ++ enc_o g)%list) * wa st [x; y] * R /\
        n = W (List.length l) /\ id = W (oid o) /\ price = W (oprice o) /\ qty = W (oqty o) /\ bid = W (b2n isb) /\
        Z.of_nat (List.length l) < 2 ^ 32 /\ Z.of_nat (oprice o) < 2 ^ 32 /\ Forall ord_ok l;
      ensures K T M := T = t /\ (exists k', K = k' ++ k) /\
        exists x' y', M =* wa a (flat_o (rev (insert (Rof isb) o l))) * wa st [x'; y'] * R }.

  Lemma ins_run_ok : program_logic_goal_for_function! ins_run.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa2 Hm.
    repeat straightline.
    set (cr := Rof isb).
    set (s0 := mkist l [] false).
    assert (Hi0 : iinv (Datatypes.length l) s0) by (unfold iinv, s0; cbn; split; assumption || lia).
    eapply LeakageWeakestPreconditionProperties.Proper_cmd; [|
      refine (while_counter_var functions _ _ "n" (Datatypes.length l)
        (fun j m' => exists g', (wa a ((flat_o (rev (ipr (iiter j cr o s0))) ++ (enc_o g' ++ flat_o (isf (iiter j cr o s0))))%list) ⋆
              (wa st [W (Datatypes.length (ipr (iiter j cr o s0))); W (b2n (idone (iiter j cr o s0)))] ⋆ R))%sep m')
        ltac:(assumption) ?[Hb1] ltac:(discriminate) ?[Hstep1] _ _ _ 0%nat ltac:(lia) ?[Hinv1])].
    4: { exists g. cbn [iiter]. unfold s0. cbn [ipr isf idone flat_o flat_map]. rewrite app_nil_r.
         change (W (b2n false)) with (Zmod.of_Z (2 ^ 32) 0). wa_goal. ecancel_assumption. }
    3: { intros j mA kA trA Hj (g' & Hm2).
         destruct (iinv_iiter (Datatypes.length l) j cr o s0 Hi0) as (HI1 & HI2).
         repeat straightline.
         straightline_call.
         { refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
           - ecancel_assumption.
           - reflexivity.
           - reflexivity.
           - assumption.
           - lia.
           - assumption. }
         intros (-> & -> & (kk & ->) & g2 & Hm3).
         repeat straightline.
         split; [close_trace|].
         split; [reflexivity|].
         split.
         { unfold l1, l'. rewrite map.put_put_same. f_equal. unfold t. exact (eq_sym (W_S j)). }
         exists g2. rewrite iiter_S_r. ecancel_assumption. }
    2: { unfold l0. repeat (rewrite map.get_put_diff by (intro; discriminate)). rewrite map.get_put_same. reflexivity. }
    1: { cbv [Morphisms.pointwise_relation Basics.impl].
         intros k1 t1 mq1 lq1 ((kx1 & ->) & -> & -> & g' & Hm2).
         pose proof (iiter_insert (Datatypes.length l) cr o l ltac:(lia)) as Hins.
         fold s0 in Hins.
         destruct (iinv_iiter (Datatypes.length l) (Datatypes.length l) cr o s0 Hi0) as (HI1 & HI2).
         repeat straightline.
         straightline_call.
         { refine (conj _ (conj _ (conj _ _))).
           - ecancel_assumption.
           - reflexivity.
           - reflexivity.
           - reflexivity. }
         intros (-> & -> & (kk & ->) & Hm3).
         repeat straightline.
         split; [close_trace|].
         rewrite (flat_o_rev_insert cr o l _ _ Hins).
         eexists _, _. ecancel_assumption. }
  Qed.
End WithParameters.
