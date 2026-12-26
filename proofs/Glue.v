(** Collage des boucles d'appariement, d'insertion, d'annulation et de recherche d'identifiant. *)
Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface coqutil.Map.Properties bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties coqutil.Byte.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import List ZArith Lia String Classes.RelationClasses Bool.
Import ListNotations.
From AizelinMatching Require Import Matching Capacity MatchingImpl InsertImpl CancelImpl MatchCode GlueCode MemOrd Tactics Loop MatchStep MatchRun InsertStep CancelStep HasId GlueSpec.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Local Notation word := (bits 32).

Lemma hasf_rev i l : hasf i (rev l) = hasf i l.
Proof. unfold hasf. induction l as [|h t IH]; cbn; [reflexivity|]. rewrite existsb_app, IH. cbn. rewrite orb_false_r, orb_comm. reflexivity. Qed.

Section WithParameters.
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.
  Context {ext_spec: LeakageSemantics.ExtSpec} {ext_spec_ok: LeakageSemantics.ext_spec.ok ext_spec}.

  Global Instance spec_of_lim_check : spec_of "lim_check" :=
    fnspec! "lim_check" same ns opp no tmp id /
      (L O : list ord) (i : nat) (z : word) R ~> r,
    { requires k tr m := m =* wa same (flat_o (rev L)) * wa opp (flat_o (rev O)) * wa tmp [z] * R /\
        ns = W (List.length L) /\ no = W (List.length O) /\ id = W i /\
        Z.of_nat (List.length L) < 2 ^ 32 /\ Z.of_nat (List.length O) < 2 ^ 32 /\ Z.of_nat i < 2 ^ 32 /\
        Forall ord_ok L /\ Forall ord_ok O;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        (exists z', M =* wa same (flat_o (rev L)) * wa opp (flat_o (rev O)) * wa tmp [z'] * R) /\
        r = W (b2n (hasf i L || hasf i O)) }.

  Lemma lim_check_ok : program_logic_goal_for_function! lim_check.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - ecancel_assumption.
      - unfold ns. rewrite length_rev. reflexivity.
      - reflexivity.
      - rewrite length_rev. assumption.
      - assumption.
      - apply Forall_rev. assumption. }
    intros (-> & -> & (kk & ->) & Hm1).
    seprewrite_in wa1 Hm1. repeat straightline.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - coqutil.Map.SeparationLogic.seprewrite wa1. ecancel_assumption.
      - unfold no. rewrite length_rev. reflexivity.
      - reflexivity.
      - rewrite length_rev. assumption.
      - assumption.
      - apply Forall_rev. assumption. }
    intros (-> & -> & (kk2 & ->) & Hm2).
    seprewrite_in wa1 Hm2. repeat straightline.
    split; [close_trace|].
    split; [eexists; coqutil.Map.SeparationLogic.seprewrite wa1; repeat (match goal with y := _ |- _ => subst y end); ecancel_assumption|].
    repeat (match goal with y := _ |- _ => subst y end).
    rewrite !hasf_rev.
    destruct (hasf i L), (hasf i O); vm_compute; reflexivity.
  Qed.

  Global Instance spec_of_lim_match : spec_of "lim_match" :=
    fnspec! "lim_match" opp nop out tmp id price qty buy /
      (O OS : list ord) (pad : list (word * word * word * word)) (x0 x1 x2 x3 : word) (isb : bool) (i p q : nat) R,
    { requires k tr m := m =* wa opp (flat_o ((rev O ++ OS)%list)) * wa nop [W (List.length O)] * wa out (flatw pad) *
                           wa tmp [x0; x1; x2; x3] * R /\
        id = W i /\ price = W p /\ qty = W q /\ buy = W (b2n isb) /\
        Z.of_nat (List.length O) < 2 ^ 32 /\ Z.of_nat p < 2 ^ 32 /\ Z.of_nat q < 2 ^ 32 /\
        Forall ord_ok O /\ (List.length O < List.length pad)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists OS' pad' d, M =* wa opp (flat_o ((rev (mopp (match_ (cross_of isb p) i q O)) ++ OS')%list)) *
          wa nop [W (List.length (mopp (match_ (cross_of isb p) i q O)))] *
          wa out ((flat_t (mts (match_ (cross_of isb p) i q O)) ++ flatw pad')%list) *
          wa tmp [W (mq (match_ (cross_of isb p) i q O)); W (List.length (mts (match_ (cross_of isb p) i q O)));
                  W (b2n d); W (List.length O - List.length (mopp (match_ (cross_of isb p) i q O)))] * R /\
        (List.length (mts (match_ (cross_of isb p) i q O)) + List.length pad' = List.length pad)%nat /\
        (List.length (mopp (match_ (cross_of isb p) i q O)) + List.length OS' = List.length O + List.length OS)%nat }.

  Lemma lim_match_ok : program_logic_goal_for_function! lim_match.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa4 Hm. seprewrite_in wa1 Hm.
    repeat straightline.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
      - unfold stm. cbn [sq scur sacc sdone spops]. wa_goal. repeat (match goal with y := _ |- _ => subst y end). cbn [List.length b2n].
        change (W 0) with (Zmod.of_Z (2 ^ 32) 0). ecancel_assumption.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - assumption.
      - assumption.
      - assumption.
      - assumption.
      - assumption. }
    intros (-> & -> & (kk & ->) & OS' & pad' & d & Hm' & Hlen & HlenO).
    unfold stm in Hm'. cbn [sq scur sacc sdone spops] in Hm'. seprewrite_in wa4 Hm'.
    repeat straightline.
    split; [close_trace|].
    exists OS', pad', d.
    pose proof (match_ids_len (cross_of isb p) i O q) as Hle. 
    split.
    - repeat (match goal with y := _ |- _ => subst y end).
      rewrite (W_sub (Datatypes.length O) (Datatypes.length (mopp (match_ (cross_of isb p) i q O)))) in * by exact Hle.
      wa_goal. coqutil.Map.SeparationLogic.seprewrite (wa1 nop (W (Datatypes.length (mopp (match_ (cross_of isb p) i q O))))).
      assert (E : forall a b : word, (a - (a - b))%Zmod = b) by (intros; ring). rewrite E in *. ecancel_assumption.
    - split; assumption.
  Qed.

  Global Instance spec_of_lim_rest : spec_of "lim_rest" :=
    fnspec! "lim_rest" same nsp ns tmp id price rest buy /
      (L : list ord) (g : ord) (x y : word) (isb : bool) (i p r : nat) R,
    { requires k tr m := m =* wa same ((flat_o (rev L) ++ enc_o g)%list) * wa nsp [W (List.length L)] * wa tmp [x; y] * R /\
        ns = W (List.length L) /\ id = W i /\ price = W p /\ rest = W r /\ buy = W (b2n isb) /\
        Z.of_nat (List.length L) < 2 ^ 32 /\ Z.of_nat p < 2 ^ 32 /\ Forall ord_ok L;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists x' y', M =* wa same (flat_o (rev (insert (Rof isb) (mkord i p r) L))) * wa nsp [W (S (List.length L))] *
                       wa tmp [x'; y'] * R }.

  Lemma lim_rest_ok : program_logic_goal_for_function! lim_rest.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      - ecancel_assumption.
      - reflexivity.
      - lazymatch goal with |- _ = W (oid ?o) => unify o (mkord i p r) end. reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - assumption.
      - assumption.
      - assumption. }
    intros (-> & -> & (kk & ->) & x' & y' & Hm').
    seprewrite_in wa1 Hm'.
    repeat straightline.
    split; [close_trace|].
    exists x', y'.
    repeat (match goal with yy := _ |- _ => subst yy end).
    rewrite <- W_S in *. coqutil.Map.SeparationLogic.seprewrite (wa1 nsp (W (S (Datatypes.length L)))). 
    ecancel_assumption.
  Qed.

  Global Instance spec_of_limit : spec_of "limit" :=
    fnspec! "limit" sp id price qty buy cap /
      (same nsp opp nop out tmp res : word) (L O SS OS : list ord) (pad : list (word * word * word * word)) (x0 x1 x2 x3 r0 r1 r2 r3 : word)
      (isb : bool) (i p q capn : nat) R,
    { requires k tr m := m =* wa sp [same; nsp; opp; nop; out; tmp; res] * wa same (flat_o ((rev L ++ SS)%list)) * wa nsp [W (List.length L)] *
                           wa opp (flat_o ((rev O ++ OS)%list)) * wa nop [W (List.length O)] * wa out (flatw pad) *
                           wa tmp [x0; x1; x2; x3] * wa res [r0; r1; r2; r3] * R /\
        id = W i /\ price = W p /\ qty = W q /\ buy = W (b2n isb) /\ cap = W capn /\
        (List.length L + List.length SS = capn)%nat /\
        Z.of_nat (List.length L) < 2 ^ 32 /\ Z.of_nat (List.length O) < 2 ^ 32 /\ Z.of_nat capn < 2 ^ 32 /\
        Z.of_nat p < 2 ^ 32 /\ Z.of_nat q < 2 ^ 32 /\ Z.of_nat i < 2 ^ 32 /\
        Forall ord_ok L /\ Forall ord_ok O /\ (List.length O < List.length pad)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        if Nat.ltb (List.length L) capn then
          (let '(L', O', ts, rest, drop) := limr isb L O i p q in
           exists SS' OS' pad' y0 y1 y2 y3, M =* wa sp [same; nsp; opp; nop; out; tmp; res] * wa same (flat_o ((rev L' ++ SS')%list)) * wa nsp [W (List.length L')] *
                wa opp (flat_o ((rev O' ++ OS')%list)) * wa nop [W (List.length O')] *
                wa out ((flat_t ts ++ flatw pad')%list) * wa tmp [y0; y1; y2; y3] *
                wa res [W (List.length ts); W rest; W drop; bits.of_Z 32 0] * R /\
           (List.length L' + List.length SS' = capn)%nat /\ (List.length ts + List.length pad' = List.length pad)%nat /\
           (List.length O' + List.length OS' = List.length O + List.length OS)%nat)
        else
          M =* wa sp [same; nsp; opp; nop; out; tmp; res] * wa same (flat_o ((rev L ++ SS)%list)) * wa nsp [W (List.length L)] *
               wa opp (flat_o ((rev O ++ OS)%list)) * wa nop [W (List.length O)] * wa out (flatw pad) *
               wa tmp [x0; x1; x2; x3] * wa res [bits.of_Z 32 0; bits.of_Z 32 0; W q; bits.of_Z 32 2] * R }.

  Lemma limit_ok : program_logic_goal_for_function! limit.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in (wa7 sp same nsp opp nop out tmp res) Hm.
    seprewrite_in wa1 Hm. seprewrite_in wa1 Hm. seprewrite_in wa4 Hm. seprewrite_in wa4 Hm.
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
    - apply ub_iff in Hv. repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      match goal with Hb1 : Z.of_nat (Datatypes.length L) < 2 ^ 32, Hb2 : Z.of_nat capn < 2 ^ 32 |- _ =>
        rewrite (W_ltb _ _ Hb1 Hb2) in Hv end.
      assert (Hlb : Nat.ltb (Datatypes.length L) capn = true) by exact Hv. assert (Hlt : (Datatypes.length L < capn)%nat) by (apply Nat.ltb_lt; exact Hv).
      destruct SS as [|g SS1]; [cbn in *; lia|].
      rewrite flat_o_app in Hm. rewrite (flat_o_app (rev O) OS) in Hm.
      seprewrite_in (wa_app same (flat_o (rev L)) (flat_o (g :: SS1))) Hm.
      seprewrite_in (wa_app opp (flat_o (rev O)) (flat_o OS)) Hm.
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
        - coqutil.Map.SeparationLogic.seprewrite wa1. ecancel_assumption.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption. }
      intros (rr & -> & -> & (kk & ->) & (z' & Hm1) & Hr). seprewrite_in (wa1 tmp z') Hm1. repeat straightline.
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
      { (* rejet *)
        repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end).
        match goal with Hq : Z.of_nat q < 2 ^ 32 |- _ => apply (or_cond q _ Hq) in Hv2 end.
        assert (RJ : (Nat.eqb q 0 || hasf i L || hasf i O)%bool = true) by (rewrite <- orb_assoc; exact Hv2).
        repeat straightline.
        split; [close_trace|].
        rewrite Hlb. unfold limr. rewrite RJ. cbn [fst snd].
        exists (g :: SS1), OS, pad, z', x1, x2, x3.
        split; [|split; [cbn in *; lia|split; [cbn; lia|cbn; lia]]].
        rewrite flat_o_app. rewrite (flat_o_app (rev O) OS).
        coqutil.Map.SeparationLogic.seprewrite (wa_app same (flat_o (rev L)) (flat_o (g :: SS1))).
        coqutil.Map.SeparationLogic.seprewrite (wa_app opp (flat_o (rev O)) (flat_o OS)).
        coqutil.Map.SeparationLogic.seprewrite (wa1 nsp (W (Datatypes.length L))).
        coqutil.Map.SeparationLogic.seprewrite (wa1 nop (W (Datatypes.length O))).
        wa_goal. repeat (match goal with y := _ |- _ => subst y end). cbn [Datatypes.length List.app].
        change (W 0) with (Zmod.of_Z (2 ^ 32) 0) in *.
        change (flat_t []) with (@nil word). cbn [List.app]. ecancel_assumption. }
      { (* accepté *)
        repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end).
        match goal with Hq : Z.of_nat q < 2 ^ 32 |- _ => apply (or_cond0 q _ Hq) in Hv2 end.
        assert (RJ : (Nat.eqb q 0 || hasf i L || hasf i O)%bool = false) by (rewrite <- orb_assoc; exact Hv2).
        repeat straightline.
        straightline_call.
        { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
          - rewrite (flat_o_app (rev O) OS). 
            coqutil.Map.SeparationLogic.seprewrite (wa_app opp (flat_o (rev O)) (flat_o OS)).
            coqutil.Map.SeparationLogic.seprewrite wa1. wa_goal.
            repeat (match goal with y := _ |- _ => subst y end). ecancel_assumption.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - assumption.
          - assumption.
          - assumption.
          - assumption.
          - match goal with Hb : (Datatypes.length O < Datatypes.length pad)%nat |- _ => exact Hb end. }
        intros (-> & -> & (kk3 & ->) & OS' & pad' & d & Hm' & Hlen' & HlenO').
        seprewrite_in wa4 Hm'.
        repeat straightline.
        hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv3.
        { (* reste non nul : pose du reliquat *)
          set (mr := match_ (cross_of isb p) i q O) in *.
          assert (Hmq : Z.of_nat (mq mr) < 2 ^ 32).
          { destruct (match_conserve (cross_of isb p) i O q) as [Hc _]. subst mr.
            match goal with Hq : Z.of_nat q < 2 ^ 32 |- _ => change (2 ^ 32)%Z with 4294967296%Z in *; lia end. }
          assert (Hnz : mq mr <> 0%nat).
          { repeat (match goal with y := _ |- _ => progress (unfold y in Hv3) end).
            apply ub_iff in Hv3. unfold mr in *. change (Zmod.of_Z (2 ^ 32) 0) with (W 0) in Hv3.
            rewrite (W_eqb (mq (match_ (cross_of isb p) i q O)) 0 Hmq ltac:(cbn; lia)) in Hv3.
            destruct (Nat.eqb (mq (match_ (cross_of isb p) i q O)) 0) eqn:E; vm_compute in Hv3; [discriminate|].
            apply Nat.eqb_neq in E. exact E. }
          repeat straightline.
          match goal with Hx : sep _ _ _ |- _ => rename Hx into Hc end.
          change (flat_o (g :: SS1)) with (enc_o g ++ flat_o SS1) in Hc.
          seprewrite_in (wa_app (Zmod.add same (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev L)))))) (enc_o g) (flat_o SS1)) Hc.
          straightline_call.
          { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
            - coqutil.Map.SeparationLogic.seprewrite (wa_app same (flat_o (rev L)) (enc_o g)).
              coqutil.Map.SeparationLogic.seprewrite wa1. wa_goal.
              repeat (match goal with y := _ |- _ => subst y end). ecancel_assumption.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - assumption.
            - assumption.
            - assumption. }
          intros (-> & -> & (kk4 & ->) & x' & y' & Hm5).
          seprewrite_in wa1 Hm5. seprewrite_in (wa2 tmp x' y') Hm5.
          repeat straightline.
          split; [close_trace|].
          rewrite Hlb. unfold limr. rewrite RJ. fold mr.
          assert (Hn0 : Nat.eqb (mq mr) 0 = false) by (apply Nat.eqb_neq; exact Hnz).
          rewrite Hn0. cbn [fst snd].
          eexists SS1, OS', pad', _, _, _, _.
          split; [|split; [rewrite insert_length; cbn in *; lia|split; [unfold mr in *; lia|unfold mr in *; lia]]].
          assert (Eadr : Zmod.add (Zmod.add same (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev L))))))
                                  (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (enc_o g))))
                          = Zmod.add same (bits.of_Z 32 (4 * Z.of_nat (3 * S (Datatypes.length L))))).
          { rewrite addr_add. f_equal. f_equal. rewrite flat_o_length, length_rev. cbn [Datatypes.length enc_o]. lia. }
          rewrite Eadr in Hm5.
          rewrite flat_o_app.
          coqutil.Map.SeparationLogic.seprewrite (wa_app same (flat_o (rev (insert (Rof isb) {| oid := i; oprice := p; oqty := mq mr |} L))) (flat_o SS1)).
          rewrite flat_o_length, length_rev, insert_length.
          coqutil.Map.SeparationLogic.seprewrite (wa1 nsp (W (S (Datatypes.length L)))).
          wa_goal. repeat (match goal with y := _ |- _ => subst y end).
          change (W 0) with (Zmod.of_Z (2 ^ 32) 0) in *.
          ecancel_assumption. }
        { (* reste nul *)
          set (mr := match_ (cross_of isb p) i q O) in *.
          assert (Hmq : Z.of_nat (mq mr) < 2 ^ 32).
          { destruct (match_conserve (cross_of isb p) i O q) as [Hc _]. subst mr.
            match goal with Hq : Z.of_nat q < 2 ^ 32 |- _ => change (2 ^ 32)%Z with 4294967296%Z in *; lia end. }
          assert (Hz : mq mr = 0%nat).
          { destruct (Nat.eqb_spec (mq mr) 0) as [E|E]; [exact E|exfalso].
            repeat (match goal with y := _ |- _ => progress (unfold y in Hv3) end).
            unfold mr in E, Hmq. apply ub_iff0 in Hv3. change (Zmod.of_Z (2 ^ 32) 0) with (W 0) in Hv3. rewrite (W_eqb (mq (match_ (cross_of isb p) i q O)) 0 Hmq ltac:(cbn; lia)), (proj2 (Nat.eqb_neq _ _) E) in Hv3. vm_compute in Hv3. discriminate. }
          repeat straightline.
          split; [close_trace|].
          rewrite Hlb. unfold limr. rewrite RJ. fold mr. rewrite Hz. rewrite (Nat.eqb_refl 0). cbn [fst snd].
          eexists (g :: SS1), OS', pad', _, _, _, _.
          split; [|split; [cbn in *; lia|split; [unfold mr in *; lia|unfold mr in *; lia]]].
          rewrite flat_o_app.
          coqutil.Map.SeparationLogic.seprewrite (wa_app same (flat_o (rev L)) (flat_o (g :: SS1))).
          coqutil.Map.SeparationLogic.seprewrite (wa1 nsp (W (Datatypes.length L))).
          wa_goal. repeat (match goal with y := _ |- _ => subst y end).
          rewrite Hz in *. change (W 0) with (Zmod.of_Z (2 ^ 32) 0) in *. ecancel_assumption. }
      }
    - (* côté plein *)
      repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end).
      apply ub_iff0 in Hv.
      match goal with Hb1 : Z.of_nat (Datatypes.length L) < 2 ^ 32, Hb2 : Z.of_nat capn < 2 ^ 32 |- _ =>
        rewrite (W_ltb _ _ Hb1 Hb2) in Hv end.
      repeat straightline.
      split; [close_trace|].
      rewrite Hv.
      coqutil.Map.SeparationLogic.seprewrite (wa1 nsp (W (Datatypes.length L))).
      coqutil.Map.SeparationLogic.seprewrite (wa1 nop (W (Datatypes.length O))).
      wa_goal. repeat (match goal with y := _ |- _ => subst y end).
      change (W 0) with (Zmod.of_Z (2 ^ 32) 0) in *. change (W 2) with (Zmod.of_Z (2 ^ 32) 2) in *.
      ecancel_assumption.
  Qed.

  Global Instance spec_of_market : spec_of "market" :=
    fnspec! "market" opp nop out tmp res id qty buy /
      (O OS : list ord) (pad : list (word * word * word * word)) (x0 x1 x2 x3 r0 r1 r2 r3 : word)
      (isb : bool) (i q : nat) R,
    { requires k tr m := m =* wa opp (flat_o ((rev O ++ OS)%list)) * wa nop [W (List.length O)] * wa out (flatw pad) *
                           wa tmp [x0; x1; x2; x3] * wa res [r0; r1; r2; r3] * R /\
        id = W i /\ qty = W q /\ buy = W (b2n isb) /\
        Z.of_nat (List.length O) < 2 ^ 32 /\ Z.of_nat q < 2 ^ 32 /\ Z.of_nat i < 2 ^ 32 /\
        Forall ord_ok O /\ (List.length O < List.length pad)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists OS' pad' y0 y1 y2 y3, M =* wa opp (flat_o ((rev (mopp (match_ (fun _ => true) i q O)) ++ OS')%list)) *
          wa nop [W (List.length (mopp (match_ (fun _ => true) i q O)))] *
          wa out ((flat_t (mts (match_ (fun _ => true) i q O)) ++ flatw pad')%list) * wa tmp [y0; y1; y2; y3] *
          wa res [W (List.length (mts (match_ (fun _ => true) i q O))); bits.of_Z 32 0; W (mq (match_ (fun _ => true) i q O)); bits.of_Z 32 0] * R /\
        (List.length (mts (match_ (fun _ => true) i q O)) + List.length pad' = List.length pad)%nat /\
        (List.length (mopp (match_ (fun _ => true) i q O)) + List.length OS' = List.length O + List.length OS)%nat }.

  Lemma market_ok : program_logic_goal_for_function! market.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa1 Hm. seprewrite_in wa4 Hm. seprewrite_in wa4 Hm.
    repeat straightline.
    assert (Hu : Zmod.unsigned price = (if isb then 4294967295 else 0)%Z) by (subst price buy; destruct isb; vm_compute; reflexivity).
    set (pr := Z.to_nat (Zmod.unsigned price)).
    assert (Hpz : Z.of_nat pr = (if isb then 4294967295 else 0)%Z).
    { unfold pr. rewrite Z2Nat.id; [exact Hu|]. rewrite Hu. destruct isb; lia. }
    assert (Hpr : price = W pr) by (unfold W; rewrite Hpz, <- Hu; symmetry; apply Zmod.of_Z_unsigned).
    assert (Hpb : Z.of_nat pr < 2 ^ 32) by (rewrite Hpz; destruct isb; cbn; lia).
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
      - coqutil.Map.SeparationLogic.seprewrite wa1. wa_goal. repeat (match goal with y := _ |- _ => subst y end). ecancel_assumption.
      - reflexivity.
      - exact Hpr.
      - reflexivity.
      - reflexivity.
      - assumption.
      - exact Hpb.
      - assumption.
      - assumption.
      - assumption. }
    assert (Hext : match_ (cross_of isb pr) i q O = match_ (fun _ => true) i q O).
    { apply match_cross_ext. intros o Ho. rewrite Forall_forall in *.
      match goal with HF : forall x, In x O -> ord_ok x |- _ => destruct (HF o Ho) as (Ho1 & Ho2 & Ho3) end.
      destruct isb; cbn [cross_of]; apply Nat.leb_le; [|lia]. rewrite Hpz in *. lia. }
    intros (-> & -> & (kk & ->) & OS' & pad' & d & Hm' & Hlen' & HlenO').
    rewrite Hext in Hm', Hlen', HlenO'.
    seprewrite_in wa4 Hm'.
    repeat straightline.
    split; [close_trace|].
    exists OS', pad'. eexists _, _, _, _.
    split; [|split; [exact Hlen'|exact HlenO']].
    wa_goal.
    repeat (match goal with y := _ |- _ => subst y end).
    change (W 0) with (Zmod.of_Z (2 ^ 32) 0) in *. ecancel_assumption.
  Qed.

  Global Instance spec_of_cancel_side : spec_of "cancel_side" :=
    fnspec! "cancel_side" a np tmp id /
      (L SS : list ord) (i : nat) (x y : word) R ~> q,
    { requires k tr m := m =* wa a (flat_o ((rev L ++ SS)%list)) * wa np [W (List.length L)] * wa tmp [x; y] * R /\
        id = W i /\ Z.of_nat (List.length L) < 2 ^ 32 /\ Z.of_nat i < 2 ^ 32 /\ Forall ord_ok L /\ NoDup (map oid L);
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        (exists SS' z0 z1, M =* wa a (flat_o ((rev (rm i L) ++ SS')%list)) * wa np [W (List.length (rm i L))] * wa tmp [z0; z1] * R /\
           (List.length (rm i L) + List.length SS' = List.length L + List.length SS)%nat) /\
        q = W (rmq i L) }.

  Lemma cancel_side_ok : program_logic_goal_for_function! cancel_side.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa1 Hm. seprewrite_in wa2 Hm.
    rewrite flat_o_app in Hm.
    seprewrite_in (wa_app a (flat_o (rev L)) (flat_o SS)) Hm.
    repeat straightline.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      - coqutil.Map.SeparationLogic.seprewrite wa2. ecancel_assumption.
      - reflexivity.
      - reflexivity.
      - assumption.
      - assumption.
      - assumption.
      - assumption. }
    intros (-> & -> & (kk & ->) & g & Hm').
    seprewrite_in wa2 Hm'.
    repeat straightline.
    split; [close_trace|].
    split; [|subst q; reflexivity].
    pose proof (rm_length i L) as Hrl.
    assert (Hlr : Datatypes.length (flat_o (rev L)) = (3 * Datatypes.length L)%nat) by (rewrite flat_o_length, length_rev; reflexivity).
    repeat (match goal with yy := _ |- _ => subst yy end).
    destruct (hasid i L) eqn:Hh; unfold hcell in Hm'; cbn [b2n b2n_] in *.
    - (* trouvé *)
      eexists (g :: SS), _, _.
      split; [|cbn [Datatypes.length] in *; lia].
      match goal with Hx : sep _ _ _ |- _ => unfold hcell in Hx; seprewrite_in (wa_app a (flat_o (rev (rm i L))) (enc_o g)) Hx end.
      rewrite flat_o_app. change (flat_o (g :: SS)) with (enc_o g ++ flat_o SS).
      coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev (rm i L))) (enc_o g ++ flat_o SS)).
      coqutil.Map.SeparationLogic.seprewrite (wa_app (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev (rm i L))))))) (enc_o g) (flat_o SS)).
      assert (Eq : Zmod.add (Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev (rm i L)))))))
                            (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (enc_o g))))
                   = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev L)))))).
      { apply adr_eq. rewrite !flat_o_length, !length_rev. cbn [Datatypes.length enc_o]. lia. }
      rewrite Eq.
      assert (Hrm : Datatypes.length (rm i L) = (Datatypes.length L - 1)%nat) by (cbn in Hrl; lia).
      rewrite Hrm. rewrite (W_sub (Datatypes.length L) 1) by (cbn in Hrl; lia).
      coqutil.Map.SeparationLogic.seprewrite (wa1 np (Zmod.sub (W (Datatypes.length L)) (W 1))).
      wa_goal. change (W 1) with (Zmod.of_Z (2 ^ 32) 1) in *.
      ecancel_assumption.
    - eexists SS, _, _.
      split; [|cbn [Datatypes.length] in *; lia].
      match goal with Hx : sep _ _ _ |- _ => unfold hcell in Hx; rewrite app_nil_r in Hx end.
      assert (Hrm : Datatypes.length (rm i L) = Datatypes.length L) by (cbn in Hrl; lia).
      assert (Eq : Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev (rm i L))))))
                   = Zmod.add a (bits.of_Z 32 (4 * Z.of_nat (Datatypes.length (flat_o (rev L)))))).
      { f_equal. f_equal. rewrite !flat_o_length, !length_rev, Hrm. reflexivity. }
      rewrite flat_o_app.
      coqutil.Map.SeparationLogic.seprewrite (wa_app a (flat_o (rev (rm i L))) (flat_o SS)).
      rewrite Eq.
      rewrite Hrm. assert (E0 : forall x : word, Zmod.sub x (Zmod.of_Z (2 ^ 32) 0) = x) by (intros xw; ring). change (W 0) with (Zmod.of_Z (2 ^ 32) 0) in *. rewrite E0 in *.
      coqutil.Map.SeparationLogic.seprewrite (wa1 np (W (Datatypes.length L))).
      wa_goal. change (W 0) with (Zmod.of_Z (2 ^ 32) 0) in *.
      ecancel_assumption.
  Qed.

  Global Instance spec_of_cancel : spec_of "cancel" :=
    fnspec! "cancel" bids nbp asks nap tmp res id /
      (L SS A SA : list ord) (i : nat) (x y r0 r1 r2 r3 : word) R,
    { requires k tr m := m =* wa bids (flat_o ((rev L ++ SS)%list)) * wa nbp [W (List.length L)] *
                           wa asks (flat_o ((rev A ++ SA)%list)) * wa nap [W (List.length A)] *
                           wa tmp [x; y] * wa res [r0; r1; r2; r3] * R /\
        id = W i /\ Z.of_nat (List.length L) < 2 ^ 32 /\ Z.of_nat (List.length A) < 2 ^ 32 /\ Z.of_nat i < 2 ^ 32 /\
        Forall ord_ok L /\ Forall ord_ok A /\ NoDup (map oid L) /\ NoDup (map oid A);
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists SS' SA' z0 z1, M =* wa bids (flat_o ((rev (rm i L) ++ SS')%list)) * wa nbp [W (List.length (rm i L))] *
          wa asks (flat_o ((rev (rm i A) ++ SA')%list)) * wa nap [W (List.length (rm i A))] *
          wa tmp [z0; z1] * wa res [bits.of_Z 32 0; bits.of_Z 32 0; W (rmq i L + rmq i A); bits.of_Z 32 0] * R /\
        (List.length (rm i L) + List.length SS' = List.length L + List.length SS)%nat /\
        (List.length (rm i A) + List.length SA' = List.length A + List.length SA)%nat }.

  Lemma cancel_ok : program_logic_goal_for_function! cancel.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end. seprewrite_in wa4 Hm.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - ecancel_assumption.
      - reflexivity.
      - assumption.
      - assumption.
      - assumption.
      - assumption. }
    intros (rr & -> & -> & (kk & ->) & (SS' & z0 & z1 & Hm1 & Hl1) & Hr).
    repeat straightline.
    straightline_call.
    { refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - ecancel_assumption.
      - reflexivity.
      - assumption.
      - assumption.
      - assumption.
      - assumption. }
    intros (rr2 & -> & -> & (kk2 & ->) & (SA' & w0 & w1 & Hm2 & Hl2) & Hr2).
    repeat straightline.
    split; [close_trace|].
    eexists SS', SA', _, _.
    split; [|split; assumption].
    wa_goal. repeat (match goal with yy := _ |- _ => subst yy end).
    rewrite W_add. change (W 0) with (Zmod.of_Z (2 ^ 32) 0) in *.
    match goal with Hx : sep _ _ _ |- _ => seprewrite_in (wa2 tmp w0 w1) Hx end. ecancel_assumption.
  Qed.

  Global Instance spec_of_book_step : spec_of "book_step" :=
    fnspec! "book_step" bk kind side id price qty cap /
      (bids_p nbp asks_p nap out tmp res : word) (b : book) (SB SA : list ord) (pad : list (word * word * word * word)) (x0 x1 x2 x3 r0 r1 r2 r3 : word)
      (e : event) (capn : nat) R,
    { requires k tr m := m =* wa bk [bids_p; nbp; asks_p; nap; out; tmp; res] * wa (Zmod.add bk (bits.of_Z 32 28)) [asks_p; nap; bids_p; nbp; out; tmp; res] * wa bids_p (flat_o ((rev (bids b) ++ SB)%list)) * wa nbp [W (List.length (bids b))] *
                           wa asks_p (flat_o ((rev (asks b) ++ SA)%list)) * wa nap [W (List.length (asks b))] *
                           wa out (flatw pad) * wa tmp [x0; x1; x2; x3] * wa res [r0; r1; r2; r3] * R /\
        kind = W (ev_kind e) /\ (ev_kind e <> 2%nat -> side = W (b2n (ev_buy e))) /\ id = W (ev_id e) /\
        (ev_kind e = 0%nat -> price = W (ev_price e)) /\ (ev_kind e <> 2%nat -> qty = W (ev_qty e)) /\ cap = W capn /\
        Inv b /\ Forall ord_ok (bids b) /\ Forall ord_ok (asks b) /\
        (List.length (bids b) + List.length SB = capn)%nat /\ (List.length (asks b) + List.length SA = capn)%nat /\
        Z.of_nat (List.length (bids b)) < 2 ^ 32 /\ Z.of_nat (List.length (asks b)) < 2 ^ 32 /\ Z.of_nat capn < 2 ^ 32 /\
        Z.of_nat (ev_id e) < 2 ^ 32 /\ Z.of_nat (ev_price e) < 2 ^ 32 /\ Z.of_nat (ev_qty e) < 2 ^ 32 /\
        (List.length (bids b) < List.length pad)%nat /\ (List.length (asks b) < List.length pad)%nat;
      ensures K T M := T = tr /\ (exists k', K = k' ++ k) /\
        exists SB' SA' pad' y0 y1 y2 y3,
          M =* wa bk [bids_p; nbp; asks_p; nap; out; tmp; res] * wa (Zmod.add bk (bits.of_Z 32 28)) [asks_p; nap; bids_p; nbp; out; tmp; res] * wa bids_p (flat_o ((rev (bids (rbook (step_cap capn b e))) ++ SB')%list)) * wa nbp [W (List.length (bids (rbook (step_cap capn b e))))] *
               wa asks_p (flat_o ((rev (asks (rbook (step_cap capn b e))) ++ SA')%list)) * wa nap [W (List.length (asks (rbook (step_cap capn b e))))] *
               wa out ((flat_t (rtrades (step_cap capn b e)) ++ flatw pad')%list) * wa tmp [y0; y1; y2; y3] *
               wa res [W (List.length (rtrades (step_cap capn b e))); W (rrested (step_cap capn b e)); W (rdropped (step_cap capn b e)); W (status_cap capn b e)] * R /\
          (List.length (rtrades (step_cap capn b e)) + List.length pad' = List.length pad)%nat /\
          (List.length (bids (rbook (step_cap capn b e))) + List.length SB' = capn)%nat /\ (List.length (asks (rbook (step_cap capn b e))) + List.length SA' = capn)%nat }.

  Lemma book_step_ok : program_logic_goal_for_function! book_step.
  Proof.
    repeat straightline.
    match goal with Hx : sep _ _ _ |- _ => rename Hx into Hm end.
    seprewrite_in wa7 Hm. seprewrite_in wa7 Hm.
    repeat straightline.
    destruct e as [[|] ie pe qe|[|] ie qe|ie]; cbn [ev_kind ev_buy ev_id ev_price ev_qty] in *.
    all: repeat match goal with
         | H : ?a = ?a -> _ |- _ => specialize (H eq_refl)
         | H : ?a <> ?b -> _ |- _ => specialize (H ltac:(discriminate))
         end.
    all: try subst side; try subst price; try subst qty.
    - (* limit achat *)
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
      2: { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end). vm_compute in Hv. congruence. }
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
      { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end). vm_compute in Hv2. congruence. }
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))))))).
        - coqutil.Map.SeparationLogic.seprewrite wa7. ecancel_assumption.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption. }
      intros (-> & -> & (kk & ->) & Hpost).
      unfold step_cap, status_cap. cbn [full event_qty]. rewrite Nat.leb_antisym.
      destruct (Nat.ltb (Datatypes.length (bids b)) capn) eqn:Hlb; cbn [negb]; cbn iota.
      2: { (* côté plein : par [limit_ok], seul le contenu de [res] peut différer (0, 0, quantité, statut 2).  L'énoncé de [book_step_ok] en
              retient moins : même carnet, aucun échange, mais valeurs quelconques dans [tmp], les places libres et la zone de sortie *)
        seprewrite_in wa7 Hpost.
        repeat straightline.
        split; [close_trace|].
        cbn [rbook rtrades rrested rdropped]. exists SB, SA, pad, x0, x1, x2, x3.
        split; [|split; [reflexivity|split; assumption]].
        change (flat_t []) with (@nil word). cbn [List.app].
        change (W (Datatypes.length (@nil trade))) with (bits.of_Z 32 0). change (W 0) with (bits.of_Z 32 0). change (W 2) with (bits.of_Z 32 2).
        coqutil.Map.SeparationLogic.seprewrite wa7. coqutil.Map.SeparationLogic.seprewrite wa7. ecancel_assumption. }
      rewrite step_limit_buy.
      destruct (limr true (bids b) (asks b) ie pe qe) as [[[[L' O'] ts] rest] drop] eqn:El.
      destruct Hpost as (SS' & OS' & pad' & y0 & y1 & y2 & y3 & Hm' & Hc1 & Hc2 & Hc3).
      seprewrite_in wa7 Hm'.
      repeat straightline.
      split; [close_trace|].
      cbn [rbook rtrades rrested rdropped bids asks].
      exists SS', OS', pad', y0, y1, y2, y3.
      change (W 0) with (bits.of_Z 32 0).
      split; [coqutil.Map.SeparationLogic.seprewrite wa7; coqutil.Map.SeparationLogic.seprewrite wa7; ecancel_assumption|split; [exact Hc2|cbn [bids asks]; split; lia]].
    - (* limit vente *)
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
      2: { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end). vm_compute in Hv. congruence. }
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
      2: { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end). vm_compute in Hv2. congruence. }
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))))))).
        - coqutil.Map.SeparationLogic.seprewrite wa7. ecancel_assumption.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption. }
      intros (-> & -> & (kk & ->) & Hpost).
      unfold step_cap, status_cap. cbn [full event_qty]. rewrite Nat.leb_antisym.
      destruct (Nat.ltb (Datatypes.length (asks b)) capn) eqn:Hlb; cbn [negb]; cbn iota.
      2: { (* côté plein : par [limit_ok], seul le contenu de [res] peut différer (0, 0, quantité, statut 2).  L'énoncé de [book_step_ok] en
              retient moins : même carnet, aucun échange, mais valeurs quelconques dans [tmp], les places libres et la zone de sortie *)
        seprewrite_in wa7 Hpost.
        repeat straightline.
        split; [close_trace|].
        cbn [rbook rtrades rrested rdropped]. exists SB, SA, pad, x0, x1, x2, x3.
        split; [|split; [reflexivity|split; assumption]].
        change (flat_t []) with (@nil word). cbn [List.app].
        change (W (Datatypes.length (@nil trade))) with (bits.of_Z 32 0). change (W 0) with (bits.of_Z 32 0). change (W 2) with (bits.of_Z 32 2).
        coqutil.Map.SeparationLogic.seprewrite wa7. coqutil.Map.SeparationLogic.seprewrite wa7. ecancel_assumption. }
      rewrite step_limit_sell.
      destruct (limr false (asks b) (bids b) ie pe qe) as [[[[L' O'] ts] rest] drop] eqn:El.
      destruct Hpost as (SS' & OS' & pad' & y0 & y1 & y2 & y3 & Hm' & Hc1 & Hc2 & Hc3).
      seprewrite_in wa7 Hm'.
      repeat straightline.
      split; [close_trace|].
      cbn [rbook rtrades rrested rdropped bids asks].
      exists OS', SS', pad', y0, y1, y2, y3.
      change (W 0) with (bits.of_Z 32 0).
      split; [coqutil.Map.SeparationLogic.seprewrite wa7; coqutil.Map.SeparationLogic.seprewrite wa7; ecancel_assumption|split; [exact Hc2|cbn [bids asks]; split; lia]].
    - (* marché achat *)
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
      { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end). vm_compute in Hv. congruence. }
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv1.
      2: { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv1) end). vm_compute in Hv1. congruence. }
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
      { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end). vm_compute in Hv2. congruence. }
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
        - ecancel_assumption.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption. }
      intros (-> & -> & (kk & ->) & OS' & pad' & y0 & y1 & y2 & y3 & Hm' & Hc2 & Hc3).
      repeat straightline.
      split; [close_trace|].
      unfold step_cap, status_cap. cbn [full]. cbn iota. rewrite step_market_buy.
      cbn [rbook rtrades rrested rdropped bids asks].
      exists SB, OS', pad', y0, y1, y2, y3.
      change (W 0) with (Zmod.of_Z (2 ^ 32) 0). split; [coqutil.Map.SeparationLogic.seprewrite wa7; coqutil.Map.SeparationLogic.seprewrite wa7; ecancel_assumption|split; [exact Hc2|cbn [bids asks]; split; lia]].
    - (* marché vente *)
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
      { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end). vm_compute in Hv. congruence. }
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv1.
      2: { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv1) end). vm_compute in Hv1. congruence. }
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv2.
      2: { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv2) end). vm_compute in Hv2. congruence. }
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
        - ecancel_assumption.
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption. }
      intros (-> & -> & (kk & ->) & OS' & pad' & y0 & y1 & y2 & y3 & Hm' & Hc2 & Hc3).
      repeat straightline.
      split; [close_trace|].
      unfold step_cap, status_cap. cbn [full]. cbn iota. rewrite step_market_sell.
      cbn [rbook rtrades rrested rdropped bids asks].
      exists OS', SA, pad', y0, y1, y2, y3.
      change (W 0) with (Zmod.of_Z (2 ^ 32) 0). split; [coqutil.Map.SeparationLogic.seprewrite wa7; coqutil.Map.SeparationLogic.seprewrite wa7; ecancel_assumption|split; [exact Hc2|cbn [bids asks]; split; lia]].
    - (* annulation *)
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv.
      { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv) end). vm_compute in Hv. congruence. }
      hnf. eexists. eexists. split; [repeat straightline|]. split; intros Hv1.
      { exfalso. repeat (match goal with y := _ |- _ => progress (unfold y in Hv1) end). vm_compute in Hv1. congruence. }
      repeat straightline.
      match goal with Hx : sep _ _ _ |- _ => seprewrite_in (wa4 tmp x0 x1 x2 x3) Hx end.
      straightline_call.
      { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
        - coqutil.Map.SeparationLogic.seprewrite wa2. ecancel_assumption.
        - reflexivity.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - assumption.
        - exact (inv_nb b ltac:(assumption)).
        - exact (inv_na b ltac:(assumption)). }
      intros (-> & -> & (kk & ->) & SS' & SA' & z0 & z1 & Hm' & Hc1 & Hc2).
      repeat straightline.
      split; [close_trace|].
      unfold step_cap, status_cap. cbn [full]. cbn iota. rewrite step_cancel. cbn [rbook rtrades rrested rdropped bids asks].
      eexists SS', SA', pad, z0, z1, x2, x3.
      split; [|split; [cbn; lia|split; cbn; lia]].
      seprewrite_in wa2 Hm'.
      change (flat_t []) with (@nil word). cbn [List.app].
      change (W 0) with (Zmod.of_Z (2 ^ 32) 0). change (W (Datatypes.length (@nil trade))) with (Zmod.of_Z (2 ^ 32) 0). cbn [rrested rdropped]. coqutil.Map.SeparationLogic.seprewrite (wa4 tmp z0 z1 x2 x3).
      coqutil.Map.SeparationLogic.seprewrite wa7. coqutil.Map.SeparationLogic.seprewrite wa7. ecancel_assumption.
  Qed.
End WithParameters.
