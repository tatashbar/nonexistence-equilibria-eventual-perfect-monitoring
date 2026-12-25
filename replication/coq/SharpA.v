(** SharpA.v -- the formulas for R and Q are derived from the payoff function, and the
    hypotheses of Core.v from the assumption that nobody gains more than eps. *)
Require Import Reals Lra Lia Arith.
Require Import Laws Fubini Core Payoff.
Open Scope R_scope.

Lemma sum_psum : forall f n, sum_f_R0 f n = psum f (S n).
Proof. intros f; induction n; [simpl; ring|]. rewrite tech5, IHn; cbn [psum]; ring. Qed.
Lemma psum_ext : forall f g n, (forall k, (k < n)%nat -> f k = g k) -> psum f n = psum g n.
Proof. intros f g n; induction n; intros E; cbn [psum]; auto. rewrite IHn, (E n) by (auto; lia); auto. Qed.
(** Stages in pairs: (1,2), (3,4), ... and 1, (2,3), (4,5), ... *)
Lemma psum_pairs : forall f k, psum f (2 * k) = psum (fun j => f (2 * j)%nat + f (2 * j + 1)%nat) k.
Proof.
  intros f; induction k; [reflexivity|]. replace (2 * S k)%nat with (S (S (2 * k))) by lia.
  cbn [psum]. rewrite IHk. replace (S (2 * k)) with (2 * k + 1)%nat by lia. ring.
Qed.
Lemma psum_odd : forall f k, psum f (2 * k + 1) = f O + psum (fun j => f (2 * j + 1)%nat + f (2 * j + 2)%nat) k.
Proof.
  intros f; induction k; [cbn; ring|]. replace (2 * S k + 1)%nat with (S (S (2 * k + 1))) by lia.
  cbn [psum]. rewrite IHk. replace (S (2 * k + 1)) with (2 * k + 2)%nat by lia. ring.
Qed.

(** ** Player 1 against a law y of player 2 *)
Section AGAINST2.
Variable y : dlaw.
(** The copies of s_k, k >= 1: stages 2k-1 and 2k. *)
Definition yy1 (k : nat) : R := match k with O => 0 | S j => y (Some (2 * j)%nat) end.
Definition yy2 (k : nat) : R := match k with O => 0 | S j => y (Some (2 * j + 1)%nat) end.
Definition Stail (k : nat) : R := 1 - y None - psum (fun n => y (Some n)) (2 * k).

Lemma Stail_step : forall k, Stail k = Stail (S k) + Core.y yy1 yy2 (S k).
Proof.
  intros; unfold Stail, Core.y. replace (2 * S k)%nat with (S (S (2 * k))) by lia. cbn [psum yy1 yy2].
  replace (S (2 * k)) with (2 * k + 1)%nat by lia. ring.
Qed.
Lemma Stail_0 : Stail 0 = 1 - y None.
Proof. unfold Stail; cbn; ring. Qed.
Lemma yy1_pos : forall k, 0 <= yy1 k.
Proof. intros [|k]; cbn [yy1]; [lra|apply mass_nonneg]. Qed.
Lemma yy2_pos : forall k, 0 <= yy2 k.
Proof. intros [|k]; cbn [yy2]; [lra|apply mass_nonneg]. Qed.
Lemma Stail_pos : forall k, 0 <= Stail k.
Proof.
  intros [|k]; [rewrite Stail_0|unfold Stail].
  - assert (Z := isum_nonneg _ _ (fun n => mass_nonneg y (Some n)) (mass_total y)); lra.
  - replace (2 * S k)%nat with (S (2 * k + 1)) by lia. rewrite <- sum_psum.
    assert (Z := isum_partial_le _ _ (2 * k + 1) (fun n => mass_nonneg y (Some n)) (mass_total y)). cbn beta in Z. lra.
Qed.
Lemma Stail_lim : forall z, 0 < z -> exists K, Stail K <= z.
Proof.
  intros z Hz; destruct (mass_total y z Hz) as [N HN]; exists (S N).
  specialize (HN (2 * N + 1)%nat ltac:(lia)). unfold R_dist in HN; apply Rabs_def2 in HN.
  unfold Stail. replace (2 * S N)%nat with (S (2 * N + 1)) by lia. rewrite <- sum_psum. lra.
Qed.

(** Formulas (R): the payoff of a date is 4 (1 - m2) + R(date). *)
Lemma pay_H : payT U1 (Some O) y = 4 * (1 - y None) + Rb yy1 yy2 Stail (y None) 0.
Proof.
  apply E_eq. cbn [Rb]. replace (4 * (1 - y None) + (4 * y None - 1)) with 3 by ring.
  apply isE_ext with (fun _ => 3); [intros [s|]; cbn [val U1]; tab|apply isE_const].
Qed.
Lemma pay_inf : payT U1 None y = 4 * (1 - y None) + Rinf (y None).
Proof.
  apply E_eq. unfold Rinf.
  assert (Z := isE_eventually _ (@Some nat) None y (U1 None) 4 0 ltac:(intros; cbn [val U1]; tab)).
  match type of Z with isE _ _ ?a => match goal with |- isE _ _ ?b => replace b with a; [exact Z|] end end.
  cbn [sum_f_R0]. replace (U1 None (Some 0%nat)) with 4 by (cbn [val U1]; tab).
  replace (U1 None None) with 1 by (cbn [val U1]; tab). ring.
Qed.
Lemma pay_b : forall k, payT U1 (Some (2 * k + 1)%nat) y = 4 * (1 - y None) + Rb yy1 yy2 Stail (y None) (S k).
Proof.
  intros k; apply E_eq. cbn [Rb]. set (t := (2 * k + 1)%nat).
  assert (Z := isE_eventually _ (@Some nat) None y (U1 (Some t)) (-1) t ltac:(unfold t; intros; cbn [val U1]; tab)).
  match type of Z with isE _ _ ?a => match goal with |- isE _ _ ?b => replace b with a; [exact Z|] end end.
  rewrite !sum_psum. unfold t. replace (S (2 * k + 1)) with (2 * S k)%nat by lia.
  unfold Stail. set (P := psum (fun n => y (Some n)) (2 * S k)).
  rewrite psum_pairs. cbn [psum].
  rewrite (psum_ext _ (fun j => 4 * (y (Some (2 * j)%nat) + y (Some (2 * j + 1)%nat))) k).
  2: { intros j Hj. replace (U1 (Some (2 * k + 1)%nat) (Some (2 * j)%nat)) with 4 by (cbn [val U1]; tab).
       replace (U1 (Some (2 * k + 1)%nat) (Some (2 * j + 1)%nat)) with 4 by (cbn [val U1]; tab). ring. }
  rewrite psum_scal, <- (psum_pairs (fun n => y (Some n))).
  assert (EP : P = psum (fun n => y (Some n)) (2 * k) + y (Some (2 * k)%nat) + y (Some (2 * k + 1)%nat)).
  { unfold P. rewrite !psum_pairs. cbn [psum]. ring. }
  replace (U1 (Some (2 * k + 1)%nat) (Some (2 * k)%nat)) with 10 by (cbn [val U1]; tab).
  replace (U1 (Some (2 * k + 1)%nat) (Some (2 * k + 1)%nat)) with 10 by (cbn [val U1]; tab).
  replace (U1 (Some (2 * k + 1)%nat) None) with (-1) by (cbn [val U1]; tab).
  unfold Core.y; cbn [yy1 yy2]. rewrite EP. ring.
Qed.
Lemma pay_c : forall k, payT U1 (Some (2 * k + 2)%nat) y = 4 * (1 - y None) + Rc yy1 yy2 Stail (S k).
Proof.
  intros k; apply E_eq. unfold Rc. set (t := (2 * k + 2)%nat).
  assert (Z := isE_eventually _ (@Some nat) None y (U1 (Some t)) 0 (t + 1) ltac:(unfold t; intros; cbn [val U1]; tab)).
  match type of Z with isE _ _ ?a => match goal with |- isE _ _ ?b => replace b with a; [exact Z|] end end.
  rewrite !sum_psum. unfold t. replace (S (2 * k + 2 + 1)) with (2 * S (S k))%nat by lia.
  unfold Stail. set (P := psum (fun n => y (Some n)) (2 * S (S k))).
  rewrite psum_pairs. cbn [psum]. change (psum _ k + _) with
    (psum (fun j => y (Some (2 * j)%nat) * U1 (Some (2 * k + 2)%nat) (Some (2 * j)%nat) +
          y (Some (2 * j + 1)%nat) * U1 (Some (2 * k + 2)%nat) (Some (2 * j + 1)%nat)) (S k)).
  rewrite (psum_ext _ (fun j => 4 * (y (Some (2 * j)%nat) + y (Some (2 * j + 1)%nat))) (S k)).
  2: { intros j Hj. replace (U1 (Some (2 * k + 2)%nat) (Some (2 * j)%nat)) with 4 by (cbn [val U1]; tab).
       replace (U1 (Some (2 * k + 2)%nat) (Some (2 * j + 1)%nat)) with 4 by (cbn [val U1]; tab). ring. }
  rewrite psum_scal, <- (psum_pairs (fun n => y (Some n))).
  assert (EP : P = psum (fun n => y (Some n)) (2 * S k) + y (Some (2 * S k)%nat) + y (Some (2 * S k + 1)%nat)).
  { unfold P. rewrite !(psum_pairs _ (S (S k))), (psum_pairs _ (S k)). cbn [psum]. ring. }
  replace (U1 (Some (2 * k + 2)%nat) (Some (2 * S k)%nat)) with 8 by (cbn [val U1]; tab).
  replace (U1 (Some (2 * k + 2)%nat) (Some (2 * S k + 1)%nat)) with 8 by (cbn [val U1]; tab).
  replace (U1 (Some (2 * k + 2)%nat) None) with 0 by (cbn [val U1]; tab).
  unfold Core.y; cbn [yy1 yy2]. fold P. rewrite EP. ring.
Qed.
End AGAINST2.

(** ** Player 2 against a law x of player 1 *)
(** Values at H, b_1, b_2, ... (stages 1,2,4,6,...) and at c_1, c_2, ... (stages 3,5,...). *)
Definition shb (f : nat -> R) (k : nat) : R := match k with O => f O | S j => f (2 * j + 1)%nat end.
Definition shc (f : nat -> R) (k : nat) : R := match k with O => 0 | S j => f (2 * j + 2)%nat end.
Lemma psum_shift : forall f k, psum (fun i => shb f i + shc f (S i)) k + shb f k = psum f (2 * k + 1).
Proof.
  intros f k; rewrite psum_odd; induction k; cbn [psum shb shc] in *; [ring|]. lra.
Qed.

Section AGAINST1.
Variable x : dlaw.
Definition bb := shb (fun n => x (Some n)).
Definition cc := shc (fun n => x (Some n)).
Definition Ttail (k : nat) : R := 1 - x None - psum (fun i => bb i + cc (S i)) k.

Lemma Ttail_step : forall k, Ttail k = Ttail (S k) + bb k + cc (S k).
Proof. intros; unfold Ttail; cbn [psum]; ring. Qed.
Lemma Ttail_0 : Ttail 0 = 1 - x None.
Proof. unfold Ttail; cbn [psum]; ring. Qed.
Lemma bb_pos : forall k, 0 <= bb k.
Proof. intros [|k]; apply mass_nonneg. Qed.
Lemma cc_pos : forall k, 0 <= cc k.
Proof. intros [|k]; cbn; [lra|apply mass_nonneg]. Qed.
Lemma Ttail_sum : forall k, Ttail k = 1 - x None - psum (fun n => x (Some n)) (2 * k + 1) + bb k.
Proof. intros k; unfold Ttail; rewrite <- psum_shift; unfold bb, cc; ring. Qed.
Lemma Ttail_pos : forall k, 0 <= Ttail k.
Proof.
  intros k; rewrite Ttail_sum, Nat.add_1_r, <- sum_psum.
  assert (Z := isum_partial_le _ _ (2 * k) (fun n => mass_nonneg x (Some n)) (mass_total x)). cbn beta in Z.
  assert (B := bb_pos k). lra.
Qed.
Lemma Ttail_lim : forall z, 0 < z -> exists K, Ttail K <= z.
Proof.
  intros z Hz; destruct (mass_total x z Hz) as [N HN]; exists (S N).
  specialize (HN (2 * N)%nat ltac:(lia)). unfold R_dist in HN; apply Rabs_def2 in HN.
  rewrite sum_psum in HN. replace (S (2 * N)) with (2 * N + 1)%nat in HN by lia.
  assert (A := Ttail_sum N). assert (B := Ttail_step N). assert (C := cc_pos (S N)). lra.
Qed.

(** Formulas (Q): the payoff of a date is (1 - m1) + Q(date). *)
Lemma pay_inf2 : payD U2 x None = (1 - x None) + Qinf (x None).
Proof.
  apply E_eq. unfold Qinf. replace (1 - x None + x None) with 1 by ring.
  apply isE_ext with (fun _ => 1); [intros [t|]; cbn [val U2]; tab|apply isE_const].
Qed.
(** Common part of the two copies of s_{j+1}: stages 2j+1 (i = 0) and 2j+2 (i = 1). *)
Lemma pay_copy : forall j s, (2 * j <= s <= 2 * j + 1)%nat ->
  payD U2 x (Some s) = (1 - x None) - Ttail (S j) - cc (S j)
     + bb j * (U2 (match j with O => Some O | S i => Some (2 * i + 1)%nat end) (Some s) - 1)
     + cc (S j) * U2 (Some (2 * j + 2)%nat) (Some s).
Proof.
  intros j s Hs; apply E_eq.
  assert (Z := isE_eventually _ (@Some nat) None x (fun t => U2 t (Some s)) 0 (2 * S j)
     ltac:(intros; cbn [val U2]; tab)). cbn beta in Z.
  match type of Z with isE _ _ ?a => match goal with |- isE _ _ ?b => replace b with a; [exact Z|] end end.
  rewrite !sum_psum. replace (S (2 * S j)) with (2 * S j + 1)%nat by lia.
  replace (U2 None (Some s)) with 0 by (cbn [val U2]; tab).
  set (P := psum (fun n => x (Some n)) (2 * S j + 1)).
  set (F := fun n => x (Some n) * U2 (Some n) (Some s)).
  rewrite <- psum_shift. cbn [psum]. 
  rewrite (psum_ext _ (fun i => bb i + cc (S i)) j).
  2: { intros [|i] Hi; unfold bb, cc; cbn [shb shc]; unfold F.
       - replace (U2 (Some 0%nat) (Some s)) with 1 by (cbn [val U2]; tab).
         replace (U2 (Some (2 * 0 + 2)%nat) (Some s)) with 1 by (cbn [val U2]; tab). ring.
       - replace (U2 (Some (2 * i + 1)%nat) (Some s)) with 1 by (cbn [val U2]; tab).
         replace (U2 (Some (2 * S i + 2)%nat) (Some s)) with 1 by (cbn [val U2]; tab). ring. }
  assert (E1 : shb F (S j) = 0).
  { cbn [shb]; unfold F. replace (U2 (Some (2 * j + 1)%nat) (Some s)) with 0 by (cbn [val U2]; tab). ring. }
  assert (E2 : shb F j = bb j * U2 (match j with O => Some O | S i => Some (2 * i + 1)%nat end) (Some s)).
  { unfold bb, F; destruct j; reflexivity. }
  assert (E3 : shc F (S j) = cc (S j) * U2 (Some (2 * j + 2)%nat) (Some s)) by reflexivity.
  rewrite E1, E2, E3. unfold Ttail; cbn [psum]. ring.
Qed.
Lemma pay_s1 : forall j, payD U2 x (Some (2 * j)%nat) = (1 - x None) + Q1 bb cc Ttail (S j).
Proof.
  intros j; rewrite (pay_copy j) by lia. cbn [Q1].
  replace (U2 (Some (2 * j + 2)%nat) (Some (2 * j)%nat)) with 0 by (cbn [val U2]; tab).
  replace (U2 _ _) with 4; [ring|]. destruct j; cbn [val U2]; tab.
Qed.
Lemma pay_s2 : forall j, payD U2 x (Some (2 * j + 1)%nat) = (1 - x None) + Q2 cc Ttail (S j).
Proof.
  intros j; rewrite (pay_copy j) by lia. unfold Q2.
  replace (U2 (Some (2 * j + 2)%nat) (Some (2 * j + 1)%nat)) with 4 by (cbn [val U2]; tab).
  replace (U2 _ _) with 1; [ring|]. destruct j; cbn [val U2]; tab.
Qed.
End AGAINST1.

(** ** The average regret *)
Lemma loss_partial : forall D (e : nat -> D) inf (x : law D e inf) (F : D -> R) v, (forall d, 0 <= F d) -> isE x F v ->
  forall n, x inf * F inf + psum (fun k => x (e k) * F (e k)) (S n) <= v.
Proof.
  intros D e inf x F v HF Hv n; rewrite <- sum_psum.
  assert (Z := isum_partial_le _ _ n (fun k => Rmult_le_pos _ _ (mass_nonneg x (e k)) (HF (e k))) Hv).
  simpl in Z; lra.
Qed.
Lemma isE_loss : forall D (e : nat -> D) inf (x : law D e inf) g v z, isE x g v ->
  isE x (fun t => v + z - g t) z.
Proof.
  intros D e inf x g v z Hv.
  assert (K := isE_plus _ _ _ _ _ _ _ _ (isE_const _ _ _ x (v + z)) (isE_scal _ _ _ _ _ _ (-1) Hv)).
  replace (v + z + -1 * v) with z in K by ring.
  eapply isE_ext; [|exact K]; intros; simpl; ring.
Qed.

Theorem no_equilibrium_raw : forall x y : dlaw,
  ~ (no_pure_gain1 U1 (11 / 10000) x y /\ no_pure_gain2 U2 (4 / 10000) x y).
Proof.
  intros x y [E1 E2]. unfold no_pure_gain1, no_pure_gain2 in *.
  change (11 / 10000) with e1 in E1. change (4 / 10000) with e2 in E2.
  set (m1 := x None). set (m2 := y None).
  pose (V := pay U1 x y + e1 - 4 * (1 - m2)).
  pose (V' := pay U2 x y + e2 - (1 - m1)).
  (* the regrets *)
  pose (F1 := fun t => pay U1 x y + e1 - payT U1 t y).
  pose (F2 := fun d => pay U2 x y + e2 - payD U2 x d).
  assert (P1' : forall t, 0 <= F1 t) by (intros t; unfold F1; specialize (E1 t); lra).
  assert (P2' : forall d, 0 <= F2 d) by (intros d; unfold F2; specialize (E2 d); lra).
  assert (P1 := loss_partial _ _ _ _ F1 _ P1' (isE_loss _ _ _ _ _ _ _ (E_spec _ _ _ x _ _))).
  assert (P2 := loss_partial _ _ _ _ F2 _ P2' (isE_loss _ _ _ _ _ _ _ (pay_swap U2 x y))).
  assert (R1H : F1 (Some O) = V - Rb (yy1 y) (yy2 y) (Stail y) m2 0)
    by (unfold F1; rewrite pay_H; unfold V, m2; ring).
  assert (R1b : forall k, F1 (Some (2 * k + 1)%nat) = V - Rb (yy1 y) (yy2 y) (Stail y) m2 (S k))
    by (intros; unfold F1; rewrite pay_b; unfold V, m2; ring).
  assert (R1c : forall k, F1 (Some (2 * k + 2)%nat) = V - Rc (yy1 y) (yy2 y) (Stail y) (S k))
    by (intros; unfold F1; rewrite pay_c; unfold V, m2; ring).
  assert (R1i : F1 None = V - Rinf m2) by (unfold F1; rewrite pay_inf; unfold V, m2; ring).
  assert (R21 : forall j, F2 (Some (2 * j)%nat) = V' - Q1 (bb x) (cc x) (Ttail x) (S j))
    by (intros; unfold F2; rewrite pay_s1; unfold V', m1; ring).
  assert (R22 : forall j, F2 (Some (2 * j + 1)%nat) = V' - Q2 (cc x) (Ttail x) (S j))
    by (intros; unfold F2; rewrite pay_s2; unfold V', m1; ring).
  assert (R2i : F2 None = V' - Qinf m1) by (unfold F2; rewrite pay_inf2; unfold V', m1; ring).
  assert (Vb : forall k, Rb (yy1 y) (yy2 y) (Stail y) m2 k <= V).
  { intros [|k]; [specialize (P1' (Some O))|specialize (P1' (Some (2 * k + 1)%nat)); specialize (R1b k)]; lra. }
  assert (Vc : forall k, (1 <= k)%nat -> Rc (yy1 y) (yy2 y) (Stail y) k <= V).
  { intros [|k] Hk; [lia|]. specialize (P1' (Some (2 * k + 2)%nat)); specialize (R1c k); lra. }
  assert (Vi : Rinf m2 <= V) by (specialize (P1' None); lra).
  assert (Vs1 : forall k, (1 <= k)%nat -> Q1 (bb x) (cc x) (Ttail x) k <= V').
  { intros [|k] Hk; [lia|]. specialize (P2' (Some (2 * k)%nat)); specialize (R21 k); lra. }
  assert (Vs2 : forall k, (1 <= k)%nat -> Q2 (cc x) (Ttail x) k <= V').
  { intros [|k] Hk; [lia|]. specialize (P2' (Some (2 * k + 1)%nat)); specialize (R22 k); lra. }
  assert (Vi' : Qinf m1 <= V') by (specialize (P2' None); lra).
  refine (core (bb x) (cc x) (yy1 y) (yy2 y) (Stail y) (Ttail x) m1 m2 V V'
    (bb_pos x) (cc_pos x) (yy1_pos y) (yy2_pos y) (mass_nonneg x None) (mass_nonneg y None) (Stail_pos y) (Ttail_pos x)
    (Stail_step y) (Ttail_step x) (Stail_0 y) (Ttail_0 x) (Stail_lim y) (Ttail_lim x) Vb Vc Vi Vs1 Vs2 Vi' _ _).
  - intros K. specialize (P1 (2 * K)%nat). rewrite R1i in P1.
    replace (S (2 * K)) with (2 * K + 1)%nat in P1 by lia.
    set (F := fun n => x (Some n) * F1 (Some n)) in P1. rewrite <- psum_shift in P1.
    assert (Hs : 0 <= shb F K) by (destruct K; cbn [shb]; unfold F; apply Rmult_le_pos; auto; apply mass_nonneg).
    rewrite (psum_ext _ (fun i => shb F i + shc F (S i)) K); [unfold m1; lra|].
    intros [|k] _; unfold bb, cc; cbn [shb shc]; unfold F; rewrite ?R1H, ?R1b, ?R1c; ring.
  - intros K.
    assert (P2K : m2 * F2 None + psum (fun k => y (Some k) * F2 (Some k)) (2 * K) <= e2).
    { destruct K as [|K].
      - specialize (P2 O). cbn [psum Nat.mul Nat.add] in P2 |- *. unfold m2.
        assert (0 <= y (Some O) * F2 (Some O)) by (apply Rmult_le_pos; auto; apply mass_nonneg). lra.
      - replace (2 * S K)%nat with (S (2 * K + 1)) by lia. apply P2. }
    rewrite R2i, psum_pairs in P2K.
    rewrite (psum_ext _ (fun j => y (Some (2 * j)%nat) * F2 (Some (2 * j)%nat) +
        y (Some (2 * j + 1)%nat) * F2 (Some (2 * j + 1)%nat)) K); [exact P2K|].
    intros k _; cbn [yy1 yy2]; rewrite R21, R22; ring.
Qed.
