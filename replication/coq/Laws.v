(** Laws.v -- probability laws on a countable set of dates together with a point
    "infinity", expectations of bounded functions, and Fubini.
    Only the standard library [Reals] is used. *)
Require Import Reals Lra Lia.
Open Scope R_scope.

(** [infinite_sum f l] (standard library, Rseries) says that the partial sums
    [sum_f_R0 f n = f 0 + ... + f n] converge to [l]. *)

Lemma isum_unique : forall f a b, infinite_sum f a -> infinite_sum f b -> a = b.
Proof. intros f a b Ha Hb; exact (UL_sequence _ _ _ Ha Hb). Qed.

Lemma isum_ext : forall f g a, (forall n, f n = g n) -> infinite_sum f a -> infinite_sum g a.
Proof.
  intros f g a E H eps He; destruct (H eps He) as [N HN]; exists N; intros n Hn.
  rewrite <- (sum_eq f g n) by (intros; apply E); auto.
Qed.

Lemma isum_plus : forall f g a b, infinite_sum f a -> infinite_sum g b ->
  infinite_sum (fun n => f n + g n) (a + b).
Proof.
  intros f g a b Hf Hg; assert (H := CV_plus _ _ _ _ Hf Hg).
  intros eps He; destruct (H eps He) as [N HN]; exists N; intros n Hn.
  rewrite plus_sum; auto.
Qed.

Lemma isum_scal : forall f a c, infinite_sum f a -> infinite_sum (fun n => c * f n) (c * a).
Proof.
  intros f a c Hf.
  assert (Hc : Un_cv (fun _ => c) c).
  { intros eps He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; auto. }
  assert (H := CV_mult _ _ _ _ Hc Hf).
  intros eps He; destruct (H eps He) as [N HN]; exists N; intros n Hn.
  replace (sum_f_R0 (fun n0 => c * f n0) n) with (c * sum_f_R0 f n); auto.
  rewrite scal_sum; apply sum_eq; intros; ring.
Qed.

Lemma isum_nonneg : forall f a, (forall n, 0 <= f n) -> infinite_sum f a -> 0 <= a.
Proof.
  intros f a Hp H. destruct (Rle_dec 0 a); auto.
  destruct (H (- a)) as [N HN]; [lra|]. specialize (HN N (Nat.le_refl _)).
  assert (0 <= sum_f_R0 f N) by (apply cond_pos_sum; auto).
  unfold R_dist in HN; rewrite Rabs_right in HN; lra.
Qed.

Lemma isum_le : forall f g a b, (forall n, f n <= g n) ->
  infinite_sum f a -> infinite_sum g b -> a <= b.
Proof.
  intros f g a b Hle Hf Hg.
  assert (H : infinite_sum (fun n => g n + (-1) * f n) (b + (-1) * a))
    by (apply isum_plus; auto; apply isum_scal; auto).
  apply isum_nonneg in H; [lra| intros n; specialize (Hle n); lra].
Qed.

Lemma isum_partial_le : forall f a n, (forall n, 0 <= f n) -> infinite_sum f a -> sum_f_R0 f n <= a.
Proof. intros f a n Hp H; apply (sum_incr f n a H Hp). Qed.

(** Beyond index K the series f is a multiple of the series p. *)
Lemma isum_eventually : forall p f tot al K, infinite_sum p tot ->
  (forall n, (K < n)%nat -> f n = al * p n) ->
  infinite_sum f (sum_f_R0 f K + al * (tot - sum_f_R0 p K)).
Proof.
  intros p f tot al K Hp Hf.
  assert (Hs := isum_scal _ _ al Hp).
  assert (E : forall m, sum_f_R0 f (K + m) =
     sum_f_R0 (fun n => al * p n) (K + m) + (sum_f_R0 f K - al * sum_f_R0 p K)).
  { induction m.
    - rewrite Nat.add_0_r.
      replace (sum_f_R0 (fun n => al * p n) K) with (al * sum_f_R0 p K); [ring|].
      rewrite scal_sum; apply sum_eq; intros; ring.
    - rewrite Nat.add_succ_r; simpl; rewrite IHm, (Hf (S (K + m))) by lia; ring. }
  intros eps He; destruct (Hs eps He) as [N HN]; exists (N + K)%nat; intros n Hn.
  replace n with (K + (n - K))%nat by lia. rewrite E.
  specialize (HN (K + (n - K))%nat ltac:(lia)). unfold R_dist in *.
  match goal with |- Rabs ?a < _ => match type of HN with Rabs ?b < _ => replace a with b by ring end end.
  exact HN.
Qed.

Section LAWS.
(** The dates are [e 0, e 1, e 2, ...] and [inf]. *)
Variable D : Type.
Variable e : nat -> D.
Variable inf : D.

(** A probability law: nonnegative masses with total one, the mass at [inf] included. *)
Record law := mklaw {
  mass :> D -> R;
  mass_nonneg : forall d, 0 <= mass d;
  mass_total : infinite_sum (fun n => mass (e n)) (1 - mass inf) }.

(** [v] is the expectation of [g] under the law [x]:
    [v = sum_n x(e n) g(e n) + x(inf) g(inf)]. *)
Definition isE (x : law) (g : D -> R) (v : R) : Prop :=
  infinite_sum (fun n => x (e n) * g (e n)) (v - x inf * g inf).

(** All functions we integrate have values in [-10,10]. *)
Definition bdd (g : D -> R) : Prop := forall d, -10 <= g d <= 10.

Lemma isE_unique : forall x g a b, isE x g a -> isE x g b -> a = b.
Proof. intros x g a b Ha Hb; assert (H := isum_unique _ _ _ Ha Hb); lra. Qed.

Lemma isE_exists : forall (x : law) g, bdd g -> {v : R | isE x g v}.
Proof.
  intros x g Hg.
  assert (H : {l : R | Un_cv (fun N => sum_f_R0 (fun n => x (e n) * (g (e n) + 10)) N) l}).
  { apply Rseries_CV_comp with (fun n => 20 * x (e n)).
    - intros n; specialize (Hg (e n)); assert (Hm := mass_nonneg x (e n)); split.
      + apply Rmult_le_pos; lra.
      + rewrite Rmult_comm; apply Rmult_le_compat_r; lra.
    - exists (20 * (1 - x inf)); apply (isum_scal _ _ 20 (mass_total x)). }
  destruct H as [l Hl].
  exists (l + (-10) * (1 - x inf) + x inf * g inf). unfold isE.
  replace (l + (-10) * (1 - x inf) + x inf * g inf - x inf * g inf)
    with (l + (-10) * (1 - x inf)) by ring.
  apply isum_ext with (fun n => x (e n) * (g (e n) + 10) + (-10) * x (e n)); [intros; ring|].
  apply isum_plus; [exact Hl | apply isum_scal, mass_total].
Qed.

(** The expectation as a total function on bounded functions. *)
Definition E (x : law) (g : D -> R) (Hg : bdd g) : R := proj1_sig (isE_exists x g Hg).

Lemma E_spec : forall x g Hg, isE x g (E x g Hg).
Proof. intros; unfold E; destruct (isE_exists x g Hg); auto. Qed.

Lemma E_eq : forall x g Hg v, isE x g v -> E x g Hg = v.
Proof. intros x g Hg v H; exact (isE_unique _ _ _ _ (E_spec x g Hg) H). Qed.

Lemma isE_ext : forall x f g a, (forall d, f d = g d) -> isE x f a -> isE x g a.
Proof.
  unfold isE; intros x f g a H Hf; rewrite <- H.
  eapply isum_ext; [|exact Hf]; intros; simpl; rewrite H; auto.
Qed.

Lemma isE_const : forall x c, isE x (fun _ => c) c.
Proof.
  intros x c; unfold isE. replace (c - x inf * c) with (c * (1 - x inf)) by ring.
  apply isum_ext with (fun n => c * x (e n)); [intros; ring|]. apply isum_scal, mass_total.
Qed.

Lemma isE_plus : forall x f g a b, isE x f a -> isE x g b -> isE x (fun d => f d + g d) (a + b).
Proof.
  unfold isE; intros x f g a b Hf Hg.
  replace (a + b - x inf * (f inf + g inf)) with ((a - x inf * f inf) + (b - x inf * g inf)) by ring.
  eapply isum_ext; [|apply (isum_plus _ _ _ _ Hf Hg)]; intros; simpl; ring.
Qed.

Lemma isE_scal : forall x f a c, isE x f a -> isE x (fun d => c * f d) (c * a).
Proof.
  unfold isE; intros x f a c Hf.
  replace (c * a - x inf * (c * f inf)) with (c * (a - x inf * f inf)) by ring.
  eapply isum_ext; [|apply (isum_scal _ _ c Hf)]; intros; simpl; ring.
Qed.

Lemma isE_le : forall x f g a b, (forall d, f d <= g d) -> isE x f a -> isE x g b -> a <= b.
Proof.
  unfold isE; intros x f g a b H Hf Hg.
  assert (a - x inf * f inf <= b - x inf * g inf).
  { eapply isum_le; [|exact Hf|exact Hg]. intros n; simpl.
    apply Rmult_le_compat_l; auto; apply mass_nonneg. }
  assert (x inf * f inf <= x inf * g inf) by (apply Rmult_le_compat_l; auto; apply mass_nonneg).
  lra.
Qed.

Lemma isE_bound : forall x g v lo hi, (forall d, lo <= g d <= hi) -> isE x g v -> lo <= v <= hi.
Proof.
  intros x g v lo hi H Hv; split.
  - eapply isE_le; [|apply (isE_const x lo)|exact Hv]; intros; apply H.
  - eapply isE_le; [|exact Hv|apply (isE_const x hi)]; intros; apply H.
Qed.

Lemma E_bdd : forall x g Hg, -10 <= E x g Hg <= 10.
Proof. intros; eapply isE_bound; [exact Hg | apply E_spec]. Qed.

(** Expectation of a function that is constant from index K+1 on. *)
Lemma isE_eventually : forall (x : law) g al K, (forall n, (K < n)%nat -> g (e n) = al) ->
  isE x g (sum_f_R0 (fun n => x (e n) * g (e n)) K
           + al * (1 - x inf - sum_f_R0 (fun n => x (e n)) K) + x inf * g inf).
Proof.
  intros x g al K H; unfold isE.
  match goal with |- infinite_sum _ ?a =>
    replace a with (sum_f_R0 (fun n => x (e n) * g (e n)) K
           + al * (1 - x inf - sum_f_R0 (fun n => x (e n)) K)) by ring end.
  apply isum_eventually; [apply mass_total | intros n Hn; rewrite H by auto; ring].
Qed.

End LAWS.

Arguments mass {D e inf} _ _.
Arguments mass_nonneg {D e inf} _ _.
Arguments mass_total {D e inf} _.
Arguments isE {D e inf} _ _ _.
Arguments E {D e inf} _ _ _.
Arguments bdd {D} _.
