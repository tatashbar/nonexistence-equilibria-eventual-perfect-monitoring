(** Fubini.v -- the two iterated expectations of a bounded function under a
    product of two laws agree. *)
Require Import Reals Lra Lia.
Require Import Laws.
Open Scope R_scope.

Lemma truncation : forall (D : Type) (e : nat -> D) inf (y : law D e inf) g v N, bdd g -> isE y g v ->
  - (10 * (1 - y inf - sum_f_R0 (fun n => y (e n)) N))
  <= v - (sum_f_R0 (fun n => y (e n) * g (e n)) N + y inf * g inf)
  <= 10 * (1 - y inf - sum_f_R0 (fun n => y (e n)) N).
Proof.
  intros D e inf y g v N Hb Hv.
  assert (K : forall al, infinite_sum (fun n => if (n <=? N)%nat then y (e n) * g (e n) else al * y (e n))
     (sum_f_R0 (fun n => y (e n) * g (e n)) N + al * (1 - y inf - sum_f_R0 (fun n => y (e n)) N))).
  { intros al.
    rewrite (sum_eq (fun n => y (e n) * g (e n))
               (fun n => if (n <=? N)%nat then y (e n) * g (e n) else al * y (e n)) N).
    - apply isum_eventually; [apply mass_total|].
      intros n Hn. destruct (Nat.leb_spec n N); [lia|auto].
    - intros n Hn. destruct (Nat.leb_spec n N); [auto|lia]. }
  unfold isE in Hv.
  assert (H1 : v - y inf * g inf <= sum_f_R0 (fun n => y (e n) * g (e n)) N
             + 10 * (1 - y inf - sum_f_R0 (fun n => y (e n)) N)).
  { eapply isum_le; [|exact Hv|apply K]. intros n; simpl.
    destruct (n <=? N)%nat; [lra|]. rewrite Rmult_comm.
    apply Rmult_le_compat_r; [apply mass_nonneg | apply Hb]. }
  assert (H2 : sum_f_R0 (fun n => y (e n) * g (e n)) N
             + (-10) * (1 - y inf - sum_f_R0 (fun n => y (e n)) N) <= v - y inf * g inf).
  { eapply isum_le; [|apply K|exact Hv]. intros n; simpl.
    destruct (n <=? N)%nat; [lra|]. rewrite (Rmult_comm (y (e n))).
    apply Rmult_le_compat_r; [apply mass_nonneg | apply Hb]. }
  lra.
Qed.

Section FUBINI.
Variables (D1 D2 : Type) (e1 : nat -> D1) (e2 : nat -> D2) (inf1 : D1) (inf2 : D2).
Variables (x : law D1 e1 inf1) (y : law D2 e2 inf2).
Variable u : D1 -> D2 -> R.
Hypothesis Hu : forall t s, -10 <= u t s <= 10.

Lemma isE_finite_sum : forall (B : D2 -> R), (forall s, isE x (fun t => u t s) (B s)) -> forall N,
  isE x (fun t => sum_f_R0 (fun n => y (e2 n) * u t (e2 n)) N)
        (sum_f_R0 (fun n => y (e2 n) * B (e2 n)) N).
Proof.
  intros B HB; induction N; simpl.
  - apply isE_scal, HB.
  - apply isE_plus; [exact IHN | apply isE_scal, HB].
Qed.

Theorem fubini : forall (A : D1 -> R) (B : D2 -> R) a b,
  (forall t, isE y (u t) (A t)) -> (forall s, isE x (fun t => u t s) (B s)) ->
  isE x A a -> isE y B b -> a = b.
Proof.
  intros A B a b HA HB Ha Hb.
  assert (Bb : bdd B) by (intros s; eapply isE_bound; [|apply HB]; intros; simpl; apply Hu).
  assert (K : forall N, - (20 * (1 - y inf2 - sum_f_R0 (fun n => y (e2 n)) N)) <= a - b
                        <= 20 * (1 - y inf2 - sum_f_R0 (fun n => y (e2 n)) N)).
  { intros N. set (t0 := 1 - y inf2 - sum_f_R0 (fun n => y (e2 n)) N).
    assert (H1 := truncation _ _ _ y B b N Bb Hb). fold t0 in H1.
    set (w := sum_f_R0 (fun n => y (e2 n) * B (e2 n)) N + y inf2 * B inf2) in *.
    assert (Hw : isE x (fun t => sum_f_R0 (fun n => y (e2 n) * u t (e2 n)) N + y inf2 * u t inf2) w)
      by (apply isE_plus; [apply isE_finite_sum, HB | apply isE_scal, HB]).
    assert (HT : forall t, - (10 * t0) <= A t - (sum_f_R0 (fun n => y (e2 n) * u t (e2 n)) N + y inf2 * u t inf2) <= 10 * t0)
      by (intros t; apply truncation; [exact (Hu t) | apply HA]).
    assert (U : a <= w + 10 * t0).
    { eapply isE_le; [|exact Ha|apply isE_plus; [exact Hw|apply (isE_const _ _ _ x (10 * t0))]].
      intros t; simpl; specialize (HT t); lra. }
    assert (L : w + - (10 * t0) <= a).
    { eapply isE_le; [|apply isE_plus; [exact Hw|apply (isE_const _ _ _ x (- (10 * t0)))]|exact Ha].
      intros t; simpl; specialize (HT t); lra. }
    lra. }
  assert (T : forall eps, 0 < eps -> exists N, 1 - y inf2 - sum_f_R0 (fun n => y (e2 n)) N < eps).
  { intros eps He; destruct (mass_total y eps He) as [N HN]; exists N.
    specialize (HN N (Nat.le_refl _)). unfold R_dist in HN. apply Rabs_def2 in HN; lra. }
  destruct (Rtotal_order a b) as [H|[H|H]]; auto; exfalso.
  - destruct (T ((b - a) / 20)) as [N HN]; [lra|]. specialize (K N); lra.
  - destruct (T ((a - b) / 20)) as [N HN]; [lra|]. specialize (K N); lra.
Qed.
End FUBINI.
