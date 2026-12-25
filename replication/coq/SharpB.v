(** SharpB.v -- the game with delay at least two has no 10^-4-equilibrium in
    behaviour strategies. *)
Require Import Reals Lra Lia List.
Require Import Laws Fubini Core Payoff SharpA Game.
Import ListNotations.
Open Scope R_scope.

(** ** One player alone *)
Section ONE.
Variable p : list bool -> R.
Hypothesis p01 : forall h, 0 <= p h <= 1.

Fixpoint E1 (f : list bool -> R) (m : nat) (h : list bool) : R :=
  match m with
  | O => f h
  | S m' => p h * E1 f m' (true :: h) + (1 - p h) * E1 f m' (false :: h)
  end.

Lemma E1_ext : forall f g, (forall h, f h = g h) -> forall m h, E1 f m h = E1 g m h.
Proof. intros f g E; induction m; intros h; cbn [E1]; auto. rewrite !IHm; auto. Qed.
Lemma E1_lin : forall f g a b, forall m h, E1 (fun h => a * f h + b * g h) m h = a * E1 f m h + b * E1 g m h.
Proof. intros f g a b; induction m; intros h; cbn [E1]; auto. rewrite !IHm; ring. Qed.

(** The law of the first 1. *)
Definition hz (n : nat) : R := p (repeat false n).
Fixpoint surv (n : nat) : R := match n with O => 1 | S k => surv k * (1 - hz k) end.
Definition mu (n : nat) : R := surv n * hz n.

Lemma surv_pos : forall n, 0 <= surv n.
Proof. induction n; cbn [surv]; [lra|]. apply Rmult_le_pos; auto. specialize (p01 (repeat false n)); unfold hz; lra. Qed.
Lemma mu_pos : forall n, 0 <= mu n.
Proof. intros n; apply Rmult_le_pos; [apply surv_pos|apply p01]. Qed.
Lemma surv_mu : forall n, psum mu n = 1 - surv n.
Proof. induction n; cbn [psum surv]; [ring|]. rewrite IHn; unfold mu; ring. Qed.
Lemma surv_lim : {l | Un_cv surv l}.
Proof.
  apply decreasing_cv.
  - intros n; cbn [surv]. assert (M := mu_pos n). unfold mu in M. lra.
  - exists 0. intros z [n Hz]. unfold opp_seq in Hz. assert (P := surv_pos n). lra.
Qed.

Lemma E1_stopped : forall g m h i, first h = Some i -> E1 (fun h => g (first h)) m h = g (Some i).
Proof.
  intros g; induction m; intros h i E; cbn [E1]; [rewrite E; auto|].
  rewrite !(IHm _ i) by (apply first_tl; auto). ring.
Qed.
Lemma first_zeros : forall n, first (repeat false n) = None.
Proof. induction n; cbn [repeat first]; auto. rewrite IHn; auto. Qed.
Lemma E1_from : forall g m n, surv n * E1 (fun h => g (first h)) m (repeat false n)
  = psum (fun k => mu k * g (Some k)) (n + m) - psum (fun k => mu k * g (Some k)) n + surv (n + m) * g None.
Proof.
  intros g; induction m; intros n; cbn [E1].
  - rewrite first_zeros, Nat.add_0_r; ring.
  - rewrite (E1_stopped g m (true :: repeat false n) n).
    2: { cbn [first]. rewrite first_zeros, repeat_length; auto. }
    change (false :: repeat false n) with (repeat false (S n)).
    replace (n + S m)%nat with (S n + m)%nat by lia.
    transitivity (mu n * g (Some n) + surv (S n) * E1 (fun h => g (first h)) m (repeat false (S n))).
    + cbn [surv]; unfold mu, hz; ring.
    + rewrite IHm. cbn [psum]. ring.
Qed.
Lemma E1_first : forall g m, E1 (fun h => g (first h)) m [] =
  psum (fun k => mu k * g (Some k)) m + surv m * g None.
Proof.
  intros g m. assert (K := E1_from g m 0). cbn [surv repeat psum Nat.add] in K. lra.
Qed.
End ONE.

(** Independence: blind strategies give a product. *)
Lemma EV_product : forall O1 O2 (V1 : list bool -> O1) (V2 : list bool -> O2) p1 p2 F m h1 h2,
  EV V1 V2 (blind V1 p1) (blind V2 p2) F m h1 h2
  = E1 (ob V1 p1) (fun k1 => E1 (ob V2 p2) (fun k2 => F k1 k2) m h2) m h1.
Proof.
  intros O1 O2 V1 V2 p1 p2 F m; induction m; intros h1 h2; cbn [EV E1]; auto.
  rewrite !IHm. cbv zeta. change (blind V1 p1 h1 (V1 h2)) with (ob V1 p1 h1).
  change (blind V2 p2 h2 (V2 h1)) with (ob V2 p2 h2).
  rewrite !(E1_lin (ob V1 p1)). ring.
Qed.

(** ** mu_i: the law of the departure date of a strategy against an opponent who always plays 0 *)
Section DATE.
Variable O : Type.
Variable V : list bool -> O.
Variable g : strategy O.
Notation obg := (ob V g).
Lemma ob01 : forall h, 0 <= obg h <= 1. Proof. intros; apply prob_01. Qed.
Definition never : R := proj1_sig (surv_lim obg ob01).
Lemma never_lim : Un_cv (surv obg) never.
Proof. unfold never; destruct surv_lim; auto. Qed.
Definition dmass (o : option nat) : R := match o with Some n => mu obg n | None => never end.
Lemma never_pos : 0 <= never.
Proof.
  destruct (Rle_dec 0 never); auto. exfalso. destruct (never_lim (- never)) as [N HN]; [lra|].
  specialize (HN N (Nat.le_refl _)). assert (P := surv_pos _ ob01 N).
  unfold R_dist in HN; rewrite Rabs_right in HN; lra.
Qed.
Lemma dmass_pos : forall o, 0 <= dmass o.
Proof. intros [n|]; [apply mu_pos, ob01|apply never_pos]. Qed.
Lemma dmass_total : infinite_sum (fun n => dmass (Some n)) (1 - dmass None).
Proof.
  intros eps He; destruct (never_lim eps He) as [N HN]; exists N; intros n Hn.
  rewrite sum_psum. cbn [dmass]. change (fun n0 => mu obg n0) with (mu obg). rewrite surv_mu.
  specialize (HN (S n) ltac:(lia)). unfold R_dist in *.
  rewrite <- Rabs_Ropp. match goal with |- Rabs ?a < _ => match type of HN with Rabs ?b < _ => replace a with b by ring end end. auto.
Qed.
Definition date_law : dlaw := mklaw _ _ _ dmass dmass_pos dmass_total.

Lemma never_le : forall n, never <= surv obg n.
Proof.
  intros n. apply decreasing_ineq; [|apply never_lim].
  intros k; cbn [surv]. assert (M := mu_pos _ ob01 k). unfold mu in M. lra.
Qed.

(** One-player expectations: distance between the truncated and the full one. *)
Lemma one_close : forall f v m, bdd f -> isE date_law f v ->
  Rabs (E1 obg (fun h => f (first h)) m [] - v) <= 20 * (surv obg m - never).
Proof.
  intros f v m Hb Hv. rewrite E1_first.
  assert (L := never_le m). assert (B := Hb None).
  destruct m as [|m].
  - cbn [psum surv]. assert (K : -10 <= v <= 10) by (eapply isE_bound; [exact Hb|exact Hv]).
    (* a crude bound: v - f(None) = E(f - f(None)) *)
    assert (T : isE date_law (fun o => f o + - f None) (v + - f None)) by (apply isE_plus; [auto|apply isE_const]).
    unfold isE in T. cbn [mass date_law dmass] in T.
    replace (v + - f None - never * (f None + - f None)) with (v - f None) in T by ring.
    assert (Tot := dmass_total). cbn [dmass] in Tot.
    assert (U : v - f None <= 20 * (1 - never)).
    { eapply isum_le; [|exact T|apply (isum_scal _ _ 20 Tot)]. intros n; simpl.
      rewrite Rmult_comm. apply Rmult_le_compat_r; [apply mu_pos, ob01|specialize (Hb (Some n)); lra]. }
    assert (W : (-20) * (1 - never) <= v - f None).
    { eapply isum_le; [|apply (isum_scal _ _ (-20) Tot)|exact T]. intros n; simpl.
      rewrite (Rmult_comm (mu _ _)). apply Rmult_le_compat_r; [apply mu_pos, ob01|specialize (Hb (Some n)); lra]. }
    apply Rabs_le; cbn [surv] in L; lra.
  - assert (T := truncation _ _ _ date_law f v m Hb Hv). rewrite !sum_psum in T. cbn [mass date_law dmass] in T.
    change (fun n => mu obg n) with (mu obg) in T. rewrite surv_mu in T.
    set (P := psum (fun k => mu obg k * f (Some k)) (S m)) in *. set (z := surv obg (S m)) in *.
    assert (- (10 * (z - never)) <= (z - never) * f None <= 10 * (z - never)).
    { split; [|rewrite Rmult_comm; apply Rmult_le_compat_r; lra].
      replace (- (10 * (z - never))) with ((z - never) * (-10)) by ring. apply Rmult_le_compat_l; lra. }
    apply Rabs_le; lra.
Qed.
Lemma surv_close : forall eps, 0 < eps -> exists N, forall m, (N <= m)%nat -> 20 * (surv obg m - never) < eps.
Proof.
  intros eps He; destruct (never_lim (eps / 20)) as [N HN]; [lra|]. exists N; intros m Hm.
  specialize (HN m Hm). unfold R_dist in HN; apply Rabs_def2 in HN; lra.
Qed.
Lemma one_limit : forall f v, bdd f -> isE date_law f v ->
  Un_cv (fun m => E1 obg (fun h => f (first h)) m []) v.
Proof.
  intros f v Hb Hv eps He; destruct (surv_close eps He) as [N HN]; exists N; intros m Hm.
  eapply Rle_lt_trans; [apply one_close; eauto|apply HN; auto].
Qed.
End DATE.
Arguments date_law {O} _ _.
Arguments never {O} _ _.

Lemma E1_diff : forall p, (forall h, 0 <= p h <= 1) -> forall f k z, (forall h, Rabs (f h - k h) <= z) ->
  forall m h, Rabs (E1 p f m h - E1 p k m h) <= z.
Proof.
  intros p Hp f k z Hz; induction m; intros h; cbn [E1]; auto.
  assert (A := IHm (true :: h)). assert (B := IHm (false :: h)). specialize (Hp h).
  replace (p h * E1 p f m (true :: h) + (1 - p h) * E1 p f m (false :: h)
     - (p h * E1 p k m (true :: h) + (1 - p h) * E1 p k m (false :: h)))
   with (p h * (E1 p f m (true :: h) - E1 p k m (true :: h)) + (1 - p h) * (E1 p f m (false :: h) - E1 p k m (false :: h))) by ring.
  eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult, (Rabs_right (p h)), (Rabs_right (1 - p h)) by lra.
  assert (p h * Rabs (E1 p f m (true :: h) - E1 p k m (true :: h)) <= p h * z) by (apply Rmult_le_compat_l; lra).
  assert ((1 - p h) * Rabs (E1 p f m (false :: h) - E1 p k m (false :: h)) <= (1 - p h) * z) by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

(** ** Lemma 'red': the payoff in the game is the payoff of the laws mu_1, mu_2 *)
Section RED.
Variables O1 O2 : Type.
Variables (V1 : list bool -> O1) (V2 : list bool -> O2).
Hypothesis HV1 : delay_ge2 V1.
Hypothesis HV2 : delay_ge2 V2.

Theorem coupling : forall v : payoff, lag2 v -> forall (g1 : strategy O1) (g2 : strategy O2),
  is_payoff V1 V2 v g1 g2 (pay v (date_law V1 g1) (date_law V2 g2)).
Proof.
  intros v Hlag g1 g2.
  pose (A := fun o1 : date => payT v o1 (date_law V2 g2)).
  assert (HA : forall o1, isE (date_law V2 g2) (v o1) (A o1)) by (intros; apply E_spec).
  assert (BA : bdd A) by (intros o; apply E_bdd).
  assert (HP : isE (date_law V1 g1) A (pay v (date_law V1 g1) (date_law V2 g2))) by apply E_spec.
  set (P := pay v (date_law V1 g1) (date_law V2 g2)) in *.
  intros eps He.
  destruct (surv_close _ V1 g1 (eps / 2)) as [N1 H1]; [lra|]. destruct (surv_close _ V2 g2 (eps / 2)) as [N2 H2]; [lra|].
  exists (N1 + N2)%nat; intros m Hm. specialize (H1 m ltac:(lia)). specialize (H2 m ltac:(lia)).
  rewrite (EV_blind _ _ V1 V2 HV1 HV2 v Hlag) by auto. rewrite EV_product.
  assert (D1 := one_close _ V1 g1 A P m BA HP).
  assert (D2 := E1_diff (ob V1 g1) (ob01 _ V1 g1)
     (fun k1 => E1 (ob V2 g2) (fun k2 => read v k1 k2) m []) (fun k1 => A (first k1)) (20 * (surv (ob V2 g2) m - never V2 g2))
     (fun h => one_close _ V2 g2 (v (first h)) (A (first h)) m (val_bdd v _) (HA (first h))) m []).
  unfold R_dist.
  match goal with |- Rabs (?a - ?q) < _ => match type of D2 with Rabs (_ - ?z) <= _ =>
    replace (a - q) with ((a - z) + (z - q)) by ring end end.
  eapply Rle_lt_trans; [apply Rabs_triang|]. lra.
Qed.
Lemma payoff_unique : forall v (g1 : strategy O1) (g2 : strategy O2) r r',
  is_payoff V1 V2 v g1 g2 r -> is_payoff V1 V2 v g1 g2 r' -> r = r'.
Proof. intros v g1 g2 r r' A B; exact (UL_sequence _ _ _ A B). Qed.
End RED.

(** ** The strategy "play 1 exactly at the stage o" (at no stage for [None]) *)
Definition at_prob {O : Type} (o : date) (own : list bool) (_ : O) : R :=
  match o with Some n => if (length own =? n)%nat then 1 else 0 | None => 0 end.
Lemma at_01 : forall O o own (z : O), 0 <= at_prob o own z <= 1.
Proof. intros O [n|] own z; cbn; [destruct (length own =? n)%nat|]; lra. Qed.
Definition play_at {O : Type} (o : date) : strategy O := mkstrat (at_prob o) (at_01 O o).

Section PLAYAT.
Variable Ob : Type.
Variable V : list bool -> Ob.
Lemma ob_at : forall n k, ob V (play_at (Some n)) (repeat false k) = if (k =? n)%nat then 1 else 0.
Proof. intros; unfold ob; cbn [prob play_at at_prob]; rewrite repeat_length; auto. Qed.
Lemma ob_never : forall h, ob V (play_at None) h = 0.
Proof. reflexivity. Qed.
Lemma play_at_E1 : forall (f : option nat -> R) n m k, (k <= n)%nat -> (n < k + m)%nat ->
  E1 (ob V (play_at (Some n))) (fun h => f (first h)) m (repeat false k) = f (Some n).
Proof.
  intros f n; induction m; intros k A B; [lia|]. cbn [E1]. rewrite ob_at. destruct (Nat.eqb_spec k n) as [->|D].
  - rewrite (E1_stopped _ f m (true :: repeat false n) n); [ring|].
    cbn [first]; rewrite first_zeros, repeat_length; auto.
  - change (false :: repeat false k) with (repeat false (S k)). rewrite (IHm (S k)) by lia. ring.
Qed.
Lemma play_never_E1 : forall (f : option nat -> R) m k,
  E1 (ob V (play_at None)) (fun h => f (first h)) m (repeat false k) = f None.
Proof.
  intros f; induction m; intros k; cbn [E1]; [rewrite first_zeros; auto|].
  rewrite ob_never. change (false :: repeat false k) with (repeat false (S k)). rewrite IHm. ring.
Qed.
Lemma play_at_law : forall o f, bdd f -> isE (date_law V (play_at o)) f (f o).
Proof.
  intros o f Hf. destruct (isE_exists _ _ _ (date_law V (play_at o)) f Hf) as [r Hr].
  replace (f o) with r; auto. eapply UL_sequence; [apply (one_limit _ V _ f r Hf Hr)|].
  intros eps He. exists (match o with Some n => S n | None => O end). intros m Hm. unfold R_dist.
  replace (E1 _ _ m []) with (f o); [rewrite Rminus_diag_eq, Rabs_R0; auto|].
  destruct o as [n|]; symmetry; [apply (play_at_E1 f n m 0); lia|apply (play_never_E1 f m 0)].
Qed.

End PLAYAT.

(** ** Theorem 'general' *)
Theorem general : forall O1 O2 (V1 : list bool -> O1) (V2 : list bool -> O2), delay_ge2 V1 -> delay_ge2 V2 ->
  forall (g1 : strategy O1) (g2 : strategy O2), ~ game_equilibrium V1 V2 ubar1 ubar2 (1 / 10000) g1 g2.
Proof.
  intros O1 O2 V1 V2 HV1 HV2 g1 g2.
  destruct lag2_u as [_ [_ [L3 L4]]].
  assert (KT : forall v : payoff, forall o, pay v (date_law V1 (play_at o)) (date_law V2 g2) = payT v o (date_law V2 g2)).
  { intros v o; apply E_eq. apply (play_at_law _ V1 o (fun o => payT v o (date_law V2 g2))). intros o'; apply E_bdd. }
  assert (KD : forall v : payoff, forall o, pay v (date_law V1 g1) (date_law V2 (play_at o)) = payD v (date_law V1 g1) o).
  { intros v o; eapply isE_unique; [apply pay_swap|].
    apply (play_at_law _ V2 o (fun o => payD v (date_law V1 g1) o)). intros o'; apply E_bdd. }
  assert (N := no_equilibrium_raw (date_law V1 g1) (date_law V2 g2)). unfold no_pure_gain1, no_pure_gain2 in N.
  intros [r1 [r2 [R1 [R2 [A B]]]]]; apply N; split; intros o.
  - assert (Z := A _ _ (coupling _ _ V1 V2 HV1 HV2 Ubar1 L3 (play_at o) g2)).
    rewrite (payoff_unique _ _ _ _ _ _ _ _ _ R1 (coupling _ _ V1 V2 HV1 HV2 Ubar1 L3 g1 g2)), KT, bar1, bar1_T in Z. lra.
  - assert (Z := B _ _ (coupling _ _ V1 V2 HV1 HV2 Ubar2 L4 g1 (play_at o))).
    rewrite (payoff_unique _ _ _ _ _ _ _ _ _ R2 (coupling _ _ V1 V2 HV1 HV2 Ubar2 L4 g1 g2)), KD, bar2, bar2_D in Z. lra.
Qed.
