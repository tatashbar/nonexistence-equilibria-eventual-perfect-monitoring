(** Payoff.v -- the payoff function of Section 'The game', laws of departure dates,
    expected payoffs, pure and mixed deviations. *)
Require Import Reals Lra Lia Arith.
Require Import Laws Fubini.
Open Scope R_scope.

(** ** The rules (i)-(iv).
    [T1, T2 : option nat]: [Some t] = first departure at stage t (t = 1,2,...), [None] = never.
    The value is (payoff of player 1, payoff of player 2). *)

(** (iii): player 1 leaves at stage t, player 2 much later or never. *)
Definition alone1 (t : nat) : R * R :=
  if (t =? 1)%nat then (3, 1) else if Nat.even t then (-1, 1) else (0, 1).
(** (iv): both leave, |t - s| <= 1. *)
Definition near (t s : nat) : R * R :=
  if (t =? 1)%nat then (if (s =? 1)%nat then (3, 4) else (3, 1))
  else if Nat.even t then (if (s =? t + 1)%nat then (-1, 4) else (10, 0))
  else (if (s =? t - 1)%nat then (4, 4) else (8, 1)).

Definition rules (T1 T2 : option nat) : R * R :=
  match T1, T2 with
  | None, None => (1, 1)                          (* (i) *)
  | None, Some s => (4, 0)                        (* (ii) *)
  | Some t, None => alone1 t                      (* (iii) *)
  | Some t, Some s =>
      if (s + 2 <=? t)%nat then (4, 0)            (* (ii) *)
      else if (t + 2 <=? s)%nat then alone1 t     (* (iii) *)
      else near t s                               (* (iv) *)
  end.

(** Dates.  To have every natural number used, the date [Some n] stands for stage n+1;
    [None] is "never" (infinity). *)
Notation date := (option nat).
Definition stage (d : date) : option nat := match d with Some n => Some (n + 1)%nat | None => None end.

(** The raw payoffs u_1, u_2 and the normalised payoffs. *)
Definition u1 (d1 d2 : date) : R := fst (rules (stage d1) (stage d2)).
Definition u2 (d1 d2 : date) : R := snd (rules (stage d1) (stage d2)).
Definition ubar1 (d1 d2 : date) : R := (u1 d1 d2 + 1) / 11.
Definition ubar2 (d1 d2 : date) : R := u2 d1 d2 / 4.

(** Probability laws on {1,2,...} + infinity (see Laws.v). *)
Definition dlaw := law date (@Some nat) None.

(** Decide all comparisons and parities. *)
Lemma even_cases : forall n, (Nat.even n = true /\ exists k, n = (2 * k)%nat) \/
                             (Nat.even n = false /\ exists k, n = (2 * k + 1)%nat).
Proof.
  intros n; destruct (Nat.Even_or_Odd n) as [[k Hk]|[k Hk]]; [left|right]; split; try (exists k; exact Hk); subst.
  - rewrite Nat.even_mul; auto.
  - rewrite Nat.even_add, Nat.even_mul; auto.
Qed.
Ltac decide_all :=
  repeat match goal with
  | |- context [(?a <=? ?b)%nat] => destruct (Nat.leb_spec a b); try lia
  | |- context [(?a =? ?b)%nat] => destruct (Nat.eqb_spec a b); try lia
  | |- context [Nat.even ?a] =>
      let E := fresh "E" in let k := fresh "k" in let H := fresh "H" in
      destruct (even_cases a) as [[E [k H]]|[E [k H]]]; rewrite E; clear E; try lia
  end.
Ltac tab := unfold ubar1, ubar2, u1, u2, stage, rules, alone1, near; decide_all; cbn [fst snd]; try lra.

Lemma u1_range : forall d1 d2, -1 <= u1 d1 d2 <= 10.
Proof. intros [t|] [s|]; tab. Qed.
Lemma u2_range : forall d1 d2, 0 <= u2 d1 d2 <= 4.
Proof. intros [t|] [s|]; tab. Qed.
Lemma ubar1_range : forall d1 d2, 0 <= ubar1 d1 d2 <= 1.
Proof. intros d1 d2; assert (H := u1_range d1 d2); unfold ubar1; lra. Qed.
Lemma ubar2_range : forall d1 d2, 0 <= ubar2 d1 d2 <= 1.
Proof. intros d1 d2; assert (H := u2_range d1 d2); unfold ubar2; lra. Qed.

(** ** Expected payoffs *)

(** A payoff function with a bound, so that expectations exist. *)
Record payoff := mkpay { val :> date -> date -> R; val_bdd : forall d1, bdd (val d1) }.
Lemma range_bdd : forall (v : date -> date -> R) lo hi, -10 <= lo -> hi <= 10 ->
  (forall d1 d2, lo <= v d1 d2 <= hi) -> forall d1, bdd (v d1).
Proof. intros v lo hi A B H d1 d2; specialize (H d1 d2); lra. Qed.
Definition U1 : payoff := mkpay u1 (range_bdd u1 (-1) 10 ltac:(lra) ltac:(lra) u1_range).
Definition U2 : payoff := mkpay u2 (range_bdd u2 0 4 ltac:(lra) ltac:(lra) u2_range).
Definition Ubar1 : payoff := mkpay ubar1 (range_bdd ubar1 0 1 ltac:(lra) ltac:(lra) ubar1_range).
Definition Ubar2 : payoff := mkpay ubar2 (range_bdd ubar2 0 1 ltac:(lra) ltac:(lra) ubar2_range).

(** Player 1 uses the date d1, player 2 the law y;  player 1 the law x, player 2 the date d2;
    both use laws: [pay v x y] = sum_d1 x(d1) sum_d2 y(d2) v(d1,d2). *)
Definition payT (v : payoff) (d1 : date) (y : dlaw) : R := E y (v d1) (val_bdd v d1).
Definition payD (v : payoff) (x : dlaw) (d2 : date) : R := E x (fun d1 => v d1 d2) (fun d1 => val_bdd v d1 d2).
Definition pay (v : payoff) (x y : dlaw) : R := E x (fun d1 => payT v d1 y) (fun d1 => E_bdd _ _ _ y (v d1) (val_bdd v d1)).

(** No pure deviation of player 1 (player 2) gains more than e. *)
Definition no_pure_gain1 (v : payoff) (e : R) (x y : dlaw) := forall d1, payT v d1 y <= pay v x y + e.
Definition no_pure_gain2 (v : payoff) (e : R) (x y : dlaw) := forall d2, payD v x d2 <= pay v x y + e.
(** The same for deviations to arbitrary laws. *)
Definition no_gain1 (v : payoff) (e : R) (x y : dlaw) := forall x' : dlaw, pay v x' y <= pay v x y + e.
Definition no_gain2 (v : payoff) (e : R) (x y : dlaw) := forall y' : dlaw, pay v x y' <= pay v x y + e.

(** The other order of summation gives the same payoff. *)
Lemma pay_swap : forall v (x y : dlaw), isE y (fun d => payD v x d) (pay v x y).
Proof.
  intros v x y.
  assert (B : bdd (fun d => payD v x d)) by (intros d; apply E_bdd).
  replace (pay v x y) with (E y _ B); [apply E_spec|].
  symmetry. eapply (fubini _ _ _ _ _ _ x y v); try (intros; apply E_spec).
  intros; apply val_bdd.
Qed.

(** Normalisation. *)
Lemma isE_affine : forall (x : dlaw) f v a b, isE x f v -> isE x (fun d => a * f d + b) (a * v + b).
Proof. intros; apply isE_plus; [apply isE_scal; auto|apply isE_const]. Qed.
Lemma bar1_T : forall d y, payT Ubar1 d y = (payT U1 d y + 1) / 11.
Proof.
  intros; apply E_eq. replace ((payT U1 d y + 1) / 11) with (1/11 * payT U1 d y + 1/11) by field.
  eapply isE_ext; [|apply isE_affine, E_spec]. intros s; cbn; unfold ubar1; field.
Qed.
Lemma bar2_T : forall d y, payT Ubar2 d y = payT U2 d y / 4.
Proof.
  intros; apply E_eq. replace (payT U2 d y / 4) with (1/4 * payT U2 d y + 0) by field.
  eapply isE_ext; [|apply isE_affine, E_spec]. intros s; cbn; unfold ubar2; field.
Qed.
Lemma bar2_D : forall x d, payD Ubar2 x d = payD U2 x d / 4.
Proof.
  intros; apply E_eq. replace (payD U2 x d / 4) with (1/4 * payD U2 x d + 0) by field.
  eapply isE_ext; [|apply isE_affine, E_spec]. intros s; cbn; unfold ubar2; field.
Qed.
Lemma bar1 : forall x y, pay Ubar1 x y = (pay U1 x y + 1) / 11.
Proof.
  intros; apply E_eq. replace ((pay U1 x y + 1) / 11) with (1/11 * pay U1 x y + 1/11) by field.
  eapply isE_ext; [|apply isE_affine, E_spec]. intros t; simpl; rewrite bar1_T; field.
Qed.
Lemma bar2 : forall x y, pay Ubar2 x y = pay U2 x y / 4.
Proof.
  intros; apply E_eq. replace (pay U2 x y / 4) with (1/4 * pay U2 x y + 0) by field.
  eapply isE_ext; [|apply isE_affine, E_spec]. intros t; simpl; rewrite bar2_T; field.
Qed.

(** ** Point masses; pure deviations suffice *)
Lemma isum_point : forall m, infinite_sum (fun n => if (n =? m)%nat then 1 else 0) 1.
Proof.
  intros m eps He; exists m; intros n Hn.
  replace (sum_f_R0 (fun n0 => if (n0 =? m)%nat then 1 else 0) n) with 1.
  - unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; auto.
  - assert (Z : forall k, (k < m)%nat -> sum_f_R0 (fun n0 => if (n0 =? m)%nat then 1 else 0) k = 0).
    { induction k; intros Hk.
      - unfold sum_f_R0. destruct (Nat.eqb_spec 0 m); [lia|auto].
      - rewrite tech5, IHk by lia. destruct (Nat.eqb_spec (S k) m); [lia|lra]. }
    induction Hn as [|q Hq IH].
    + destruct m as [|m']; [reflexivity|]. rewrite tech5, Z by lia. rewrite Nat.eqb_refl; lra.
    + rewrite tech5, <- IH. destruct (Nat.eqb_spec (S q) m); [lia|lra].
Qed.
Lemma isum_zero : infinite_sum (fun _ => 0) 0.
Proof.
  assert (Z := isum_scal _ _ 0 (isum_point 0)). rewrite Rmult_0_l in Z.
  eapply isum_ext; [|exact Z]; intros; simpl; ring.
Qed.
Lemma dirac : forall d0 : date, exists x : dlaw, forall g, isE x g (g d0).
Proof.
  intros [m|].
  - pose (p := fun d : date => match d with Some n => if (n =? m)%nat then 1 else 0 | None => 0 end).
    assert (Hn : forall d, 0 <= p d) by (intros [n|]; cbn; [destruct (n =? m)%nat|]; lra).
    assert (Ht : infinite_sum (fun n => p (Some n)) (1 - p None)).
    { cbn. rewrite Rminus_0_r. apply isum_point. }
    exists (mklaw _ _ _ p Hn Ht). intros g; unfold isE; cbn.
    replace (g (Some m) - 0 * g None) with (g (Some m) * 1) by ring.
    eapply isum_ext; [|apply (isum_scal _ _ (g (Some m)) (isum_point m))].
    intros q; simpl. destruct (Nat.eqb_spec q m) as [->|]; ring.
  - pose (p := fun d : date => match d with Some n => 0 | None => 1 end).
    assert (Hn : forall d, 0 <= p d) by (intros [n|]; cbn; lra).
    assert (Ht : infinite_sum (fun n => p (Some n)) (1 - p None)).
    { cbn. rewrite Rminus_diag_eq by auto. apply isum_zero. }
    exists (mklaw _ _ _ p Hn Ht). intros g; unfold isE; cbn.
    replace (g None - 1 * g None) with 0 by ring. eapply isum_ext; [|apply isum_zero]. intros; simpl; ring.
Qed.
Theorem pure_suffices1 : forall v e x y, no_gain1 v e x y <-> no_pure_gain1 v e x y.
Proof.
  intros v e x y; split.
  - intros H d0; destruct (dirac d0) as [x' Hx']. specialize (H x').
    replace (payT v d0 y) with (pay v x' y); auto. apply E_eq. apply (Hx' (fun d => payT v d y)).
  - intros H x'. eapply isE_le; [intros t; apply (H t) | apply E_spec | apply isE_const].
Qed.
Theorem pure_suffices2 : forall v e x y, no_gain2 v e x y <-> no_pure_gain2 v e x y.
Proof.
  intros v e x y; split.
  - intros H d0; destruct (dirac d0) as [y' Hy']. specialize (H y').
    replace (payD v x d0) with (pay v x y'); auto.
    eapply isE_unique; [apply pay_swap | apply (Hy' (fun d => payD v x d))].
  - intros H y'. eapply isE_le; [intros t; apply (H t) | apply pay_swap | apply isE_const].
Qed.
