(** Main.v -- the definitions against the paper, sanity checks, final theorems, axioms. *)
Require Import Reals Lra Lia List.
Require Import Laws Fubini Core Payoff SharpA Game SharpB.
Import ListNotations.
Open Scope R_scope.

(** ** The payoff function against rules (i)-(iv), in stage numbers t, s >= 1 *)
Definition even t := exists k, t = (2 * k)%nat.
Definition odd3 t := exists k, (1 <= k)%nat /\ t = (2 * k + 1)%nat.
Ltac tab' := intros; unfold even, odd3 in *; repeat match goal with H : exists _, _ |- _ => destruct H end;
  unfold rules, alone1, near; decide_all; reflexivity.

Lemma rule_i : rules None None = (1, 1).
Proof. reflexivity. Qed.
Lemma rule_ii : forall s, (1 <= s)%nat ->
  rules None (Some s) = (4, 0) /\ forall t, (s + 2 <= t)%nat -> rules (Some t) (Some s) = (4, 0).
Proof. split; tab'. Qed.
Lemma rule_iii : forall t T2, (1 <= t)%nat -> (T2 = None \/ exists s, T2 = Some s /\ (t + 2 <= s)%nat) ->
  (t = 1%nat -> rules (Some t) T2 = (3, 1)) /\ (even t -> rules (Some t) T2 = (-1, 1)) /\
  (odd3 t -> rules (Some t) T2 = (0, 1)).
Proof. intros t T2 Ht [->|[s [-> Hs]]]; repeat split; tab'. Qed.
Lemma rule_iv_1 : rules (Some 1%nat) (Some 1%nat) = (3, 4) /\ rules (Some 1%nat) (Some 2%nat) = (3, 1).
Proof. split; reflexivity. Qed.
Lemma rule_iv_even : forall t, (1 <= t)%nat -> even t ->
  rules (Some t) (Some (t - 1)%nat) = (10, 0) /\ rules (Some t) (Some t) = (10, 0) /\
  rules (Some t) (Some (t + 1)%nat) = (-1, 4).
Proof. repeat split; tab'. Qed.
Lemma rule_iv_odd : forall t, odd3 t ->
  rules (Some t) (Some (t - 1)%nat) = (4, 4) /\ rules (Some t) (Some t) = (8, 1) /\
  rules (Some t) (Some (t + 1)%nat) = (8, 1).
Proof. repeat split; tab'. Qed.
(** The date [Some n] is stage n+1, so every stage t >= 1 is the stage of exactly one date. *)
Lemma stage_number : forall t, (1 <= t)%nat -> stage (Some (t - 1)%nat) = Some t.
Proof. intros t H; unfold stage; f_equal; lia. Qed.

(** ** The definitions are not vacuous *)
(** With a large eps everything is an equilibrium. *)
Lemma sanity_laws : forall (v : payoff) x y, no_gain1 v 20 x y /\ no_gain2 v 20 x y.
Proof.
  assert (P : forall v x y, -10 <= pay v x y <= 10) by (intros; apply E_bdd).
  intros v x y; split; intros z; [assert (A := P v z y)|assert (A := P v x z)]; assert (B := P v x y); lra.
Qed.
Lemma pay_range : forall (v : payoff) lo hi, (forall d1 d2, lo <= v d1 d2 <= hi) ->
  forall x y, lo <= pay v x y <= hi.
Proof.
  intros v lo hi H x y; eapply isE_bound; [|apply E_spec]; intros d1; simpl.
  eapply isE_bound; [|apply E_spec]; intros d2; apply H.
Qed.
(** With delay >= 2 the payoffs of the game exist for all strategies and lie in [0,1]. *)
Theorem payoffs_exist : forall d, (2 <= d)%nat -> forall g1 g2 : strategy (list bool),
  exists r1 r2, 0 <= r1 <= 1 /\ 0 <= r2 <= 1 /\
    is_payoff (visible d) (visible d) ubar1 g1 g2 r1 /\ is_payoff (visible d) (visible d) ubar2 g1 g2 r2.
Proof.
  intros d Hd g1 g2. assert (V := visible_delay d Hd). destruct lag2_u as [_ [_ [L3 L4]]].
  exists (pay Ubar1 (date_law (visible d) g1) (date_law (visible d) g2)),
         (pay Ubar2 (date_law (visible d) g1) (date_law (visible d) g2)).
  split; [apply pay_range, ubar1_range|split; [apply pay_range, ubar2_range|split]];
  [apply (coupling _ _ _ _ V V Ubar1 L3)|apply (coupling _ _ _ _ V V Ubar2 L4)].
Qed.
Lemma sanity_game : forall d, (2 <= d)%nat -> forall g1 g2 : strategy (list bool),
  game_equilibrium (visible d) (visible d) ubar1 ubar2 1 g1 g2.
Proof.
  intros d Hd g1 g2. destruct (payoffs_exist d Hd g1 g2) as [r1 [r2 [B1 [B2 [R1 R2]]]]].
  exists r1, r2; repeat split; auto; intros g r Hr.
  - destruct (payoffs_exist d Hd g g2) as [r1' [_ [B1' [_ [R1' _]]]]].
    rewrite (payoff_unique _ _ _ _ _ _ _ _ _ Hr R1'); lra.
  - destruct (payoffs_exist d Hd g1 g) as [_ [r2' [_ [B2' [_ R2']]]]].
    rewrite (payoff_unique _ _ _ _ _ _ _ _ _ Hr R2'); lra.
Qed.
(** If each player plays 1 exactly at a prescribed date, the payoff is the entry of the table. *)
Lemma sanity_play : forall d, (2 <= d)%nat -> forall o1 o2,
  is_payoff (visible d) (visible d) ubar1 (play_at o1) (play_at o2) (ubar1 o1 o2) /\
  is_payoff (visible d) (visible d) ubar2 (play_at o1) (play_at o2) (ubar2 o1 o2).
Proof.
  intros d Hd o1 o2. assert (V := visible_delay d Hd). destruct lag2_u as [_ [_ [L3 L4]]].
  assert (K : forall v : payoff, pay v (date_law (visible d) (play_at o1)) (date_law (visible d) (play_at o2)) = v o1 o2).
  { intros v. apply E_eq. replace (v o1 o2) with (payT v o1 (date_law (visible d) (play_at o2))).
    - apply (play_at_law _ (visible d) o1 (fun o => payT v o (date_law (visible d) (play_at o2)))). intros o; apply E_bdd.
    - apply E_eq. apply (play_at_law _ (visible d) o2 (v o1)). apply val_bdd. }
  split.
  - assert (Z := coupling _ _ _ _ V V Ubar1 L3 (play_at o1) (play_at o2)). rewrite K in Z; exact Z.
  - assert (Z := coupling _ _ _ _ V V Ubar2 L4 (play_at o1) (play_at o2)). rewrite K in Z; exact Z.
Qed.

(** ** Final theorems *)

(** (1) Laws x, y on {1,2,...} + infinity, raw payoffs, pure deviations. *)
Theorem Sharp_A : forall x y : dlaw,
  ~ ((forall t : date, payT U1 t y <= pay U1 x y + 11 / 10000) /\
     (forall s : date, payD U2 x s <= pay U2 x y + 4 / 10000)).
Proof. exact no_equilibrium_raw. Qed.

(** The same with normalised payoffs (u1+1)/11, u2/4 and eps = 1/10000. *)
Theorem Sharp_A_normalised : forall x y : dlaw,
  ~ ((forall t : date, payT Ubar1 t y <= pay Ubar1 x y + 1 / 10000) /\
     (forall s : date, payD Ubar2 x s <= pay Ubar2 x y + 1 / 10000)).
Proof.
  intros x y [A B]; apply (Sharp_A x y); split; intros z.
  - specialize (A z); rewrite bar1, bar1_T in A; lra.
  - specialize (B z); rewrite bar2, bar2_D in B; lra.
Qed.

(** The same with deviations to arbitrary laws. *)
Theorem Sharp_A_laws : forall x y : dlaw,
  ~ ((forall x' : dlaw, pay Ubar1 x' y <= pay Ubar1 x y + 1 / 10000) /\
     (forall y' : dlaw, pay Ubar2 x y' <= pay Ubar2 x y + 1 / 10000)).
Proof.
  intros x y [A B]; apply (Sharp_A_normalised x y); split;
  [apply (proj1 (pure_suffices1 _ _ _ _) A)|apply (proj1 (pure_suffices2 _ _ _ _) B)].
Qed.

(** (2) The game with fixed delay d >= 2. *)
Theorem Sharp_B : forall d : nat, (2 <= d)%nat -> forall g1 g2 : strategy (list bool),
  ~ game_equilibrium (visible d) (visible d) ubar1 ubar2 (1 / 10000) g1 g2.
Proof. intros d Hd; apply general; apply visible_delay; auto. Qed.

(** The game under every monitoring with delay at least two (Theorem 'general'). *)
Theorem Sharp_B_general : forall (O1 O2 : Type) (V1 : list bool -> O1) (V2 : list bool -> O2),
  delay_ge2 V1 -> delay_ge2 V2 -> forall (g1 : strategy O1) (g2 : strategy O2),
  ~ game_equilibrium V1 V2 ubar1 ubar2 (1 / 10000) g1 g2.
Proof. exact general. Qed.

(** The information structure with fixed delay d has perfect recall and eventual perfect monitoring. *)
Theorem Monitoring : forall d, (1 <= d)%nat -> forall w1 w2 w1' w2' : nat -> bool,
  (forall t, (info d w1 w2 (S t) = info d w1' w2' (S t) -> info d w1 w2 t = info d w1' w2' t /\ w1 t = w1' t) /\
             (info d w2 w1 (S t) = info d w2' w1' (S t) -> info d w2 w1 t = info d w2' w1' t /\ w2 t = w2' t)) /\
  (forall n, w1 n <> w1' n \/ w2 n <> w2' n ->
     forall t, (n + d <= t)%nat -> info d w1 w2 t <> info d w1' w2' t /\ info d w2 w1 t <> info d w2' w1' t).
Proof.
  intros d Hd w1 w2 w1' w2'; split.
  - intros t; split; apply perfect_recall; auto.
  - intros n; apply eventual_perfect_monitoring; auto.
Qed.

Print Assumptions Sharp_A.
Print Assumptions Sharp_A_normalised.
Print Assumptions Sharp_A_laws.
Print Assumptions Sharp_B.
Print Assumptions Sharp_B_general.
Print Assumptions Monitoring.
Print Assumptions payoffs_exist.
