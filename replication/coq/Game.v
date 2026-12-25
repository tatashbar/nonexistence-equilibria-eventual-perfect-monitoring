(** Game.v -- the stopping game with delayed monitoring (Section 'The game').
    Stages are numbered 0,1,2,... inside histories (index n is stage n+1 of the paper).
    A history is a list of actions, the most recent one first; [true] is the action 1. *)
Require Import Reals Lra Lia List.
Require Import Laws Fubini Core Payoff SharpA.
Import ListNotations.
Open Scope R_scope.

(** ** Definitions *)

(** Fixed delay d >= 1: after n past stages, i.e. at stage t = n+1, a player sees the
    opponent's actions of the stages <= t-d; these are all but the last d-1 past ones. *)
Definition visible (d : nat) (h : list bool) : list bool := skipn (d - 1) h.

(** General monitoring: a player sees a function V of the opponent's past actions.  The
    delay is at least two if V does not depend on the opponent's most recent action. *)
Definition delay_ge2 {O : Type} (V : list bool -> O) : Prop :=
  forall (a a' : bool) (h : list bool), V (a :: h) = V (a' :: h).
Lemma visible_delay : forall d, (2 <= d)%nat -> delay_ge2 (visible d).
Proof. intros d Hd a a' h; unfold visible. destruct d as [|[|d]]; try lia. reflexivity. Qed.

(** A behaviour strategy: the probability of playing 1, as a function of the own past
    actions and of what is seen of the opponent's past actions. *)
Record strategy (O : Type) := mkstrat {
  prob :> list bool -> O -> R;
  prob_01 : forall own seen, 0 <= prob own seen <= 1 }.
Arguments mkstrat {O} _ _.
Arguments prob {O} _ _ _.
Arguments prob_01 {O} _ _ _.

(** The first stage (index) at which 1 was played, if any. *)
Fixpoint first (h : list bool) : option nat :=
  match h with
  | [] => None
  | a :: h' => match first h' with Some n => Some n | None => if a then Some (length h') else None end
  end.

(** Expectation of a function F of the two histories after m more stages, when the
    players mix independently at every stage; player 1 sees V1 of player 2's actions,
    player 2 sees V2 of player 1's actions. *)
Section GAME.
Variables O1 O2 : Type.
Variables (V1 : list bool -> O1) (V2 : list bool -> O2).
Fixpoint EV (p1 : list bool -> O1 -> R) (p2 : list bool -> O2 -> R)
   (F : list bool -> list bool -> R) (m : nat) (h1 h2 : list bool) : R :=
  match m with
  | O => F h1 h2
  | S m' =>
      let q1 := p1 h1 (V1 h2) in
      let q2 := p2 h2 (V2 h1) in
      q1 * q2 * EV p1 p2 F m' (true :: h1) (true :: h2)
      + q1 * (1 - q2) * EV p1 p2 F m' (true :: h1) (false :: h2)
      + (1 - q1) * q2 * EV p1 p2 F m' (false :: h1) (true :: h2)
      + (1 - q1) * (1 - q2) * EV p1 p2 F m' (false :: h1) (false :: h2)
  end.

(** The payoff v(T1,T2) read off from the histories, "not yet" counting as "never". *)
Definition read (v : date -> date -> R) (h1 h2 : list bool) : R := v (first h1) (first h2).

(** r is the expected payoff of the profile: the limit of the expected truncated payoffs. *)
Definition is_payoff (v : date -> date -> R) (g1 : strategy O1) (g2 : strategy O2) (r : R) : Prop :=
  Un_cv (fun m => EV g1 g2 (read v) m [] []) r.

(** (g1,g2) is an eps-equilibrium for the payoff functions v1, v2: both payoffs exist and
    no player can gain more than eps by changing to any other strategy of his. *)
Definition game_equilibrium (v1 v2 : date -> date -> R) (eps : R) (g1 : strategy O1) (g2 : strategy O2) : Prop :=
  exists r1 r2, is_payoff v1 g1 g2 r1 /\ is_payoff v2 g1 g2 r2 /\
    (forall g1' r, is_payoff v1 g1' g2 r -> r <= r1 + eps) /\
    (forall g2' r, is_payoff v2 g1 g2' r -> r <= r2 + eps).
End GAME.
Arguments EV {O1 O2} _ _ _ _ _ _ _ _.
Arguments is_payoff {O1 O2} _ _ _ _ _ _.
Arguments game_equilibrium {O1 O2} _ _ _ _ _ _ _.

(** ** The information structure with fixed delay d: perfect recall and eventual perfect
    monitoring; truncated payoffs are eventually exact on every infinite play. *)
Fixpoint hist (w : nat -> bool) (n : nat) : list bool :=
  match n with O => [] | S m => w m :: hist w m end.
(** What a player knows after n stages when the infinite play is (own, opp). *)
Definition info (d : nat) (own opp : nat -> bool) (n : nat) := (hist own n, visible d (hist opp n)).

Lemma skipn_hist : forall w j n, skipn j (hist w n) = hist w (n - j).
Proof. intros w j; induction j; intros [|n]; auto. cbn [hist skipn]. rewrite IHj. f_equal; lia. Qed.
Lemma visible_hist : forall d w n, visible d (hist w n) = hist w (n - (d - 1)).
Proof. intros; apply skipn_hist. Qed.
Lemma hist_length : forall w n, length (hist w n) = n.
Proof. intros; induction n; simpl; auto. Qed.
Lemma hist_inj : forall w w' n, hist w n = hist w' n -> forall k, (k < n)%nat -> w k = w' k.
Proof.
  intros w w' n; induction n; intros E k Hk; [lia|]. injection E as E1 E2.
  destruct (Nat.eq_dec k n) as [->|]; auto. apply IHn; auto; lia.
Qed.
Lemma hist_ext : forall w w' n, (forall k, (k < n)%nat -> w k = w' k) -> hist w n = hist w' n.
Proof. intros w w' n; induction n; intros E; cbn [hist]; auto. rewrite E, IHn; auto. Qed.
(** The information is exactly: own actions of the first n stages, and the opponent's
    actions of the stages with index k, k + d <= n. *)
Lemma info_iff : forall d w1 w2 w1' w2' n, (1 <= d)%nat -> (info d w1 w2 n = info d w1' w2' n <->
  (forall k, (k < n)%nat -> w1 k = w1' k) /\ (forall k, (k + d <= n)%nat -> w2 k = w2' k)).
Proof.
  intros d w1 w2 w1' w2' n Hd; unfold info; rewrite !visible_hist; split.
  - intros E; injection E as A B; split; intros k Hk.
    + apply (hist_inj _ _ _ A); auto.
    + apply (hist_inj _ _ _ B); lia.
  - intros [A B]; f_equal; apply hist_ext; auto. intros k Hk; apply B; lia.
Qed.
(** If two infinite plays differ at the stage with index n, both players tell them apart
    after every number t >= n + d of stages. *)
Lemma eventual_perfect_monitoring : forall d w1 w2 w1' w2' n, (1 <= d)%nat -> (w1 n <> w1' n \/ w2 n <> w2' n) ->
  forall t, (n + d <= t)%nat -> info d w1 w2 t <> info d w1' w2' t /\ info d w2 w1 t <> info d w2' w1' t.
Proof.
  intros d w1 w2 w1' w2' n Hd D t Ht; rewrite !info_iff by auto; split; intros [A B];
  destruct D as [D|D]; apply D; first [apply A; lia | apply B; lia].
Qed.
(** The information after t+1 stages determines the information after t stages and the own action between. *)
Lemma perfect_recall : forall d w1 w2 w1' w2' t, (1 <= d)%nat -> info d w1 w2 (S t) = info d w1' w2' (S t) ->
  info d w1 w2 t = info d w1' w2' t /\ w1 t = w1' t.
Proof.
  intros d w1 w2 w1' w2' t Hd; rewrite !info_iff by auto; intros [A B]; repeat split; intros; auto.
Qed.

Definition stops_at (w : nat -> bool) (o : option nat) : Prop :=
  match o with
  | Some n => w n = true /\ forall k, (k < n)%nat -> w k = false
  | None => forall k, w k = false
  end.
Lemma first_none : forall w n, (forall k, (k < n)%nat -> w k = false) -> first (hist w n) = None.
Proof. intros w n; induction n; intros Hw; cbn [hist first]; auto. rewrite IHn, Hw by auto; auto. Qed.
Lemma first_exact : forall w o, stops_at w o -> exists N, forall m, (N <= m)%nat -> first (hist w m) = o.
Proof.
  intros w [n|] Hw; cbn in Hw.
  - destruct Hw as [A B]. exists (S n). intros m Hm. induction Hm; cbn [hist first].
    + rewrite first_none by auto. rewrite A, hist_length; auto.
    + rewrite IHHm; auto.
  - exists O; intros; apply first_none; auto.
Qed.
Theorem truncation_exact : forall v w1 w2 o1 o2, stops_at w1 o1 -> stops_at w2 o2 ->
  exists N, forall m, (N <= m)%nat -> read v (hist w1 m) (hist w2 m) = v o1 o2.
Proof.
  intros v w1 w2 o1 o2 A B. destruct (first_exact _ _ A) as [N1 H1]. destruct (first_exact _ _ B) as [N2 H2].
  exists (N1 + N2)%nat; intros m Hm; unfold read; rewrite H1, H2 by lia; auto.
Qed.

(** ** Display (corner): leaving two or more stages later is the same as never leaving *)
Definition lag2 (w : date -> date -> R) : Prop :=
  (forall i j, (i + 2 <= j)%nat -> w (Some i) (Some j) = w (Some i) None) /\
  (forall i j, (j + 2 <= i)%nat -> w (Some i) (Some j) = w None (Some j)).
Lemma corner1 : forall i j, (i + 2 <= j)%nat -> rules (stage (Some i)) (stage (Some j)) = rules (stage (Some i)) None.
Proof.
  intros i j H; unfold stage, rules. destruct (Nat.leb_spec (j + 1 + 2) (i + 1)); [lia|].
  destruct (Nat.leb_spec (i + 1 + 2) (j + 1)); [auto|lia].
Qed.
Lemma corner2 : forall i j, (j + 2 <= i)%nat -> rules (stage (Some i)) (stage (Some j)) = rules None (stage (Some j)).
Proof. intros i j H; unfold stage, rules. destruct (Nat.leb_spec (j + 1 + 2) (i + 1)); [auto|lia]. Qed.
Lemma lag2_u : lag2 u1 /\ lag2 u2 /\ lag2 ubar1 /\ lag2 ubar2.
Proof.
  repeat split; intros i j H; unfold ubar1, ubar2, u1, u2;
  first [rewrite corner1 by auto | rewrite corner2 by auto]; reflexivity.
Qed.

(** ** Coupling, part 1: only the behaviour against zeros matters *)
Section COUPLING.
Variables O1 O2 : Type.
Variables (V1 : list bool -> O1) (V2 : list bool -> O2).
Hypothesis HV1 : delay_ge2 V1.
Hypothesis HV2 : delay_ge2 V2.
Variable w : date -> date -> R.
Hypothesis Hlag : lag2 w.
Notation EVw := (EV V1 V2).

(** Once a player has seen a 1, the payoff no longer depends on the future. *)
Lemma settled1 : forall p1 p2 m h1 h2 i, first h1 = Some i -> length h1 = length h2 ->
  (i + 2 <= length h1)%nat -> EVw p1 p2 (read w) m h1 h2 = read w h1 h2.
Proof.
  intros p1 p2 m; induction m; intros h1 h2 i Hf Hl Hi; cbn [EV]; auto.
  assert (K : forall a1 a2, EVw p1 p2 (read w) m (a1 :: h1) (a2 :: h2) = read w h1 h2).
  { intros a1 a2. rewrite (IHm _ _ i); [|cbn [first]; rewrite Hf; auto|simpl; auto|simpl; lia].
    unfold read; cbn [first]; rewrite Hf. destruct (first h2); auto. destruct a2; auto.
    rewrite <- Hl. apply (proj1 Hlag); auto. }
  rewrite !K. ring.
Qed.
Lemma settled2 : forall p1 p2 m h1 h2 j, first h2 = Some j -> length h1 = length h2 ->
  (j + 2 <= length h2)%nat -> EVw p1 p2 (read w) m h1 h2 = read w h1 h2.
Proof.
  intros p1 p2 m; induction m; intros h1 h2 i Hf Hl Hi; cbn [EV]; auto.
  assert (K : forall a1 a2, EVw p1 p2 (read w) m (a1 :: h1) (a2 :: h2) = read w h1 h2).
  { intros a1 a2. rewrite (IHm _ _ i); [|cbn [first]; rewrite Hf; auto|simpl; auto|simpl; lia].
    unfold read; cbn [first]; rewrite Hf. destruct (first h1); auto. destruct a1; auto.
    rewrite Hl. apply (proj2 Hlag); auto. }
  rewrite !K. ring.
Qed.

Lemma first_lt : forall h i, first h = Some i -> (i < length h)%nat.
Proof.
  induction h as [|a h IH]; cbn [first length]; intros i E; [discriminate|].
  destruct (first h) as [n|]; [injection E as <-; specialize (IH n eq_refl); lia|].
  destruct a; [injection E as <-; lia|discriminate].
Qed.
Lemma first_zero : forall h, first h = None -> h = repeat false (length h).
Proof.
  induction h as [|a h IH]; cbn [first length repeat]; intros E; auto.
  destruct (first h); [discriminate|]. destruct a; [discriminate|]. f_equal; auto.
Qed.
Lemma first_tl : forall a h i, first h = Some i -> first (a :: h) = Some i.
Proof. intros a h i E; cbn [first]; rewrite E; auto. Qed.
(** Either a 1 lies at least two stages back, or nothing but zeros has been seen. *)
Lemma seen : forall h, (exists i, first h = Some i /\ (i + 2 <= length h)%nat) \/
  (forall O (V : list bool -> O), delay_ge2 V -> V h = V (repeat false (length h))).
Proof.
  intros [|a h]; [right; reflexivity|]. cbn [length].
  destruct (first h) as [i|] eqn:E.
  - left; exists i; split; [apply first_tl; auto|apply first_lt in E; lia].
  - right. intros O V HV. cbn [repeat]. rewrite <- (first_zero h E). apply HV.
Qed.

(** The strategy that ignores the opponent and acts as if he had played only zeros,
    as a function of the own history. *)
Definition ob {O : Type} (V : list bool -> O) (p : list bool -> O -> R) : list bool -> R :=
  fun h => p h (V (repeat false (length h))).
Definition blind {O : Type} (V : list bool -> O) (p : list bool -> O -> R) : list bool -> O -> R := fun own _ => ob V p own.

Lemma EV_blind : forall p1 p2 m h1 h2, length h1 = length h2 ->
  EVw p1 p2 (read w) m h1 h2 = EVw (blind V1 p1) (blind V2 p2) (read w) m h1 h2.
Proof.
  intros p1 p2 m; induction m; intros h1 h2 Hl; auto.
  destruct (seen h1) as [[i [A B]]|Z1]; [rewrite !(settled1 _ _ _ _ _ i); auto|].
  destruct (seen h2) as [[i [A B]]|Z2]; [rewrite !(settled2 _ _ _ _ _ i); auto|].
  cbn [EV]. rewrite !IHm by (simpl; auto).
  replace (blind V1 p1 h1 (V1 h2)) with (p1 h1 (V1 h2)) by (unfold blind, ob; rewrite (Z2 _ V1 HV1), Hl; auto).
  replace (blind V2 p2 h2 (V2 h1)) with (p2 h2 (V2 h1)) by (unfold blind, ob; rewrite (Z1 _ V2 HV2), Hl; auto).
  auto.
Qed.
End COUPLING.
