(** Core.v -- the case analysis of the proof of Theorem 'general', from the formulas
    for R and Q on.  Indices are those of the paper: b k (k >= 1) is the probability of
    stage 2k, c k (k >= 1) that of stage 2k+1, b 0 = x(H) that of stage 1; y1 k and y2 k
    (k >= 1) are the probabilities of the two copies 2k-1 and 2k of s_k.
    c 0, y1 0, y2 0 are never used.  SS, TT are the tails S_k, T_k. *)
Require Import Reals Lra Lia Arith.
Open Scope R_scope.

Fixpoint psum (f : nat -> R) (n : nat) : R := match n with O => 0 | S m => psum f m + f m end.
Fixpoint cnt (g : nat -> bool) (n : nat) : nat :=
  match n with O => O | S m => if g m then S (cnt g m) else cnt g m end.

Lemma psum_nonneg : forall f n, (forall k, 0 <= f k) -> 0 <= psum f n.
Proof. intros f n H; induction n; simpl; [lra|specialize (H n); lra]. Qed.
Lemma psum_single : forall f n k, (forall j, 0 <= f j) -> (k < n)%nat -> f k <= psum f n.
Proof.
  intros f n k H; induction n; intros Hk; [lia|]; cbn [psum].
  destruct (Nat.eq_dec k n) as [->|].
  - assert (P := psum_nonneg f n H); lra.
  - specialize (H n); assert (f k <= psum f n) by (apply IHn; lia); lra.
Qed.
Lemma psum_le : forall f g n, (forall k, f k <= g k) -> psum f n <= psum g n.
Proof. intros f g n H; induction n; cbn [psum]; [lra|specialize (H n); lra]. Qed.
Lemma psum_scal : forall f al n, psum (fun k => al * f k) n = al * psum f n.
Proof. intros f al n; induction n; cbn [psum]; [ring|rewrite IHn; ring]. Qed.

(** The last index counted. *)
Lemma cnt_ex : forall g K n, (S n <= cnt g K)%nat -> exists i, (i < K)%nat /\ g i = true /\ (n <= cnt g i)%nat.
Proof.
  intros g K n; induction K; cbn [cnt]; intros H; [lia|].
  destruct (g K) eqn:G; [exists K; repeat split; auto; lia|].
  destruct (IHK H) as [i [A [B C]]]; exists i; repeat split; auto.
Qed.

(** Least and largest index with a property. *)
Lemma least : forall (P : nat -> Prop), (forall n, {P n} + {~ P n}) -> forall N, P N ->
  exists n, P n /\ forall k, (k < n)%nat -> ~ P k.
Proof.
  intros P D N. induction N as [N IH] using lt_wf_ind; intros HN.
  assert (Q : (exists k, (k < N)%nat /\ P k) \/ forall k, (k < N)%nat -> ~ P k).
  { clear IH HN. induction N as [|N IHN]; [right; intros; lia|].
    destruct (D N) as [y|n]; [left; exists N; auto|].
    destruct IHN as [[k [A B]]|A]; [left; exists k; split; auto|right].
    intros k Hk; destruct (Nat.eq_dec k N) as [->|]; auto. apply A; lia. }
  destruct Q as [[k [A B]]|A]; [exact (IH k A B)|exists N; auto].
Qed.
Lemma largest : forall (P : nat -> Prop), (forall n, {P n} + {~ P n}) -> forall N,
  (forall k, (N < k)%nat -> ~ P k) ->
  (forall k, (1 <= k)%nat -> ~ P k) \/
  (exists n, (1 <= n)%nat /\ P n /\ forall k, (n < k)%nat -> ~ P k).
Proof.
  intros P D; induction N; intros HN.
  - left; intros; apply HN; lia.
  - destruct (D (S N)) as [y|n]; [right; exists (S N); repeat split; auto; lia|].
    apply IHN. intros k Hk. destruct (Nat.eq_dec k (S N)) as [->|]; auto. apply HN; lia.
Qed.

Section CORE.
Variables b c y1 y2 SS TT : nat -> R.
Variables m1 m2 V V' : R.
Definition y (k : nat) := y1 k + y2 k.

(** eps_1 and eps_2 of the paper. *)
Definition e1 := 11 / 10000.
Definition e2 := 4 / 10000.

(** Formulas (R), (Q). *)
Definition Rb (k : nat) := match k with O => 4 * m2 - 1 | _ => 6 * y k - 5 * SS k - m2 end.
Definition Rc (k : nat) := 4 * y (S k) - 4 * SS (S k).
Definition Rinf := m2.
Definition Q1 (k : nat) := match k with O => 0 | S j => 3 * b j - c k - TT k end.
Definition Q2 (k : nat) := 3 * c k - TT k.
Definition Qinf := m1.

Hypothesis b_pos : forall k, 0 <= b k.
Hypothesis c_pos : forall k, 0 <= c k.
Hypothesis y1_pos : forall k, 0 <= y1 k.
Hypothesis y2_pos : forall k, 0 <= y2 k.
Hypothesis m1_pos : 0 <= m1.
Hypothesis m2_pos : 0 <= m2.
Hypothesis SS_pos : forall k, 0 <= SS k.
Hypothesis TT_pos : forall k, 0 <= TT k.
Hypothesis SS_step : forall k, SS k = SS (S k) + y (S k).
Hypothesis TT_step : forall k, TT k = TT (S k) + b k + c (S k).
Hypothesis SS_0 : SS O = 1 - m2.
Hypothesis TT_0 : TT O = 1 - m1.
Hypothesis SS_lim : forall z, 0 < z -> exists K, SS K <= z.
Hypothesis TT_lim : forall z, 0 < z -> exists K, TT K <= z.

(** V, V' bound all pure payoffs, and the average regret is at most e1, e2. *)
Hypothesis V_b : forall k, Rb k <= V.
Hypothesis V_c : forall k, (1 <= k)%nat -> Rc k <= V.
Hypothesis V_inf : Rinf <= V.
Hypothesis V'_1 : forall k, (1 <= k)%nat -> Q1 k <= V'.
Hypothesis V'_2 : forall k, (1 <= k)%nat -> Q2 k <= V'.
Hypothesis V'_inf : Qinf <= V'.
Hypothesis loss1 : forall K,
  m1 * (V - Rinf) + psum (fun k => b k * (V - Rb k) + c (S k) * (V - Rc (S k))) K <= e1.
Hypothesis loss2 : forall K,
  m2 * (V' - Qinf) + psum (fun k => y1 (S k) * (V' - Q1 (S k)) + y2 (S k) * (V' - Q2 (S k))) K <= e2.

Lemma y_pos : forall k, 0 <= y k.
Proof. intros k; unfold y; specialize (y1_pos k); specialize (y2_pos k); lra. Qed.

(** ** Good and bad dates for a threshold h *)
Definition gb h k := V - h <= Rb k.
Definition gc h k := V - h <= Rc k.
Definition gs1 h k := V' - h <= Q1 k.
Definition gs2 h k := V' - h <= Q2 k.
(** some copy of s_k is good *)
Definition gs h k := gs1 h k \/ gs2 h k.
Definition gbd h k : {gb h k} + {~ gb h k} := Rle_dec _ _.
Definition gcd h k : {gc h k} + {~ gc h k} := Rle_dec _ _.
Definition gs1d h k : {gs1 h k} + {~ gs1 h k} := Rle_dec _ _.
Definition gs2d h k : {gs2 h k} + {~ gs2 h k} := Rle_dec _ _.
Definition gsd h k : {gs h k} + {~ gs h k}.
Proof. unfold gs; destruct (gs1d h k); [left; auto|]; destruct (gs2d h k); [left; auto|right; tauto]. Defined.

Definition bad1 h k := (if gbd h k then 0 else b k) + (if gcd h (S k) then 0 else c (S k)).
Definition bad2 h k := (if gs1d h (S k) then 0 else y1 (S k)) + (if gs2d h (S k) then 0 else y2 (S k)).

Lemma weight : forall W h p d (g : {W - h <= d} + {~ (W - h <= d)}), 0 <= p -> d <= W ->
  h * (if g then 0 else p) <= p * (W - d).
Proof.
  intros W h p d [g|g] Hp Hd.
  - rewrite Rmult_0_r; apply Rmult_le_pos; lra.
  - rewrite Rmult_comm; apply Rmult_le_compat_l; lra.
Qed.
Lemma term1_pos : forall k, 0 <= b k * (V - Rb k) + c (S k) * (V - Rc (S k)).
Proof.
  intros k. assert (A := V_b k). assert (B := V_c (S k) ltac:(lia)).
  apply Rplus_le_le_0_compat; apply Rmult_le_pos; auto; lra.
Qed.

(** The bad dates of player i have total probability at most e_i / h. *)
Lemma bad1_mass : forall h K, h * psum (bad1 h) K <= e1.
Proof.
  intros h K; eapply Rle_trans; [|apply (loss1 K)].
  assert (0 <= m1 * (V - Rinf)) by (apply Rmult_le_pos; lra).
  rewrite <- psum_scal.
  assert (psum (fun k => h * bad1 h k) K <= psum (fun k => b k * (V - Rb k) + c (S k) * (V - Rc (S k))) K); [|lra].
  apply psum_le; intros k; unfold bad1.
  rewrite Rmult_plus_distr_l; apply Rplus_le_compat.
  - exact (weight V h (b k) (Rb k) (gbd h k) (b_pos k) (V_b k)).
  - exact (weight V h (c (S k)) (Rc (S k)) (gcd h (S k)) (c_pos (S k)) (V_c (S k) ltac:(lia))).
Qed.
Lemma bad2_mass : forall h K, h * psum (bad2 h) K <= e2.
Proof.
  intros h K; eapply Rle_trans; [|apply (loss2 K)].
  assert (0 <= m2 * (V' - Qinf)) by (apply Rmult_le_pos; lra).
  rewrite <- psum_scal.
  assert (psum (fun k => h * bad2 h k) K <= psum (fun k => y1 (S k) * (V' - Q1 (S k)) + y2 (S k) * (V' - Q2 (S k))) K); [|lra].
  apply psum_le; intros k; unfold bad2.
  rewrite Rmult_plus_distr_l; apply Rplus_le_compat.
  - exact (weight V' h (y1 (S k)) (Q1 (S k)) (gs1d h (S k)) (y1_pos _) (V'_1 (S k) ltac:(lia))).
  - exact (weight V' h (y2 (S k)) (Q2 (S k)) (gs2d h (S k)) (y2_pos _) (V'_2 (S k) ltac:(lia))).
Qed.
Lemma bad1_pos : forall h k, 0 <= bad1 h k.
Proof. intros h k; unfold bad1; specialize (b_pos k); specialize (c_pos (S k)); destruct (gbd h k), (gcd h (S k)); lra. Qed.
Lemma bad2_pos : forall h k, 0 <= bad2 h k.
Proof. intros h k; unfold bad2; specialize (y1_pos (S k)); specialize (y2_pos (S k)); destruct (gs1d h (S k)), (gs2d h (S k)); lra. Qed.

(** Regret of a single date times its probability. *)
Lemma regret_b : forall k, b k * (V - Rb k) <= e1.
Proof.
  intros k. assert (L := loss1 (S k)). assert (P := psum_single _ (S k) k term1_pos ltac:(lia)). cbn beta in P.
  assert (0 <= m1 * (V - Rinf)) by (apply Rmult_le_pos; lra).
  assert (0 <= c (S k) * (V - Rc (S k))) by (apply Rmult_le_pos; auto; specialize (V_c (S k) ltac:(lia)); lra).
  lra.
Qed.
Lemma regret_c : forall k, c (S k) * (V - Rc (S k)) <= e1.
Proof.
  intros k. assert (L := loss1 (S k)). assert (P := psum_single _ (S k) k term1_pos ltac:(lia)). cbn beta in P.
  assert (0 <= m1 * (V - Rinf)) by (apply Rmult_le_pos; lra).
  assert (0 <= b k * (V - Rb k)) by (apply Rmult_le_pos; auto; specialize (V_b k); lra).
  lra.
Qed.
Lemma regret_inf1 : m1 * (V - m2) <= e1.
Proof. assert (L := loss1 O); cbn [psum] in L; unfold Rinf in L; lra. Qed.
Lemma regret_inf2 : m2 * (V' - m1) <= e2.
Proof. assert (L := loss2 O); cbn [psum] in L; unfold Qinf in L; lra. Qed.
Lemma regret_le : forall p q d, 0 < q -> q <= p -> 0 <= d -> forall e, p * d <= e -> d <= e / q.
Proof.
  intros p q d Hq Hp Hd e He. apply Rmult_le_reg_l with q; auto.
  replace (q * (e / q)) with e by (field; lra).
  eapply Rle_trans; [|exact He]. apply Rmult_le_compat_r; auto.
Qed.

(** Monotone tails. *)
Lemma SS_anti : forall k j, (k <= j)%nat -> SS j <= SS k.
Proof. intros k j H; induction H; [lra|]. assert (St := SS_step m); assert (P := y_pos (S m)); lra. Qed.
Lemma TT_anti : forall k j, (k <= j)%nat -> TT j <= TT k.
Proof. intros k j H; induction H; [lra|]. assert (St := TT_step m); specialize (b_pos m); specialize (c_pos (S m)); lra. Qed.

(** Stretches of bad dates carry little mass. *)
Lemma bad2_eq : forall h k, ~ gs h (S k) -> bad2 h k = y (S k).
Proof. intros h k N; unfold bad2, y, gs in *; destruct (gs1d h (S k)), (gs2d h (S k)); tauto. Qed.
Lemma bad_s_range : forall h d k, (forall j, (k < j <= k + d)%nat -> ~ gs h j) ->
  h * (SS k - SS (k + d)) <= e2 \/ h < 0.
Proof.
  intros h d k H.
  assert (E : SS k - SS (k + d) <= psum (bad2 h) (k + d) - psum (bad2 h) k).
  { induction d.
    - rewrite Nat.add_0_r; lra.
    - rewrite Nat.add_succ_r; cbn [psum]. rewrite Nat.add_succ_r in H.
      assert (IH := IHd ltac:(intros; apply H; lia)). assert (St := SS_step (k + d)).
      rewrite bad2_eq by (apply H; lia). lra. }
  destruct (Rlt_le_dec h 0) as [|Hh]; [right; auto|left].
  assert (A := bad2_mass h (k + d)). assert (B := psum_nonneg (bad2 h) k (bad2_pos h)).
  eapply Rle_trans; [|exact A]. apply Rmult_le_compat_l; lra.
Qed.
Lemma bad_s_tail : forall h k, 0 < h -> (forall j, (k < j)%nat -> ~ gs h j) -> h * SS k <= e2.
Proof.
  intros h k Hh H. destruct (Rle_dec (h * SS k) e2) as [|N]; auto; exfalso.
  assert (P : 0 < (h * SS k - e2) / h / 2) by (repeat apply Rdiv_lt_0_compat; lra).
  destruct (SS_lim _ P) as [K HK].
  assert (M := SS_anti K (k + K) ltac:(lia)).
  destruct (bad_s_range h K k ltac:(intros; apply H; lia)) as [R|R]; [|lra].
  assert (h * SS (k + K) <= h * ((h * SS k - e2) / h / 2)) by (apply Rmult_le_compat_l; lra).
  replace (h * ((h * SS k - e2) / h / 2)) with ((h * SS k - e2) / 2) in H0 by (field; lra). lra.
Qed.
Lemma bad_1_head : forall h k, (forall j, (j < k)%nat -> ~ gb h j /\ ~ gc h (S j)) -> 1 - m1 - TT k <= psum (bad1 h) k.
Proof.
  intros h k H. rewrite <- TT_0.
  induction k; cbn [psum]; [lra|]. assert (IH := IHk ltac:(intros; apply H; lia)).
  assert (St := TT_step k). destruct (H k ltac:(lia)) as [A B].
  assert (Bd : bad1 h k = b k + c (S k)).
  { unfold bad1; destruct (gbd h k); [contradiction|]; destruct (gcd h (S k)); [contradiction|]; auto. }
  lra.
Qed.

(** Inequalities (ub), (ub2). *)
Lemma ub_b : forall k, (1 <= k)%nat -> 6 * y k <= V + m2 + 5 * SS k.
Proof. intros [|k] H; [lia|]. specialize (V_b (S k)); cbn [Rb] in V_b; lra. Qed.
Lemma ub_c : forall k, (1 <= k)%nat -> 4 * y (S k) <= V + 4 * SS (S k).
Proof. intros k H. specialize (V_c k H); unfold Rc in V_c; lra. Qed.
Lemma ub_2c : forall k, 3 * c (S k) <= V' + TT (S k).
Proof. intros k. specialize (V'_2 (S k) ltac:(lia)); unfold Q2 in V'_2; lra. Qed.
Lemma ub_2b : forall k, 3 * b k <= V' + TT (S k) + c (S k).
Proof. intros k. specialize (V'_1 (S k) ltac:(lia)); cbn [Q1] in V'_1; lra. Qed.

(** Statements (bb), (cc), (ss). *)
Lemma bb1 : forall h k, gb h (S k) -> 11 * SS (S k) + V + m2 - h <= 6 * SS k.
Proof. intros h k G. unfold gb in G; cbn [Rb] in G. rewrite (SS_step k); lra. Qed.
Lemma bb2 : forall h k, (2 <= k)%nat -> gb h k -> m2 - h <= V / 2 + SS k.
Proof.
  intros h [|[|k]] Hk G; try lia. unfold gb in G; cbn [Rb] in G.
  assert (U := ub_c (S k) ltac:(lia)). lra.
Qed.
Lemma cc1 : forall h k, gc h k -> 2 * SS (S k) + (V - h) / 4 <= SS k.
Proof. intros h k G. unfold gc, Rc in G. rewrite (SS_step k); lra. Qed.
Lemma cc2 : forall h k, gc h k -> V / 2 + SS (S k) <= m2 + 3 / 2 * h.
Proof. intros h k G. unfold gc, Rc in G. assert (U := ub_b (S k) ltac:(lia)). lra. Qed.
Lemma ss : forall h k, gs h (S k) -> m1 + TT (S k) - h <= 3 * (b k + c (S k)).
Proof.
  intros h k G. unfold Qinf in V'_inf. specialize (b_pos k); specialize (c_pos (S k)).
  destruct G as [G|G]; [unfold gs1 in G; cbn [Q1] in G|unfold gs2, Q2 in G]; lra.
Qed.

(** ** Case 1: m2 <= 1/4.  Thresholds 0.011 and 0.1. *)
Section CASE1.
Hypothesis H2 : m2 <= 1 / 4.
Let h1 := 11 / 1000.
Let h2 := 1 / 10.

Lemma c1a : ~ gb h1 O.
Proof. unfold gb, h1; cbn [Rb]. unfold Rinf in V_inf. lra. Qed.
Lemma c1b : forall k, gc h1 k -> SS k <= 2 * m2 - 3 / 4 * V + 303 / 10000.
Proof.
  intros k G. assert (A := cc2 _ _ G). assert (U := ub_b (S k) ltac:(lia)).
  rewrite (SS_step k). unfold h1 in *; lra.
Qed.
Lemma c1c : forall k, (forall j, (j < S k)%nat -> ~ gb h1 j /\ ~ gc h1 (S j)) -> ~ gs h2 (S k).
Proof.
  intros k H G. assert (A := bad_1_head h1 (S k) H). assert (C := ss _ k G).
  assert (B := bad1_mass h1 (S k)). assert (D := psum_single (bad1 h1) (S k) k (bad1_pos h1) ltac:(lia)).
  destruct (H k ltac:(lia)) as [X Y]. unfold bad1 at 1 in D.
  destruct (gbd h1 k); [contradiction|]. destruct (gcd h1 (S k)); [contradiction|].
  unfold h1, h2, e1 in *; lra.
Qed.

Lemma case1 : False.
Proof.
  unfold Rinf in V_inf.
  assert (F : exists f, SS f <= 1/2 /\ forall k, (k < f)%nat -> 1/2 < SS k).
  { destruct (SS_lim (1/2)) as [K HK]; [lra|].
    destruct (least (fun k => SS k <= 1/2) (fun k => Rle_dec _ _) K HK) as [f [A B]].
    exists f; split; auto. intros k Hk; apply B in Hk; lra. }
  destruct F as [[|f] [Hf Lf]]; [lra|].
  assert (Cb : forall k, (k < S f)%nat -> ~ gc h1 k).
  { intros k K G. assert (X := c1b k G). specialize (Lf k K). lra. }
  assert (Bb : forall k, (k < S f)%nat -> ~ gb h1 k).
  { induction k as [k IH] using lt_wf_ind; intros Hk G.
    destruct k as [|k]; [exact (c1a G)|].
    assert (N : ~ gs h2 (S k)) by (apply c1c; intros j Hj; split; [apply IH; lia|apply Cb; lia]).
    assert (Y : 1 / 10 * y (S k) <= e2).
    { rewrite <- (bad2_eq h2 k N). eapply Rle_trans; [|apply (bad2_mass h2 (S k))].
      apply Rmult_le_compat_l; [unfold h2; lra|]. apply (psum_single (bad2 h2) (S k) k (bad2_pos h2)); lia. }
    unfold gb in G; cbn [Rb] in G. specialize (Lf (S k) Hk). unfold h1, e2 in *; lra. }
  assert (Sb : forall k, (0 < k <= 0 + f)%nat -> ~ gs h2 k).
  { intros [|k] Hk; [lia|]. apply c1c. intros j Hj; split; [apply Bb; lia|apply Cb; lia]. }
  destruct (bad_s_range h2 f 0 Sb) as [R|R]; [|unfold h2 in R; lra]. cbn [Nat.add] in R.
  assert (St := SS_step f).
  assert (Gs : gs h2 (S f)).
  { destruct (gsd h2 (S f)) as [|N]; auto; exfalso.
    assert (Y : 1 / 10 * y (S f) <= e2).
    { rewrite <- (bad2_eq h2 f N). eapply Rle_trans; [|apply (bad2_mass h2 (S f))].
      apply Rmult_le_compat_l; [unfold h2; lra|]. apply (psum_single (bad2 h2) (S f) f (bad2_pos h2)); lia. }
    unfold h2, e2 in *; lra. }
  assert (Gc : gc h1 (S f)).
  { destruct (gcd h1 (S f)) as [|N]; auto; exfalso. revert Gs. apply c1c.
    intros j Hj; split; [apply Bb; lia|].
    destruct (Nat.eq_dec j f) as [->|]; [auto|apply Cb; lia]. }
  assert (X := c1b _ Gc). assert (U := ub_b (S f) ltac:(lia)). unfold h2, e2 in *; lra.
Qed.
End CASE1.

(** ** Case 2: m2 >= 1/4 and m1 >= 1/6.  Threshold 1/15 for player 2. *)
Section CASE2.
Hypothesis H2 : 1 / 4 <= m2.
Hypothesis H1 : 1 / 6 <= m1.
Let h2 := 1 / 15.

Lemma c2V : V <= m2 + 66 / 10000.
Proof.
  unfold Rinf in V_inf. assert (A := regret_le m1 (1/6) (V - m2) ltac:(lra) H1 ltac:(lra) _ regret_inf1).
  unfold e1 in A; lra.
Qed.
Lemma c2s : forall k, gs h2 (S k) -> 1 / 30 <= b k + c (S k).
Proof. intros k G. assert (A := ss _ k G). assert (P := TT_pos (S k)). unfold h2 in A; lra. Qed.
Lemma c2end : SS 1 <= V / 4 + 12 / 1000 -> False.
Proof.
  intros X. assert (U := ub_b 1 ltac:(lia)). assert (St := SS_step 0). assert (A := V_b O). cbn [Rb] in A.
  assert (B := c2V). lra.
Qed.

Lemma case2 : False.
Proof.
  assert (HV := c2V). unfold Rinf in V_inf.
  assert (NB : exists N, forall k, (N < k)%nat -> ~ gs h2 k).
  { destruct (TT_lim (1 / 60)) as [N HN]; [lra|]. exists N; intros [|k] Hk G; [lia|].
    assert (A := c2s k G). assert (B := TT_anti N k ltac:(lia)). rewrite TT_step in B.
    assert (P := TT_pos (S k)). lra. }
  destruct NB as [N HN].
  destruct (largest (gs h2) (gsd h2) N HN) as [NoG|[n [n1 [Gn Ln]]]].
  - (* n = 0 *)
    assert (T := bad_s_tail h2 1 ltac:(unfold h2; lra) ltac:(intros; apply NoG; lia)).
    apply c2end. unfold h2, e2 in T; lra.
  - assert (T := bad_s_tail h2 n ltac:(unfold h2; lra) Ln).
    assert (T' : SS n <= 6 / 1000) by (unfold h2, e2 in T; lra). clear T.
    destruct n as [|n]; [lia|].
    assert (Cn : c (S n) < 5 / 1000).
    { destruct (Rlt_le_dec (c (S n)) (5 / 1000)) as [|L]; auto; exfalso.
      assert (Vc := V_c (S n) ltac:(lia)).
      assert (A := regret_le _ (5 / 1000) (V - Rc (S n)) ltac:(lra) L ltac:(lra) _ (regret_c n)).
      unfold e1, Rc in A. assert (P := SS_pos (S (S n))). rewrite (SS_step (S n)) in T'. lra. }
    assert (Bn := c2s n Gn).
    assert (Rg : V - Rb n <= 39 / 1000).
    { assert (Vb := V_b n).
      assert (A := regret_le (b n) (1 / 30 - 5 / 1000) (V - Rb n) ltac:(lra) ltac:(lra) ltac:(lra) _ (regret_b n)).
      unfold e1 in A; lra. }
    destruct n as [|n]; [apply c2end; lra|].
    assert (U := ub_c (S n) ltac:(lia)). assert (St := SS_step (S n)).
    destruct n as [|n]; [apply c2end; lra|].
    assert (A := bb2 (39 / 1000) (S (S n)) ltac:(lia) ltac:(unfold gb; lra)). lra.
Qed.
End CASE2.

(** ** Case 3: m2 >= 1/4 and m1 < 1/6.  Threshold 0.02 for player 1. *)
Section CASE3.
Hypothesis H2 : 1 / 4 <= m2.
Hypothesis H1 : m1 < 1 / 6.
Let h1 := 2 / 100.

Lemma c3V' : V' <= m1 + 16 / 10000.
Proof.
  unfold Qinf in V'_inf. assert (A := regret_le m2 (1/4) (V' - m1) ltac:(lra) H2 ltac:(lra) _ regret_inf2).
  unfold e2 in A; lra.
Qed.

(** k is counted by [gB] if b_k is good, by [gC] if c_{k+1} is good. *)
Definition gB k := if gbd h1 k then true else false.
Definition gC k := if gcd h1 (S k) then true else false.
Lemma gB_true : forall k, gB k = true -> gb h1 k.
Proof. intros k; unfold gB; destruct (gbd h1 k); [auto|discriminate]. Qed.
Lemma gC_true : forall k, gC k = true -> gc h1 (S k).
Proof. intros k; unfold gC; destruct (gcd h1 (S k)); [auto|discriminate]. Qed.

Lemma h1m : h1 <= 8 / 100 * m2. Proof. unfold h1; lra. Qed.
Lemma S0m : SS 0 <= 3 * m2. Proof. lra. Qed.

(** At most two of the c_k are good. *)
Lemma cntC : forall K, (cnt gC K <= 2)%nat.
Proof.
  intros K; destruct (le_lt_dec (cnt gC K) 2) as [|L]; auto; exfalso.
  destruct (cnt_ex _ _ _ L) as [l [_ [Gl Ll]]]. destruct (cnt_ex _ _ _ Ll) as [j [Hj [Gj Lj]]].
  destruct (cnt_ex _ _ _ Lj) as [i [Hi [Gi _]]]. apply gC_true in Gl, Gj, Gi.
  assert (A := cc1 _ _ Gl). assert (B := cc1 _ _ Gj). assert (C := cc2 _ _ Gi).
  assert (P := SS_pos (S (S l))). assert (M1 := SS_anti (S (S j)) (S l) ltac:(lia)).
  assert (M2 := SS_anti (S (S i)) (S j) ltac:(lia)). assert (Z := h1m). unfold Rinf in V_inf. lra.
Qed.
(** At most three of the b_k with k >= 1 are good. *)
Lemma cntB : forall K, (cnt gB K <= 4)%nat.
Proof.
  intros K; destruct (le_lt_dec (cnt gB K) 4) as [|L]; auto; exfalso.
  destruct (cnt_ex _ _ _ L) as [k4 [_ [G4 L4]]]. destruct (cnt_ex _ _ _ L4) as [k3 [H3 [G3 L3]]].
  destruct (cnt_ex _ _ _ L3) as [k2 [H2' [G2 L2]]]. destruct (cnt_ex _ _ _ L2) as [k1 [H1' [G1 L1]]].
  destruct (cnt_ex _ _ _ L1) as [k0 [H0 _]]. apply gB_true in G4, G3, G2, G1.
  assert (A := bb2 _ k4 ltac:(lia) G4).
  destruct k4 as [|k4], k3 as [|k3], k2 as [|k2], k1 as [|k1]; try lia.
  assert (B4 := bb1 _ _ G4). assert (B3 := bb1 _ _ G3). assert (B2 := bb1 _ _ G2). assert (B1 := bb1 _ _ G1).
  assert (M3 := SS_anti (S k3) k4 ltac:(lia)). assert (M2 := SS_anti (S k2) k3 ltac:(lia)).
  assert (M1 := SS_anti (S k1) k2 ltac:(lia)). assert (M0 := SS_anti 0 k1 ltac:(lia)).
  assert (Z := h1m). assert (Z0 := S0m). assert (P := SS_pos (S k4)). unfold Rinf in V_inf.
  assert (46 / 100 * m2 <= SS k4) by lra. lra.
Qed.
(** Three good b_k (k >= 1) and two good c_k are impossible. *)
Lemma cntBC : forall K, (4 <= cnt gB K)%nat -> (2 <= cnt gC K)%nat -> False.
Proof.
  intros K L LC.
  destruct (cnt_ex _ _ _ L) as [k3 [_ [G3 L3]]]. destruct (cnt_ex _ _ _ L3) as [k2 [H2' [G2 L2]]].
  destruct (cnt_ex _ _ _ L2) as [k1 [H1' [G1 L1]]]. destruct (cnt_ex _ _ _ L1) as [k0 [H0 _]].
  destruct (cnt_ex _ _ _ LC) as [j [_ [Gj Lj]]]. destruct (cnt_ex _ _ _ Lj) as [i [Hi [Gi _]]].
  apply gB_true in G3, G2, G1. apply gC_true in Gj, Gi.
  assert (C1 := cc1 _ _ Gj). assert (C2 := cc2 _ _ Gi). assert (P := SS_pos (S (S j))).
  assert (MC := SS_anti (S (S i)) (S j) ltac:(lia)).
  assert (A := bb2 _ k3 ltac:(lia) G3).
  destruct k3 as [|k3], k2 as [|k2], k1 as [|k1]; try lia.
  assert (B3 := bb1 _ _ G3). assert (B2 := bb1 _ _ G2). assert (B1 := bb1 _ _ G1).
  assert (M2 := SS_anti (S k2) k3 ltac:(lia)).
  assert (M1 := SS_anti (S k1) k2 ltac:(lia)). assert (M0 := SS_anti 0 k1 ltac:(lia)).
  assert (Z := h1m). assert (Z0 := S0m). unfold Rinf in V_inf.
  assert (V <= 152 / 100 * m2) by lra. lra.
Qed.
Lemma count : forall K, (cnt gB K + cnt gC K <= 5)%nat.
Proof.
  intros K. assert (A := cntB K). assert (B := cntC K). assert (C := cntBC K).
  destruct (le_lt_dec 4 (cnt gB K)), (le_lt_dec 2 (cnt gC K)); lia.
Qed.

(** Growth by at most the factor 4/3 at every good date, from late to early. *)
Lemma growth : forall K, V' + TT O <= (4/3) ^ (cnt gB K + cnt gC K) * (V' + TT K + psum (bad1 h1) K).
Proof.
  unfold Qinf in V'_inf. induction K; [cbn; lra|]. eapply Rle_trans; [exact IHK|]. clear IHK.
  assert (Ba : 0 <= psum (bad1 h1) K) by (apply psum_nonneg, bad1_pos).
  assert (St := TT_step K). assert (Uc := ub_2c K). assert (Ub := ub_2b K).
  assert (Pb := b_pos K). assert (Pc := c_pos (S K)). assert (Pt := TT_pos (S K)).
  set (B := psum (bad1 h1) K) in *. cbn [cnt psum]. fold B. unfold bad1, gB at 2, gC at 2.
  assert (P : 0 <= (4/3) ^ (cnt gB K + cnt gC K)) by (apply pow_le; lra).
  assert (X : forall X W, W <= X -> (4/3) ^ (cnt gB K + cnt gC K) * W <= (4/3) ^ (cnt gB K + cnt gC K) * X)
    by (intros; apply Rmult_le_compat_l; auto).
  destruct (gbd h1 K), (gcd h1 (S K));
  rewrite ?Nat.add_succ_r; cbn [Nat.add pow]; rewrite ?Nat.add_succ_r; cbn [pow].
  - replace (4 / 3 * (4 / 3 * (4 / 3) ^ (cnt gB K + cnt gC K)) * (V' + TT (S K) + (B + (0 + 0))))
      with ((4/3) ^ (cnt gB K + cnt gC K) * (16 / 9 * (V' + TT (S K) + B))) by field. apply X; lra.
  - replace (4 / 3 * (4 / 3) ^ (cnt gB K + cnt gC K) * (V' + TT (S K) + (B + (0 + c (S K)))))
      with ((4/3) ^ (cnt gB K + cnt gC K) * (4 / 3 * (V' + TT (S K) + B + c (S K)))) by field. apply X; lra.
  - replace (4 / 3 * (4 / 3) ^ (cnt gB K + cnt gC K) * (V' + TT (S K) + (B + (b K + 0))))
      with ((4/3) ^ (cnt gB K + cnt gC K) * (4 / 3 * (V' + TT (S K) + B + b K))) by field. apply X; lra.
  - apply X; lra.
Qed.

Lemma case3 : False.
Proof.
  assert (HV := c3V'). unfold Qinf in V'_inf.
  destruct (TT_lim (1 / 10000)) as [K HK]; [lra|].
  assert (G := growth K). assert (B := bad1_mass h1 K). assert (Pt := TT_pos K).
  assert (Ba : 0 <= psum (bad1 h1) K) by (apply psum_nonneg, bad1_pos).
  assert (Pw : (4/3) ^ (cnt gB K + cnt gC K) <= (4/3) ^ 5) by (apply Rle_pow; [lra|apply count]).
  assert (P0 : 0 <= (4/3) ^ (cnt gB K + cnt gC K)) by (apply pow_le; lra).
  assert ((4/3) ^ (cnt gB K + cnt gC K) * (V' + TT K + psum (bad1 h1) K)
          <= (4/3) ^ 5 * (1/6 + 16/10000 + 1/10000 + 55/1000)).
  { apply Rmult_le_compat; auto; unfold h1, e1 in *; lra. }
  lra.
Qed.
End CASE3.

Theorem core : False.
Proof.
  destruct (Rle_lt_dec m2 (1/4)) as [H2|H2]; [apply (case1 H2)|].
  destruct (Rlt_le_dec m1 (1/6)) as [H1|H1]; [apply (case3 (Rlt_le _ _ H2) H1)|apply (case2 (Rlt_le _ _ H2) H1)].
Qed.
End CORE.
