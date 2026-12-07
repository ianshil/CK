From Stdlib Require Import Arith Lia Logic.Classical_Prop.

(** * The isolated root and two convergent sequences

    In “The limits of canonicity”, the appendix to Canonicity chronicles
    for constructive modal logics by de Groot, Padhiar and Shillito,
    [density_root] is denoted by E, [density_a n] by B_n and [density_b n]
    by C_n. The B and C sequences have limits
    [density_ainf] and [density_binf], respectively. A set is clopen
    when membership along each sequence eventually agrees with membership
    at its limit. *)

Inductive density_point :=
| density_root
| density_a (n : nat)
| density_ainf
| density_b (n : nat)
| density_binf.

Definition density_set := density_point -> Prop.
Definition density_subset (P Q : density_set) := forall x, P x -> Q x.
Definition density_clopen (P : density_set) :=
  exists N, forall n, N <= n ->
    (P (density_a n) <-> P density_ainf) /\
    (P (density_b n) <-> P density_binf).
Definition density_open (P : density_set) :=
  (P density_ainf -> exists N, forall n, N <= n -> P (density_a n)) /\
  (P density_binf -> exists N, forall n, N <= n -> P (density_b n)).

(** * The modal operations on clopens

    At B_n and C_n, diamond tests whether both points belong to its
    argument. At the two limits it tests the pair of limits, and at E
    it looks for any finite pair. Box tests whether the argument contains
    every point. These operations preserve clopens, and applying diamond
    twice gives the same set as applying it once, which proves density. *)

Definition density_diamond (P : density_set) : density_set :=
  fun x => match x with
  | density_root => exists n, P (density_a n) /\ P (density_b n)
  | density_a n | density_b n => P (density_a n) /\ P (density_b n)
  | density_ainf | density_binf => P density_ainf /\ P density_binf
  end.
Definition density_box (P : density_set) : density_set := fun _ => forall x, P x.

Lemma density_clopen_open P : density_clopen P -> density_open P.
Proof.
  intros [N H]. split; intro HP; exists N; intros n Hn.
  - apply (proj2 (proj1 (H n Hn))), HP.
  - apply (proj2 (proj2 (H n Hn))), HP.
Qed.

Lemma density_clopen_top : density_clopen (fun _ => True).
Proof. exists 0. intros n H. tauto. Qed.
Lemma density_clopen_bottom : density_clopen (fun _ => False).
Proof. exists 0. intros n H. tauto. Qed.
Lemma density_clopen_complement P :
  density_clopen P -> density_clopen (fun x => ~ P x).
Proof. intros [N H]. exists N. intros n Hn. specialize (H n Hn). tauto. Qed.
Lemma density_clopen_intersection P Q : density_clopen P -> density_clopen Q ->
  density_clopen (fun x => P x /\ Q x).
Proof.
  intros [N HN] [M HM]. exists (Nat.max N M). intros n Hn.
  specialize (HN n (ltac:(lia))). specialize (HM n (ltac:(lia))). tauto.
Qed.
Lemma density_clopen_union P Q : density_clopen P -> density_clopen Q ->
  density_clopen (fun x => P x \/ Q x).
Proof.
  intros [N HN] [M HM]. exists (Nat.max N M). intros n Hn.
  specialize (HN n (ltac:(lia))). specialize (HM n (ltac:(lia))). tauto.
Qed.
Lemma density_clopen_implication P Q : density_clopen P -> density_clopen Q ->
  density_clopen (fun x => P x -> Q x).
Proof.
  intros [N HN] [M HM]. exists (Nat.max N M). intros n Hn.
  specialize (HN n (ltac:(lia))). specialize (HM n (ltac:(lia))). tauto.
Qed.

Lemma density_diamond_clopen P : density_clopen P -> density_clopen (density_diamond P).
Proof.
  intros [N H]. exists N. intros n Hn. specialize (H n Hn). cbn. tauto.
Qed.
Lemma density_box_clopen P : density_clopen (density_box P).
Proof. exists 0. intros n Hn. unfold density_box. tauto. Qed.
Lemma density_diamond_monotone P Q : density_subset P Q ->
  density_subset (density_diamond P) (density_diamond Q).
Proof.
  intros H x. destruct x; cbn; intros HP.
  - destruct HP as [n [HA HB]]. exists n. split; apply H; assumption.
  - destruct HP as [HA HB]. split; apply H; assumption.
  - destruct HP as [HA HB]. split; apply H; assumption.
  - destruct HP as [HA HB]. split; apply H; assumption.
  - destruct HP as [HA HB]. split; apply H; assumption.
Qed.
Lemma density_diamond_bottom x : ~ density_diamond (fun _ => False) x.
Proof. destruct x; cbn; firstorder. Qed.
Lemma density_diamond_top x : density_diamond (fun _ => True) x.
Proof. destruct x; cbn; try tauto. exists 0. tauto. Qed.

Theorem density_diamond_idempotent P x :
  density_diamond (density_diamond P) x <-> density_diamond P x.
Proof.
  destruct x; cbn; try tauto. split.
  - intros [n [H _]]. exists n. exact H.
  - intros [n H]. exists n. auto.
Qed.

Theorem density_clopen_validates_density P x :
  density_clopen P -> density_diamond P x -> density_diamond (density_diamond P) x.
Proof. intros _ H. apply density_diamond_idempotent, H. Qed.

Lemma density_K_box P Q x :
  density_box (fun y => P y -> Q y) x ->
  density_box P x -> density_box Q x.
Proof. unfold density_box. intros H HP y. apply H, HP. Qed.
Lemma density_K_diamond P Q x :
  density_box (fun y => P y -> Q y) x ->
  density_diamond P x -> density_diamond Q x.
Proof. intro H. apply density_diamond_monotone. exact H. Qed.

(** * The π-extension of diamond

    To test diamond on an arbitrary set P, consider each open superset O
    of P. Some clopen subset of O must have the given point in its
    diamond. Monotonicity shows that this agrees with the original
    operation whenever P itself is clopen. *)

Definition density_pi (P : density_set) : density_set :=
  fun x => forall O, density_open O -> density_subset P O ->
    exists C, density_clopen C /\ density_subset C O /\ density_diamond C x.

Lemma density_pi_extends_clopen P : density_clopen P ->
  forall x, density_pi P x <-> density_diamond P x.
Proof.
  intros HP x. split.
  - intro H. destruct (H P (density_clopen_open P HP) (fun x H => H))
      as [C [HC [HCP HD]]].
    exact (density_diamond_monotone C P HCP x HD).
  - intros HD O HO HPO. exists P. auto.
Qed.

(** * The first diamond of the countervaluation

    Give the atom the value consisting of the limit B∞ and all finite
    points C_n. Each open superset then contains a pair B_n, C_n, so
    the π-extension holds at E. At every other point an open superset
    can omit one member of the pair tested there. *)

Definition density_pair (n : nat) : density_set :=
  fun x => x = density_a n \/ x = density_b n.
Lemma density_pair_clopen n : density_clopen (density_pair n).
Proof.
  exists (S n). intros m Hm. unfold density_pair. split; split; intro H;
  destruct H as [H | H]; inversion H; lia.
Qed.

Definition density_countervaluation : density_set :=
  fun x => x = density_ainf \/ exists n, x = density_b n.

Lemma density_pi_countervaluation_root : density_pi density_countervaluation density_root.
Proof.
  intros O [HOa HOb] Hsub.
  destruct (HOa (Hsub density_ainf (or_introl eq_refl))) as [N HN].
  exists (density_pair N). split; [apply density_pair_clopen |]. split.
  - intros x [-> | ->].
    + apply HN. lia.
    + apply Hsub. right. exists N. reflexivity.
  - exists N. split; [left | right]; reflexivity.
Qed.

Definition density_without_a n : density_set := fun x => x <> density_a n.
Lemma density_without_a_open n : density_open (density_without_a n).
Proof.
  split; intros H; exists (S n); intros m Hm; unfold density_without_a;
  intro Heq; inversion Heq; lia.
Qed.
Lemma density_countervaluation_without_a n :
  density_subset density_countervaluation (density_without_a n).
Proof.
  intros x [-> | [m ->]]; unfold density_without_a; discriminate.
Qed.
Lemma density_pi_countervaluation_a n : ~ density_pi density_countervaluation (density_a n).
Proof.
  intro H. destruct (H (density_without_a n) (density_without_a_open n)
    (density_countervaluation_without_a n)) as [C [HC [Hsub [HA HB]]]].
  exact (Hsub (density_a n) HA eq_refl).
Qed.
Lemma density_pi_countervaluation_b n : ~ density_pi density_countervaluation (density_b n).
Proof.
  intro H. destruct (H (density_without_a n) (density_without_a_open n)
    (density_countervaluation_without_a n)) as [C [HC [Hsub [HA HB]]]].
  exact (Hsub (density_a n) HA eq_refl).
Qed.

Definition density_without_binf : density_set := fun x => x <> density_binf.
Lemma density_without_binf_open : density_open density_without_binf.
Proof.
  split; intro H; exists 0; intros n Hn; unfold density_without_binf; discriminate.
Qed.
Lemma density_countervaluation_without_binf :
  density_subset density_countervaluation density_without_binf.
Proof. intros x [-> | [n ->]]; unfold density_without_binf; discriminate. Qed.
Lemma density_pi_countervaluation_ainf : ~ density_pi density_countervaluation density_ainf.
Proof.
  intro H. destruct (H density_without_binf density_without_binf_open
    density_countervaluation_without_binf) as [C [HC [Hsub [HA HB]]]].
  exact (Hsub density_binf HB eq_refl).
Qed.
Lemma density_pi_countervaluation_binf : ~ density_pi density_countervaluation density_binf.
Proof.
  intro H. destruct (H density_without_binf density_without_binf_open
    density_countervaluation_without_binf) as [C [HC [Hsub [HA HB]]]].
  exact (Hsub density_binf HB eq_refl).
Qed.

Theorem density_pi_countervaluation_exact x :
  density_pi density_countervaluation x <-> x = density_root.
Proof.
  destruct x; split; intro H; try reflexivity; try discriminate.
  - apply density_pi_countervaluation_root.
  - exfalso. exact (density_pi_countervaluation_a n H).
  - exfalso. exact (density_pi_countervaluation_ainf H).
  - exfalso. exact (density_pi_countervaluation_b n H).
  - exfalso. exact (density_pi_countervaluation_binf H).
Qed.

(** * The second diamond and failure of density

    The first diamond gives the singleton containing E. This singleton
    is open, and none of its clopen subsets contains a pair. Its diamond
    under the π-extension is therefore empty. The same choice of
    points will later give a countervaluation on the ep-theory canonical
    frame in [Diamond_density_noncanonicity]. *)

Definition density_root_set : density_set := fun x => x = density_root.
Lemma density_root_set_open : density_open density_root_set.
Proof. split; intro H; discriminate. Qed.

Lemma density_diamond_under_root C : density_subset C density_root_set ->
  forall x, ~ density_diamond C x.
Proof.
  intros Hsub x. destruct x; cbn; intro H.
  - destruct H as [n [HA HB]]. pose proof (Hsub (density_a n) HA). discriminate.
  - destruct H as [HA HB]. pose proof (Hsub (density_a n) HA). discriminate.
  - destruct H as [HA HB]. pose proof (Hsub density_ainf HA). discriminate.
  - destruct H as [HA HB]. pose proof (Hsub (density_a n) HA). discriminate.
  - destruct H as [HA HB]. pose proof (Hsub density_ainf HA). discriminate.
Qed.

Theorem density_pi_countervaluation_twice_empty x :
  ~ density_pi (density_pi density_countervaluation) x.
Proof.
  intro H. destruct (H density_root_set density_root_set_open
    (fun x Hx => proj1 (density_pi_countervaluation_exact x) Hx))
    as [C [HC [Hsub HD]]].
  exact (density_diamond_under_root C Hsub x HD).
Qed.

Theorem density_pi_fails_density :
  density_pi density_countervaluation density_root /\
  ~ density_pi (density_pi density_countervaluation) density_root.
Proof.
  split; [apply density_pi_countervaluation_root | apply density_pi_countervaluation_twice_empty].
Qed.

Print Assumptions density_clopen_validates_density.
Print Assumptions density_pi_extends_clopen.
Print Assumptions density_pi_fails_density.
