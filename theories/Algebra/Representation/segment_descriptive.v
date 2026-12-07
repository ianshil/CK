(** * Descriptiveness of the segment general frame

    We verify D1, D2 and D4 directly on segments and combine them with
    compactness (D3) from [segment_compactness]. The resulting theorem
    [algebra_segment_descriptive] applies to every CK-algebra. *)

From Stdlib Require Import Classical_Prop.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra prime_filters.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Algebra.Representation Require Import algebra_segments segment_compactness.

(** ** Separation and saturation

    Two segments are in the same intuitionistic cluster exactly when they
    have the same head. If head inclusion fails, a single element of the
    first head separates the segments by an admissible set (D1). Modal
    reachability depends only on the target head, giving saturation of
    the successor set (D2). *)

Lemma segment_cluster_head {A : ck_algebra} (s t : alg_segment A) :
  @cluster (segment_frame A) s t <-> seg_head s = seg_head t.
Proof.
  split.
  - intros [Hst Hts]. apply pf_extensionality. intro a. split; auto.
  - intro H. split; intros a Ha; [rewrite <- H | rewrite H]; exact Ha.
Qed.

Theorem segment_D1 (A : ck_algebra) : condition_D1 (segment_general_frame A).
Proof.
  intros s t Hnot.
  assert (Hex : exists a, theta a s /\ ~ theta a t).
  { apply NNPP. intro Hnone. apply Hnot. intros a Ha.
    apply NNPP. intro Hna. apply Hnone. exists a. split; assumption. }
  destruct Hex as [a [Hs Ht]]. exists (theta a).
  split; [exists a; intro u; reflexivity | split; assumption].
Qed.

Theorem segment_D2 (A : ck_algebra) : condition_D2 (segment_frame A).
Proof.
  intros s t u Hst Htu.
  apply segment_cluster_head in Htu.
  change (seg_tail s (seg_head u)). rewrite <- Htu. exact Hst.
Qed.

(** ** Realising a prescribed successor set

    Given a compatible set [U], keep the head of [s] and use the heads
    of members of [U] as the new tail. Compatibility gives the box and
    diamond conditions. If [U] is saturated, recovering successor worlds
    from their heads recovers precisely [U]. *)

Definition prescribed_segment {A : ck_algebra} (s : alg_segment A)
    (U : alg_segment A -> Prop)
    (HU : compatible_tail (segment_general_frame A) s U) : alg_segment A.
Proof.
  refine {| seg_head := seg_head s;
    seg_tail := fun p => exists t, U t /\ seg_head t = p |}.
  - intros a Ha p [t [Ht Hhead]]. subst p.
    apply (proj1 HU (theta a)).
    + exists a. intro u. reflexivity.
    + apply theta_box. exact Ha.
    + exact Ht.
  - intros a Ha.
    destruct (proj2 HU (theta a) (ex_intro _ a (fun u => iff_refl _))
      (proj1 (theta_diamond a s) Ha)) as [t [Ht Hta]].
    exists (seg_head t). split; [exists t; split; [exact Ht | reflexivity] | exact Hta].
Defined.

Lemma prescribed_segment_tail {A : ck_algebra} (s : alg_segment A)
    (U : alg_segment A -> Prop)
    (HU : compatible_tail (segment_general_frame A) s U) :
  @saturated (segment_frame A) U ->
  forall t, segment_rel (prescribed_segment s U HU) t <-> U t.
Proof.
  intros Hsat t. split.
  - intros [u [Hu Hhead]]. eapply Hsat; [exact Hu |].
    apply segment_cluster_head. exact Hhead.
  - intro Ht. exists t. split; [exact Ht | reflexivity].
Qed.

(** D4 also asks for uniqueness in the cluster. The cluster fixes the
    head, and testing the successors on [trivial_segment p] determines
    membership of every prime filter [p] in the tail. *)

Theorem segment_D4 (A : ck_algebra) : condition_D4 (segment_general_frame A).
Proof.
  intros s U Hsat HU.
  exists (prescribed_segment s U HU). split.
  - split.
    + apply segment_cluster_head. reflexivity.
    + apply prescribed_segment_tail. exact Hsat.
  - intros t [Hst Htail]. apply segment_extensionality.
    + symmetry. apply segment_cluster_head, cluster_sym. exact Hst.
    + intro p.
      change (forall z, segment_rel t z <-> U z) in Htail.
      change (segment_rel (prescribed_segment s U HU) (trivial_segment p) <->
        segment_rel t (trivial_segment p)).
      rewrite (prescribed_segment_tail s U HU Hsat), Htail. reflexivity.
Qed.

Theorem algebra_segment_descriptive (A : ck_algebra) :
  descriptive (segment_general_frame A).
Proof.
  constructor; [apply segment_D1 | apply segment_D2 | apply segment_D3 | apply segment_D4].
Qed.
