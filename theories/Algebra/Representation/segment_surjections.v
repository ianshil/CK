(** * Segment frames of surjective homomorphic images

    A surjective homomorphism from [A] to [B] induces an injective bounded
    morphism from the segment frame of [B] into that of [A]. We identify
    its range as a generated subframe and construct a bounded inverse
    on that range. This is the frame construction used for homomorphic
    images in the Goldblatt-Thomason argument. On admissible sets, inverse
    image along this morphism recovers the original algebra homomorphism. *)

From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra prime_filters.
From Algebra.General_frames Require Import general_frames frame_morphisms general_morphisms.
From Algebra.Frame_constructions Require Import generated_subframes.
From Algebra.Birkhoff Require Import equational_classes.
From Algebra.Representation Require Import algebra_segments prime_filter_morphisms.

(** ** Pulling back a segment

    For any algebra homomorphism, take the inverse image of the head and
    apply prime-filter pullback to each member of the tail. Preservation
    of box and diamond makes the result a segment. Boundedness of the
    resulting frame map requires further hypotheses. *)

Definition segment_pullback {A B : ck_algebra} (h : alg_hom A B)
    (s : alg_segment B) : alg_segment A.
Proof.
  refine {| seg_head := prime_filter_pullback h (seg_head s);
    seg_tail := fun p => exists q, seg_tail s q /\
      prime_filter_pullback h q = p |}.
  - intros a Ha p [q [Hq Hqp]]. subst p.
    change (pf_holds q (hom_map h a)).
    apply (seg_box s (hom_map h a)); [| exact Hq].
    change (pf_holds (seg_head s) (hom_map h (alg_box a))) in Ha.
    now rewrite hom_box in Ha.
  - intros a Ha.
    change (pf_holds (seg_head s) (hom_map h (alg_diamond a))) in Ha.
    rewrite hom_diamond in Ha.
    destruct (seg_diamond s (hom_map h a) Ha) as [q [Hq Hqa]].
    exists (prime_filter_pullback h q). split.
    + exists q. auto.
    + exact Hqa.
Defined.

(** ** A generated subframe of the source algebra's segment frame

    The head of a pulled-back segment contains every element sent to top.
    This property persists under intuitionistic extension and modal steps,
    and the exploding segment satisfies it. *)

Definition segment_kernel {A B : ck_algebra} (h : alg_hom A B)
    (s : alg_segment A) : Prop := pf_contains_kernel h (seg_head s).

Lemma segment_pullback_kernel {A B : ck_algebra} (h : alg_hom A B)
    (s : alg_segment B) : segment_kernel h (segment_pullback h s).
Proof. apply prime_filter_pullback_kernel. Qed.

(** The box condition propagates the top kernel from the head to every
    member of the tail.  This is what makes the quotient case work with
    the existing arbitrary-tail construction. *)

Lemma segment_tail_kernel {A B : ck_algebra} (h : alg_hom A B)
    (s : alg_segment A) : segment_kernel h s ->
    forall p, seg_tail s p -> pf_contains_kernel h p.
Proof.
  intros Hs p Hp a Ha. apply (seg_box s a); [| exact Hp].
  apply Hs, hom_top_kernel_box. exact Ha.
Qed.

Theorem segment_kernel_generated {A B : ck_algebra} (h : alg_hom A B) :
  generated_subset (segment_frame A) (segment_kernel h).
Proof.
  split; [intros a Ha; exact I |]. split.
  - intros s t Hs Hst a Ha. apply Hst, Hs. exact Ha.
  - intros s t Hs Hst. exact (segment_tail_kernel h s Hs (seg_head t) Hst).
Qed.

Section Surjective.
  Context {A B : ck_algebra} (h : alg_hom A B)
    (Hsur : alg_hom_surjective h).

  (** ** Lifting segments along a surjective homomorphism

      For a segment whose head contains the top kernel, lift its head
      using the prime-filter correspondence. Its new tail consists of
      precisely those filters on [B] whose pullbacks lie in the given
      tail. Pulling this segment back recovers the original, identifying
      the image of [segment_pullback]. *)

  Definition surjective_segment_lift (s : alg_segment A)
      (Hs : segment_kernel h s) : alg_segment B.
  Proof.
    refine {| seg_head := surjective_pf_lift h Hsur (seg_head s) Hs;
      seg_tail := fun q => seg_tail s (prime_filter_pullback h q) |}.
    - intros b Hb q Hq. destruct (Hsur b) as [a Ha]. subst b.
      change (pf_holds (prime_filter_pullback h q) a).
      apply (seg_box s a); [| exact Hq].
      apply (proj1 (surjective_pf_lift_image_holds h Hsur (seg_head s) Hs (alg_box a))).
      now rewrite hom_box.
    - intros b Hb. destruct (Hsur b) as [a Ha]. subst b.
      assert (Hda : pf_holds (seg_head s) (alg_diamond a)).
      { apply (proj1 (surjective_pf_lift_image_holds h Hsur (seg_head s) Hs (alg_diamond a))).
        now rewrite hom_diamond. }
      destruct (seg_diamond s a Hda) as [p [Hp Hpa]].
      pose (Hpk := segment_tail_kernel h s Hs p Hp).
      exists (surjective_pf_lift h Hsur p Hpk). split.
      + rewrite surjective_pf_lift_pullback. exact Hp.
      + apply (proj2 (surjective_pf_lift_image_holds h Hsur p Hpk a)). exact Hpa.
  Defined.

  Lemma surjective_segment_lift_pullback (s : alg_segment A)
      (Hs : segment_kernel h s) :
    segment_pullback h (surjective_segment_lift s Hs) = s.
  Proof.
    apply segment_extensionality.
    - apply surjective_pf_lift_pullback.
    - intro p. change ((exists q, seg_tail s (prime_filter_pullback h q) /\
        prime_filter_pullback h q = p) <-> seg_tail s p). split.
      + intros [q [Hq Hqp]]. now subst p.
      + intro Hp.
        pose (Hpk := segment_tail_kernel h s Hs p Hp).
        exists (surjective_pf_lift h Hsur p Hpk).
        rewrite surjective_pf_lift_pullback. auto.
  Qed.

  Theorem segment_pullback_image (s : alg_segment A) :
    (exists t, segment_pullback h t = s) <-> segment_kernel h s.
  Proof.
    split.
    - intros [t Ht]. subst s. apply segment_pullback_kernel.
    - intro Hs. exists (surjective_segment_lift s Hs).
      apply surjective_segment_lift_pullback.
  Qed.

  Lemma segment_pullback_injective (s t : alg_segment B) :
    segment_pullback h s = segment_pullback h t -> s = t.
  Proof.
    intro H. apply segment_extensionality.
    - apply (prime_filter_pullback_surjective_injective h Hsur).
      exact (f_equal seg_head H).
    - intro q.
      assert (Htail : seg_tail (segment_pullback h s) (prime_filter_pullback h q) <->
          seg_tail (segment_pullback h t) (prime_filter_pullback h q))
        by (rewrite H; reflexivity).
      split; intro Hq.
      + destruct (proj1 Htail (ex_intro _ q (conj Hq eq_refl))) as [r [Hr Hrq]].
        apply (prime_filter_pullback_surjective_injective h Hsur) in Hrq.
        now subst r.
      + destruct (proj2 Htail (ex_intro _ q (conj Hq eq_refl))) as [r [Hr Hrq]].
        apply (prime_filter_pullback_surjective_injective h Hsur) in Hrq.
        now subst r.
  Qed.

  (** ** The bounded morphism into the segment frame of [A]

      Pullback preserves and reflects both relations between segments
      of [B]. For the back conditions, a successor of an image world
      belongs to the generated subframe, so the lift constructed above
      supplies a preimage for it. *)

  Lemma segment_pullback_order (s t : alg_segment B) :
    segment_le (segment_pullback h s) (segment_pullback h t) <-> segment_le s t.
  Proof.
    split.
    - intros Hst b Hb. destruct (Hsur b) as [a Ha]. subst b. exact (Hst a Hb).
    - intros Hst a Ha. exact (Hst (hom_map h a) Ha).
  Qed.

  Lemma segment_pullback_modal (s t : alg_segment B) :
    segment_rel (segment_pullback h s) (segment_pullback h t) <-> segment_rel s t.
  Proof.
    split.
    - intros [q [Hq Hqt]].
      apply (prime_filter_pullback_surjective_injective h Hsur) in Hqt.
      now subst q.
    - intro Hst. exists (seg_head t). auto.
  Qed.

  Lemma segment_pullback_expl :
    segment_pullback h (exploding_segment B) = exploding_segment A.
  Proof. apply segment_improper_expl, prime_filter_pullback_improper. Qed.

  Definition surjective_segment_bm : bounded_morphism (segment_frame B) (segment_frame A).
  Proof.
    refine (@Build_bounded_morphism (segment_frame B) (segment_frame A)
      (segment_pullback h) _ _ _ _ _).
    - intro s. split.
      + intro Hs. change (s = exploding_segment B).
        apply segment_pullback_injective. rewrite segment_pullback_expl. exact Hs.
      + intro Hs. subst s. apply segment_pullback_expl.
    - intros s t Hst. apply (proj2 (segment_pullback_order s t)). exact Hst.
    - intros s t Hst.
      assert (Ht : segment_kernel h t).
      { exact (proj1 (proj2 (segment_kernel_generated h)) _ _
          (segment_pullback_kernel h s) Hst). }
      exists (surjective_segment_lift t Ht). split.
      + apply (proj1 (segment_pullback_order s _)).
        rewrite surjective_segment_lift_pullback. exact Hst.
      + apply surjective_segment_lift_pullback.
    - intros s t Hst. apply (proj2 (segment_pullback_modal s t)). exact Hst.
    - intros s t Hst.
      assert (Ht : segment_kernel h t).
      { exact (proj2 (proj2 (segment_kernel_generated h)) _ _
          (segment_pullback_kernel h s) Hst). }
      exists (surjective_segment_lift t Ht). split.
      + apply (proj1 (segment_pullback_modal s _)).
        rewrite surjective_segment_lift_pullback. exact Hst.
      + apply surjective_segment_lift_pullback.
  Defined.

  Theorem surjective_segment_bm_injective : bm_injective surjective_segment_bm.
  Proof. exact segment_pullback_injective. Qed.

  (** ** Inverse maps on the range

      Restrict the target of the bounded morphism to the generated
      subframe defined by [segment_kernel]. The segment lift supplies
      a bounded morphism in the reverse direction. Their inverse laws
      identify this concrete subframe with the segment frame of [B]. *)

  Definition segment_kernel_frame : frame :=
    generated_subframe (segment_frame A) (segment_kernel h) (segment_kernel_generated h).

  Definition surjective_segment_to_range :
      bounded_morphism (segment_frame B) segment_kernel_frame.
  Proof.
    refine (@Build_bounded_morphism (segment_frame B) segment_kernel_frame
      (fun s => exist _ (segment_pullback h s) (segment_pullback_kernel h s))
      _ _ _ _ _).
    - intro s. split.
      + intro Hs. apply (proj1 (bm_expl surjective_segment_bm s)).
        exact (f_equal (@proj1_sig _ _) Hs).
      + intro Hs. subst s. apply subframe_node_ext. apply segment_pullback_expl.
    - intros s t Hst. exact (bm_order_forth surjective_segment_bm s t Hst).
    - intros s t Hst.
      destruct (bm_order_back surjective_segment_bm s (proj1_sig t) Hst)
        as [u [Hsu Hu]].
      exists u. split; [exact Hsu | apply subframe_node_ext; exact Hu].
    - intros s t Hst. exact (bm_modal_forth surjective_segment_bm s t Hst).
    - intros s t Hst.
      destruct (bm_modal_back surjective_segment_bm s (proj1_sig t) Hst)
        as [u [Hsu Hu]].
      exists u. split; [exact Hsu | apply subframe_node_ext; exact Hu].
  Defined.

  Lemma surjective_segment_to_range_injective : bm_injective surjective_segment_to_range.
  Proof.
    intros s t Hst. apply segment_pullback_injective.
    exact (f_equal (@proj1_sig _ _) Hst).
  Qed.

  Definition segment_kernel_lift (s : @nodes segment_kernel_frame) : alg_segment B :=
    surjective_segment_lift (proj1_sig s) (proj2_sig s).

  Lemma segment_kernel_lift_right_inverse (s : @nodes segment_kernel_frame) :
    bm_map surjective_segment_to_range (segment_kernel_lift s) = s.
  Proof. apply subframe_node_ext, surjective_segment_lift_pullback. Qed.

  Lemma segment_kernel_lift_left_inverse (s : alg_segment B) :
    segment_kernel_lift (bm_map surjective_segment_to_range s) = s.
  Proof.
    apply surjective_segment_to_range_injective, segment_kernel_lift_right_inverse.
  Qed.

  Theorem surjective_segment_to_range_surjective : bm_surjective surjective_segment_to_range.
  Proof. intro s. exists (segment_kernel_lift s). apply segment_kernel_lift_right_inverse. Qed.

  Definition surjective_segment_from_range :
      bounded_morphism segment_kernel_frame (segment_frame B).
  Proof.
    refine (@Build_bounded_morphism segment_kernel_frame (segment_frame B)
      segment_kernel_lift _ _ _ _ _).
    - intro s. split.
      + intro Hs. rewrite <- (segment_kernel_lift_right_inverse s), Hs.
        apply bm_expl_forth.
      + intro Hs. apply surjective_segment_to_range_injective.
        rewrite segment_kernel_lift_right_inverse, bm_expl_forth. exact Hs.
    - intros s t Hst.
      apply (bm_order_reflect surjective_segment_to_range
        surjective_segment_to_range_injective).
      rewrite !segment_kernel_lift_right_inverse. exact Hst.
    - intros s t Hst. exists (bm_map surjective_segment_to_range t). split.
      + rewrite <- (segment_kernel_lift_right_inverse s).
        apply bm_order_forth. exact Hst.
      + apply segment_kernel_lift_left_inverse.
    - intros s t Hst.
      apply (bm_modal_reflect surjective_segment_to_range
        surjective_segment_to_range_injective).
      rewrite !segment_kernel_lift_right_inverse. exact Hst.
    - intros s t Hst. exists (bm_map surjective_segment_to_range t). split.
      + rewrite <- (segment_kernel_lift_right_inverse s).
        apply bm_modal_forth. exact Hst.
      + apply segment_kernel_lift_left_inverse.
  Defined.

  Theorem surjective_segment_from_range_surjective : bm_surjective surjective_segment_from_range.
  Proof.
    intro s. exists (bm_map surjective_segment_to_range s).
    apply segment_kernel_lift_left_inverse.
  Qed.

  (** The injective bounded morphism transfers validity from the frame
      of [A] to that of [B] for all ordinary Kripke valuations. *)

  Theorem surjective_segment_validity (φ : form) :
    fvalid (segment_frame A) φ -> fvalid (segment_frame B) φ.
  Proof.
    apply (bm_injective_reflects_validity surjective_segment_bm
      surjective_segment_bm_injective).
  Qed.
End Surjective.

(** ** The induced map on admissible sets

    For any homomorphism [h] from [A] to [B], the inverse image of
    [theta a] under [segment_pullback h] is [theta (hom_map h a)].
    For surjective [h], this makes the bounded morphism a general bounded
    morphism and identifies its action on admissible sets with [h]. *)

Lemma segment_pullback_theta {A B : ck_algebra} (h : alg_hom A B)
    (a : alg_carrier A) (s : alg_segment B) :
  theta a (segment_pullback h s) <-> theta (hom_map h a) s.
Proof. reflexivity. Qed.

Section AdmissibleSets.
  Context {A B : ck_algebra} (h : alg_hom A B)
    (Hsur : alg_hom_surjective h).

  (** For a surjection, the segment map is already bounded. The identity
      above shows its inverse image maps admissible sets to admissible
      sets, the extra condition for a general bounded morphism. *)

  Definition surjective_segment_gbm :
      general_bounded_morphism (segment_general_frame B) (segment_general_frame A).
  Proof.
    refine {| gbm_bounded := surjective_segment_bm h Hsur |}.
    intros U [a Ha]. exists (hom_map h a). intro s.
    change (U (segment_pullback h s) <-> theta (hom_map h a) s).
    rewrite Ha. apply segment_pullback_theta.
  Defined.

  Theorem surjective_segment_preimage_theta (a : alg_carrier A) :
    gbm_preimage surjective_segment_gbm (theta_admissible a) =
      theta_admissible (hom_map h a).
  Proof.
    apply admissible_set_ext. intro s. apply segment_pullback_theta.
  Qed.

  Theorem surjective_segment_theta_commutes (a : alg_carrier A) :
    hom_map (gbm_algebra_hom surjective_segment_gbm)
      (hom_map (theta_hom A) a) = hom_map (theta_hom B) (hom_map h a).
  Proof. apply surjective_segment_preimage_theta. Qed.

  (** *** Surjectivity on admissible sets

      Given an admissible set on the frame of [B], represent it by an
      element of [B] and lift that element along [h]. The set represented
      by the lift has the required inverse image. This argument uses only
      the representative and preimage for the single set in question. *)

  Theorem surjective_segment_preimage_surjective
      (U : admissible_set (segment_general_frame B)) :
    exists V, gbm_preimage surjective_segment_gbm V = U.
  Proof.
    destruct (theta_admissible_surjective U) as [b Hb].
    destruct (Hsur b) as [a Ha]. exists (theta_admissible a).
    rewrite surjective_segment_preimage_theta, Ha. exact Hb.
  Qed.

  Theorem surjective_segment_algebra_hom_surjective :
    alg_hom_surjective (gbm_algebra_hom surjective_segment_gbm).
  Proof. exact surjective_segment_preimage_surjective. Qed.
End AdmissibleSets.

Print Assumptions segment_kernel_generated.
Print Assumptions surjective_segment_bm.
Print Assumptions surjective_segment_bm_injective.
Print Assumptions segment_kernel_lift_left_inverse.
Print Assumptions segment_kernel_lift_right_inverse.
Print Assumptions surjective_segment_from_range.
Print Assumptions surjective_segment_validity.
Print Assumptions segment_pullback_theta.
Print Assumptions surjective_segment_gbm.
Print Assumptions surjective_segment_theta_commutes.
Print Assumptions surjective_segment_algebra_hom_surjective.
