(** * A two-element example of the segment representation

    On the two-element Boolean algebra, take both modal operations to
    be the identity. Its segment general frame is descriptive, and its
    underlying Kripke frame refutes [□ □ ⊥]. The counterexample uses a
    concrete nonexploding segment with a modal loop. *)

From Stdlib Require Import Bool.Bool.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra prime_filters.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Algebra.Representation Require Import algebra_segments segment_descriptive
  segment_compactness.

(** ** The algebra and its reflexive segment

    The proper prime filter contains just [true]. Taking it as the head
    and as the only member of the tail gives a segment that is its own
    modal successor. *)

Definition identity_bool_algebra : ck_algebra.
Proof.
  refine {| alg_carrier := bool;
    alg_le := fun x y => x = true -> y = true;
    alg_top := true; alg_bot := false;
    alg_meet := andb; alg_join := orb;
    alg_imp := fun x y => orb (negb x) y;
    alg_box := fun x => x; alg_diamond := fun x => x |}.
  - auto.
  - auto.
  - intros [] []; cbn; intuition discriminate.
  - intros x H. discriminate.
  - auto.
  - intros [] []; cbn; intuition discriminate.
  - intros [] []; cbn; intuition discriminate.
  - intros [] [] []; cbn; intuition discriminate.
  - intros [] []; cbn; intuition discriminate.
  - intros [] []; cbn; intuition discriminate.
  - intros [] [] []; cbn; intuition discriminate.
  - intros [] [] []; cbn; intuition discriminate.
  - reflexivity.
  - reflexivity.
  - intros [] []; cbn; intuition discriminate.
  - intros [] []; cbn; intuition discriminate.
Defined.

Definition boolean_proper_filter : prime_filter identity_bool_algebra.
Proof.
  refine (@Build_prime_filter identity_bool_algebra (fun b => b = true) _ _ _ _).
  - reflexivity.
  - intros x y Hxy Hx. apply Hxy. exact Hx.
  - intros [] []; cbn; intuition discriminate.
  - intros [] []; cbn; intuition discriminate.
Defined.

Definition boolean_reflexive_segment : alg_segment identity_bool_algebra.
Proof.
  refine {| seg_head := boolean_proper_filter;
    seg_tail := fun p => p = boolean_proper_filter |}.
  - intros a Ha p Hp. subst p. exact Ha.
  - intros a Ha. exists boolean_proper_filter. split; [reflexivity | exact Ha].
Defined.

(** ** Descriptiveness and failure of double-boxed bottom

    Descriptiveness follows from the representation theorem for all
    CK-algebras. At the reflexive segment we can follow the modal loop
    twice and reach the same world. Its head omits [false], so bottom
    fails there. *)

Example identity_boolean_segment_descriptive :
  descriptive (segment_general_frame identity_bool_algebra).
Proof.
  apply algebra_segment_descriptive.
Qed.

Example identity_boolean_not_box_box_bottom :
  ~ fvalid (segment_frame identity_bool_algebra) (□ □ ⊥).
Proof.
  intro Hvalid.
  set (M := general_model (fun _ => theta_admissible (@alg_top identity_bool_algebra))).
  pose proof (Hvalid M eq_refl boolean_reflexive_segment
    boolean_reflexive_segment (fun a Ha => Ha)
    boolean_reflexive_segment eq_refl
    boolean_reflexive_segment (fun a Ha => Ha)
    boolean_reflexive_segment eq_refl) as Hexpl.
  change (boolean_reflexive_segment = exploding_segment identity_bool_algebra) in Hexpl.
  pose proof (proj2 (theta_bot boolean_reflexive_segment) Hexpl) as Hbot.
  discriminate Hbot.
Qed.
