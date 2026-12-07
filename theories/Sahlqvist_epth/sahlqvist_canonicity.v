From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import sahlqvist_syntax sahlqvist_persistence.
From Complepth Require Import general_epth_completeness epth_canonicity.
From Sahlqvist_epth Require Import canonical_general.

(** * Canonicity of a single CK-Sahlqvist formula

    Fix any collection of schemes containing the formula. It is valid
    under every admissible valuation on the canonical general frame.
    Sahlqvist persistence transfers this validity to all valuations on
    the underlying EP-theory frame. *)

Theorem sahlqvist_canonical φ : sahlqvist φ -> canonical φ.
Proof.
  intros Hsahl Lambda Hφ.
  apply (semi_descriptive_dagger_sahlqvist
    (canonical_general_frame (epth_schema_axioms Lambda))
    (canonical_semi_descriptive_dagger (epth_schema_axioms Lambda)) φ).
  - exact Hsahl.
  - apply canonical_general_validates. exact Hφ.
Qed.

(** * Sets and families of schemes

    Apply the single-formula theorem to each member of a set. This gives
    joint canonicity and, in particular, validity of all the schemes on
    the canonical frame of their own extension. *)

Theorem sahlqvist_set_canonical Lambda :
  (forall φ, Lambda φ -> sahlqvist φ) -> canonical_set Lambda.
Proof.
  intros H φ Hφ. apply sahlqvist_canonical, H, Hφ.
Qed.

Corollary sahlqvist_family_canonical Lambda :
  (forall φ, Lambda φ -> sahlqvist φ) -> canonical_family Lambda.
Proof.
  intro H. apply canonical_set_family, sahlqvist_set_canonical, H.
Qed.

Corollary canonical_sahlqvist_validates Lambda :
  (forall φ, Lambda φ -> sahlqvist φ) ->
  epth_axiom_frames Lambda (CF (epth_schema_axioms Lambda)).
Proof.
  intro H. apply canonical_frame_validates, sahlqvist_set_canonical, H.
Qed.
