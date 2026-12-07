From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Sahlqvist_prelims Require Import semi_descriptive closed_valuations
  sahlqvist_syntax sahlqvist_semantics minimum_valuation minimum_closed.

(** * From general-frame validity to validity on the underlying frame

    Fix a world and a branch of the antecedent. Its minimum valuation is
    closed, and every admissible valuation above it forces the antecedent
    there. General validity gives the consequent under each of these
    valuations. By continuity of positive formulas it holds under the
    minimum valuation too, as required by the branch test. *)

Theorem semi_descriptive_dagger_sahlqvist {F : frame} (G : general_frame F)
    (Hsemi : semi_descriptive_dagger G) (φ : form) :
  sahlqvist φ -> general_valid G φ -> fvalid F φ.
Proof.
  intros [a [ψ [-> Hpositive]]] Hvalid.
  apply (proj2 (sahlqvist_fvalid_minimum F a ψ Hpositive)).
  intros w b Hin.
  apply (proj2 (positive_closed_continuity_dagger G Hsemi
    (minimum_valuation F w b) (minimum_valuation_closed_dagger G Hsemi w b)
    ψ Hpositive w)).
  intros U [Hle HU].
  assert (Hantecedent : forces (vmodel U) w (antecedent_form a)).
  { eapply positive_monotone.
    - apply positive_antecedent_form.
    - exact Hle.
    - apply minimum_branch_satisfies_antecedent. exact Hin. }
  pose proof (Hvalid (valuation_as_general G U HU) w) as Himp.
  apply (proj1 (valuation_as_general_truth G U HU
    (antecedent_form a → ψ) w)) in Himp.
  exact (Himp w (@ireach_refl F w) Hantecedent).
Qed.


(** The persistence theorem for frames satisfying D4′ follows from the
    version with D4†. *)
    
Theorem semi_descriptive_sahlqvist {F : frame} (G : general_frame F)
    (Hsemi : semi_descriptive G) (φ : form) :
  sahlqvist φ -> general_valid G φ -> fvalid F φ.
Proof. exact (semi_descriptive_dagger_sahlqvist G (semi_descriptive_to_dagger G Hsemi) φ). Qed.
