From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.General_frames Require Import general_frames descriptive_frames pruning.
From Sahlqvist_prelims Require Import sahlqvist_syntax sahlqvist_persistence.

(** * Persistence through pruning

    Pruning preserves validity under admissible valuations and yields a
    semi-descriptive general frame. On that frame, Sahlqvist persistence
    extends validity to all valuations. The conclusion therefore concerns
    the underlying Kripke frame after pruning. *)

Theorem sahlqvist_pruning_persistence {F : frame} (G : general_frame F)
    (HD : descriptive G) (φ : form) :
  sahlqvist φ -> general_valid G φ -> fvalid (prune_frame G) φ.
Proof.
  intros Hsahl Hvalid.
  apply (semi_descriptive_sahlqvist (prune_general_frame G HD)
    (prune_semi_descriptive G HD) φ Hsahl).
  apply (proj1 (prune_validity G HD φ)). exact Hvalid.
Qed.
