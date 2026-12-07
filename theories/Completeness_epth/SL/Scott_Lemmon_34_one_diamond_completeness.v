(** * Strong completeness with one final diamond

    This file specialises the shared results to [ell = 1], without assuming
    diamond distributivity. The exploding alternative of the geometric
    condition requires a modal step from the [k]-step target to the exploding
    world. In the game alternative, each terminal witness must end at a
    modal successor of that target. *)

From Kripke Require Import kripke_sem.
From Complepth Require Import general_epth_completeness.
From Complepth Require Export Scott_Lemmon_34_up_to_one_diamond_completeness.

Definition Scott_Lemmon_34_one_diamond_axioms m n k := Scott_Lemmon_axioms m n k 1.
Definition Scott_Lemmon_34_one_diamondH_prv m n k := Scott_LemmonH_prv m n k 1.
Definition Scott_Lemmon_34_one_diamond_epth_frames m n k :=
  Scott_Lemmon_epth_frames m n k 1.
Definition Scott_Lemmon_34_one_diamond_validating_frames m n k :=
  Scott_Lemmon_validating_frames m n k 1.

Lemma CF_Scott_Lemmon_34_one_diamond_epth m n k :
  Scott_Lemmon_34_one_diamond_epth_frames m n k
    (CF (Scott_Lemmon_34_one_diamond_axioms m n k)).
Proof. apply CF_Scott_Lemmon_epth. right. reflexivity. Qed.

Lemma CF_Scott_Lemmon_34_one_diamond_validating m n k :
  Scott_Lemmon_34_one_diamond_validating_frames m n k
    (CF (Scott_Lemmon_34_one_diamond_axioms m n k)).
Proof. apply CF_Scott_Lemmon_validating. right. reflexivity. Qed.

(** ** Consequence on the geometric frame class

    The canonical frame satisfies the one-final-diamond condition. This
    supplies the frame needed for strong completeness from arbitrary
    contexts on the backward-confluent frames satisfying that condition. *)

Theorem Scott_Lemmon_34_one_diamond_Soundness m n k : forall Gamma φ,
  Scott_Lemmon_34_one_diamondH_prv m n k Gamma φ ->
  loc_conseq (Scott_Lemmon_34_one_diamond_epth_frames m n k) Gamma φ.
Proof. apply Scott_Lemmon_Soundness. right. reflexivity. Qed.

Theorem Scott_Lemmon_34_one_diamond_Strong_Completeness m n k : forall Gamma φ,
  loc_conseq (Scott_Lemmon_34_one_diamond_epth_frames m n k) Gamma φ ->
  Scott_Lemmon_34_one_diamondH_prv m n k Gamma φ.
Proof. apply Scott_Lemmon_Strong_Completeness. right. reflexivity. Qed.

Theorem Scott_Lemmon_34_one_diamond_Sound_Complete m n k : forall Gamma φ,
  Scott_Lemmon_34_one_diamondH_prv m n k Gamma φ <->
  loc_conseq (Scott_Lemmon_34_one_diamond_epth_frames m n k) Gamma φ.
Proof. apply Scott_Lemmon_Sound_Complete. right. reflexivity. Qed.

(** ** Consequence on all frames validating the scheme

    Defining the class by validity of every one-final-diamond instance
    gives the same equivalence between derivability and local consequence. *)

Theorem Scott_Lemmon_34_one_diamond_validating_Soundness m n k : forall Gamma φ,
  Scott_Lemmon_34_one_diamondH_prv m n k Gamma φ ->
  loc_conseq (Scott_Lemmon_34_one_diamond_validating_frames m n k) Gamma φ.
Proof. apply Scott_Lemmon_validating_Soundness. Qed.

Theorem Scott_Lemmon_34_one_diamond_validating_Strong_Completeness m n k :
  forall Gamma φ,
  loc_conseq (Scott_Lemmon_34_one_diamond_validating_frames m n k) Gamma φ ->
  Scott_Lemmon_34_one_diamondH_prv m n k Gamma φ.
Proof. apply Scott_Lemmon_validating_Strong_Completeness. right. reflexivity. Qed.

Theorem Scott_Lemmon_34_one_diamond_validating_Sound_Complete m n k :
  forall Gamma φ,
  Scott_Lemmon_34_one_diamondH_prv m n k Gamma φ <->
  loc_conseq (Scott_Lemmon_34_one_diamond_validating_frames m n k) Gamma φ.
Proof. apply Scott_Lemmon_validating_Sound_Complete. right. reflexivity. Qed.

Print Assumptions CF_Scott_Lemmon_34_one_diamond_epth.
Print Assumptions Scott_Lemmon_34_one_diamond_Sound_Complete.
Print Assumptions Scott_Lemmon_34_one_diamond_validating_Sound_Complete.
