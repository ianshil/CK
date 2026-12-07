(** * Strong completeness with no final diamond

    This file specialises the shared results to [ell = 0]. The exploding
    alternative of the geometric condition says that the [k]-step target
    is the exploding world. In the game alternative, each terminal witness
    must end at that target itself. *)

From Kripke Require Import kripke_sem.
From Complepth Require Import general_epth_completeness.
From Complepth Require Export Scott_Lemmon_34_up_to_one_diamond_completeness.

Definition Scott_Lemmon_34_axioms m n k := Scott_Lemmon_axioms m n k 0.
Definition Scott_Lemmon_34H_prv m n k := Scott_LemmonH_prv m n k 0.
Definition Scott_Lemmon_34_epth_frames m n k := Scott_Lemmon_epth_frames m n k 0.
Definition Scott_Lemmon_34_validating_frames m n k :=
  Scott_Lemmon_validating_frames m n k 0.

Lemma CF_Scott_Lemmon_34_epth m n k :
  Scott_Lemmon_34_epth_frames m n k (CF (Scott_Lemmon_34_axioms m n k)).
Proof. apply CF_Scott_Lemmon_epth. left. reflexivity. Qed.

Lemma CF_Scott_Lemmon_34_validating m n k :
  Scott_Lemmon_34_validating_frames m n k (CF (Scott_Lemmon_34_axioms m n k)).
Proof. apply CF_Scott_Lemmon_validating. left. reflexivity. Qed.

(** ** Consequence on the geometric frame class

    For any context, derivability coincides with local consequence on
    backward-confluent frames satisfying the zero-final-diamond condition. *)

Theorem Scott_Lemmon_34_Soundness m n k : forall Gamma φ,
  Scott_Lemmon_34H_prv m n k Gamma φ ->
  loc_conseq (Scott_Lemmon_34_epth_frames m n k) Gamma φ.
Proof. apply Scott_Lemmon_Soundness. left. reflexivity. Qed.

Theorem Scott_Lemmon_34_Strong_Completeness m n k : forall Gamma φ,
  loc_conseq (Scott_Lemmon_34_epth_frames m n k) Gamma φ ->
  Scott_Lemmon_34H_prv m n k Gamma φ.
Proof. apply Scott_Lemmon_Strong_Completeness. left. reflexivity. Qed.

Theorem Scott_Lemmon_34_Sound_Complete m n k : forall Gamma φ,
  Scott_Lemmon_34H_prv m n k Gamma φ <->
  loc_conseq (Scott_Lemmon_34_epth_frames m n k) Gamma φ.
Proof. apply Scott_Lemmon_Sound_Complete. left. reflexivity. Qed.

(** ** Consequence on all frames validating the scheme

    The same derivability relation is also complete for the class defined
    by validity of every three-quarter Scott--Lemmon instance. *)

Theorem Scott_Lemmon_34_validating_Soundness m n k : forall Gamma φ,
  Scott_Lemmon_34H_prv m n k Gamma φ ->
  loc_conseq (Scott_Lemmon_34_validating_frames m n k) Gamma φ.
Proof. apply Scott_Lemmon_validating_Soundness. Qed.

Theorem Scott_Lemmon_34_validating_Strong_Completeness m n k : forall Gamma φ,
  loc_conseq (Scott_Lemmon_34_validating_frames m n k) Gamma φ ->
  Scott_Lemmon_34H_prv m n k Gamma φ.
Proof. apply Scott_Lemmon_validating_Strong_Completeness. left. reflexivity. Qed.

Theorem Scott_Lemmon_34_validating_Sound_Complete m n k : forall Gamma φ,
  Scott_Lemmon_34H_prv m n k Gamma φ <->
  loc_conseq (Scott_Lemmon_34_validating_frames m n k) Gamma φ.
Proof. apply Scott_Lemmon_validating_Sound_Complete. left. reflexivity. Qed.

Print Assumptions CF_Scott_Lemmon_34_epth.
Print Assumptions Scott_Lemmon_34_Sound_Complete.
Print Assumptions Scott_Lemmon_34_validating_Sound_Complete.
