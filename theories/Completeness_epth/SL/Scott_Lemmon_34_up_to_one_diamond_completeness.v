(** * Soundness and strong completeness up to one final diamond

    The two canonical frame constructions give a common completeness
    argument for [ell = 0] and [ell = 1], with arbitrary [m], [n], and [k].
    We consider both a geometric class of frames and the class of all
    frames validating the scheme. *)

From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax Scott_Lemmon_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_sem.
From Soundness Require Import general_soundness.
From Complepth Require Import general_epth_completeness epth_canonicity Scott_Lemmon_conditions
  Scott_Lemmon_34_epth_conditions Scott_Lemmon_34_one_diamond_frame.

(** ** The calculus and its two frame classes

    The calculus adds every formula instance of the scheme. The geometric
    class requires backward confluence and the Scott--Lemmon frame
    condition. The validating class is defined by validity of the added
    instances under every valuation. *)

Definition Scott_Lemmon_axioms (m n k ell : nat) (φ : form) : Prop :=
  exists A, φ = Scott_Lemmon m n k ell A.

Definition Scott_LemmonH_prv m n k ell :=
  extCKH_prv (Scott_Lemmon_axioms m n k ell).

Definition Scott_Lemmon_epth_frames (m n k ell : nat) (F : frame) : Prop :=
  backward_confluent F /\ Scott_Lemmon_frame_condition F m n k ell.

Definition Scott_Lemmon_validating_frames (m n k ell : nat) (F : frame) : Prop :=
  forall A, fvalid F (Scott_Lemmon m n k ell A).

Lemma Scott_Lemmon_axiom_instance m n k ell A :
  Scott_Lemmon_axioms m n k ell (Scott_Lemmon m n k ell A).
Proof. exists A. reflexivity. Qed.

Lemma Scott_Lemmon_axioms_subst_closed m n k ell φ :
  Scott_Lemmon_axioms m n k ell φ -> forall sigma,
  Scott_Lemmon_axioms m n k ell (subst sigma φ).
Proof.
  intros [A ->] sigma. rewrite Scott_Lemmon_subst.
  apply Scott_Lemmon_axiom_instance.
Qed.

Lemma Scott_Lemmon_axiom_theorem m n k ell A :
  Scott_LemmonH_prv m n k ell (Empty_set _) (Scott_Lemmon m n k ell A).
Proof. apply Ax. right. apply Scott_Lemmon_axiom_instance. Qed.

Lemma Scott_Lemmon_axioms_valid m n k ell :
  (ell = 0 \/ ell = 1) -> forall F,
  Scott_Lemmon_epth_frames m n k ell F -> forall φ,
  Scott_Lemmon_axioms m n k ell φ -> fvalid F φ.
Proof.
  intros Hell F [Hback Hcondition] φ [A ->].
  apply sufficient_Scott_Lemmon; assumption.
Qed.

(** ** Placing the canonical frame in both classes

    The two cases for [ell] use their respective canonical frame
    constructions. We can apply the results for scheme extensions because
    the calculus already contains every instance of the scheme. Semantic
    sufficiency then puts the same canonical frame in the validating class. *)

Lemma CF_Scott_Lemmon_epth m n k ell :
  (ell = 0 \/ ell = 1) ->
  Scott_Lemmon_epth_frames m n k ell (CF (Scott_Lemmon_axioms m n k ell)).
Proof.
  intro Hell. split; [apply CF_backward_confluent |].
  rewrite <- (extend_with_scheme_absorbed (Scott_Lemmon_axioms m n k ell)
    (Scott_Lemmon m n k ell) (Scott_Lemmon_axiom_instance m n k ell)).
  destruct Hell as [-> | ->].
  - apply CF_Scott_Lemmon_34_frame.
  - apply CF_Scott_Lemmon_34_one_diamond_frame.
Qed.

Lemma CF_Scott_Lemmon_validating m n k ell :
  (ell = 0 \/ ell = 1) ->
  Scott_Lemmon_validating_frames m n k ell
    (CF (Scott_Lemmon_axioms m n k ell)).
Proof.
  intros Hell A. eapply Scott_Lemmon_axioms_valid.
  - exact Hell.
  - apply CF_Scott_Lemmon_epth, Hell.
  - apply Scott_Lemmon_axiom_instance.
Qed.

(** ** Consequence over the geometric class

    Validity of the added axioms gives soundness. Membership of the
    canonical frame gives strong completeness for arbitrary contexts. *)

Theorem Scott_Lemmon_Soundness m n k ell :
  (ell = 0 \/ ell = 1) -> forall Gamma φ,
  Scott_LemmonH_prv m n k ell Gamma φ ->
  loc_conseq (Scott_Lemmon_epth_frames m n k ell) Gamma φ.
Proof. intro Hell. apply Soundness, Scott_Lemmon_axioms_valid, Hell. Qed.

Theorem Scott_Lemmon_Strong_Completeness m n k ell :
  (ell = 0 \/ ell = 1) -> forall Gamma φ,
  loc_conseq (Scott_Lemmon_epth_frames m n k ell) Gamma φ ->
  Scott_LemmonH_prv m n k ell Gamma φ.
Proof.
  intros Hell Gamma φ Hconseq.
  exact (Strong_Completeness (Scott_Lemmon_axioms m n k ell)
    (Scott_Lemmon_epth_frames m n k ell)
    (CF_Scott_Lemmon_epth m n k ell Hell) Gamma φ Hconseq).
Qed.

Theorem Scott_Lemmon_Sound_Complete m n k ell :
  (ell = 0 \/ ell = 1) -> forall Gamma φ,
  Scott_LemmonH_prv m n k ell Gamma φ <->
  loc_conseq (Scott_Lemmon_epth_frames m n k ell) Gamma φ.
Proof.
  intros Hell Gamma φ. split.
  - apply Scott_Lemmon_Soundness, Hell.
  - apply Scott_Lemmon_Strong_Completeness, Hell.
Qed.

(** ** Consequence over all frames validating the scheme

    Soundness here holds for every [ell] by the definition of the class.
    Strong completeness uses the canonical membership proved above for
    zero or one final diamond. *)

Theorem Scott_Lemmon_validating_Soundness m n k ell : forall Gamma φ,
  Scott_LemmonH_prv m n k ell Gamma φ ->
  loc_conseq (Scott_Lemmon_validating_frames m n k ell) Gamma φ.
Proof.
  apply Soundness. intros F HF φ [A ->]. apply HF.
Qed.

Theorem Scott_Lemmon_validating_Strong_Completeness m n k ell :
  (ell = 0 \/ ell = 1) -> forall Gamma φ,
  loc_conseq (Scott_Lemmon_validating_frames m n k ell) Gamma φ ->
  Scott_LemmonH_prv m n k ell Gamma φ.
Proof.
  intros Hell Gamma φ Hconseq.
  exact (Strong_Completeness (Scott_Lemmon_axioms m n k ell)
    (Scott_Lemmon_validating_frames m n k ell)
    (CF_Scott_Lemmon_validating m n k ell Hell) Gamma φ Hconseq).
Qed.

Theorem Scott_Lemmon_validating_Sound_Complete m n k ell :
  (ell = 0 \/ ell = 1) -> forall Gamma φ,
  Scott_LemmonH_prv m n k ell Gamma φ <->
  loc_conseq (Scott_Lemmon_validating_frames m n k ell) Gamma φ.
Proof.
  intros Hell Gamma φ. split.
  - apply Scott_Lemmon_validating_Soundness.
  - apply Scott_Lemmon_validating_Strong_Completeness, Hell.
Qed.

Print Assumptions Scott_Lemmon_Sound_Complete.
Print Assumptions Scott_Lemmon_validating_Sound_Complete.
