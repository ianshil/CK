From Stdlib Require Import List.
Export ListNotations.
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Ensembles.

Require Import im_syntax.
Require Import CKH_export.
Require Import kripke_export.
Require Import general_soundness.

Section CK_soundness.

Theorem CK_Soundness : forall Γ φ, (CKH_prv Γ φ) ->  (loc_conseq (fun x => True) Γ φ).
Proof.
apply Soundness. firstorder.
Qed.

End CK_soundness.

