(* Public syntax for the schemes in “The 3/4-Scott-Lemmon axioms” in
   Canonicity chronicles for constructive modal logics (de Groot, Padhiar
   and Shillito).
   Parameter order: initial diamonds, initial boxes, final boxes, final diamonds.
   All exponents are natural numbers; zero iterations leave the formula alone. *)

From Stdlib Require Import List.
From Syntax Require Export im_syntax.
Import ListNotations.

Fixpoint slf_box (n : nat) (A : form) : form :=
  match n with 0 => A | S n => □ (slf_box n A) end.
Fixpoint slf_dia (m : nat) (A : form) : form :=
  match m with 0 => A | S m => ◊ (slf_dia m A) end.

Definition Scott_Lemmon (m n k ell : nat) (A : form) : form :=
  (slf_dia m (slf_box n A)) → (slf_box k (slf_dia ell A)).

(* The 3/4 family fixes only the final diamond exponent to zero. *)

Definition Scott_Lemmon_34 (m n k : nat) (A : form) : form :=
  Scott_Lemmon m n k 0 A.

Definition Scott_Lemmon_34_one_diamond (m n k : nat) (A : form) : form :=
  Scott_Lemmon m n k 1 A.

Definition Scott_Lemmon_geach (A : form) : form :=
  Scott_Lemmon 1 1 1 1 A.
Definition Scott_Lemmon_four_diamond (A : form) : form :=
  Scott_Lemmon 2 0 0 1 A.
Definition Scott_Lemmon_density (A : form) : form :=
  Scott_Lemmon 1 0 0 2 A.

Lemma Scott_Lemmon_34_expansion m n k A :
  Scott_Lemmon_34 m n k A =
    ((slf_dia m (slf_box n A)) → (slf_box k A)).
Proof. reflexivity. Qed.

Lemma Scott_Lemmon_34_one_diamond_expansion m n k A :
  Scott_Lemmon_34_one_diamond m n k A =
    ((slf_dia m (slf_box n A)) → (slf_box k (◊ A))).
Proof. reflexivity. Qed.

Lemma slf_box_subst n sigma A :
  subst sigma (slf_box n A) = slf_box n (subst sigma A).
Proof. induction n; cbn; congruence. Qed.
Lemma slf_dia_subst m sigma A :
  subst sigma (slf_dia m A) = slf_dia m (subst sigma A).
Proof. induction m; cbn; congruence. Qed.

Lemma Scott_Lemmon_subst m n k ell sigma A :
  subst sigma (Scott_Lemmon m n k ell A) =
    Scott_Lemmon m n k ell (subst sigma A).
Proof.
  unfold Scott_Lemmon. cbn [subst].
  rewrite slf_dia_subst, !slf_box_subst, slf_dia_subst. reflexivity.
Qed.

(* true denotes □ and false denotes ◊. *)

Fixpoint sl_word (w : list bool) (A : form) : form :=
  match w with
  | [] => A
  | b :: w => if b then □ (sl_word w A) else ◊ (sl_word w A)
  end.

Lemma sl_word_append u v A :
  sl_word (u ++ v) A = sl_word u (sl_word v A).
Proof.
  induction u as [|b u IH]; cbn; [reflexivity |].
  destruct b; rewrite IH; reflexivity.
Qed.

Lemma sl_word_boxes n A : sl_word (repeat true n) A = slf_box n A.
Proof. induction n; cbn; congruence. Qed.
Lemma sl_word_diamonds m A : sl_word (repeat false m) A = slf_dia m A.
Proof. induction m; cbn; congruence. Qed.

Lemma Scott_Lemmon_34_one_diamond_as_word m n k A :
  Scott_Lemmon_34_one_diamond m n k A =
    ((sl_word (repeat false m ++ repeat true n) A) →
     (sl_word (repeat true k) (◊ A))).
Proof.
  unfold Scott_Lemmon_34_one_diamond, Scott_Lemmon.
  rewrite sl_word_append, sl_word_diamonds, !sl_word_boxes. reflexivity.
Qed.

Lemma sl_word_subst w sigma A : subst sigma (sl_word w A) = sl_word w (subst sigma A).
Proof.
  induction w as [|b w IH]; cbn; [reflexivity |]. destruct b; cbn; rewrite IH; reflexivity.
Qed.

(* Reductions fixing the intended exponent order and zero cases. *)

Example Scott_Lemmon_zero A : Scott_Lemmon 0 0 0 0 A = (A → A).
Proof. reflexivity. Qed.
Example Scott_Lemmon_geach_expansion A :
  Scott_Lemmon_geach A = ((◊ (□ A)) → (□ (◊ A))).
Proof. reflexivity. Qed.
Example Scott_Lemmon_four_diamond_expansion A :
  Scott_Lemmon_four_diamond A = ((◊ (◊ A)) → (◊ A)).
Proof. reflexivity. Qed.
Example Scott_Lemmon_density_expansion A :
  Scott_Lemmon_density A = ((◊ A) → (◊ (◊ A))).
Proof. reflexivity. Qed.
Example Scott_Lemmon_34_path_expansion A :
  Scott_Lemmon_34 1 1 0 A = ((◊ (□ A)) → A).
Proof. reflexivity. Qed.
