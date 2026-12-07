From Stdlib Require Import Bool.Bool.
From Syntax Require Import im_syntax.
From Sahlqvist_prelims Require Import sahlqvist_syntax.

(** * Recognising a positive consequent

    Starting with an ordinary CK formula, [positiveb] decides the
    positivity condition on a Sahlqvist consequent. The implication
    [⊥ → ⊥] is accepted because it represents [⊤]. *)

Fixpoint positiveb (φ : form) : bool :=
  match φ with
  | # _ | ⊥ => true
  | ψ ∧ χ | ψ ∨ χ => andb (positiveb ψ) (positiveb χ)
  | ⊥ → ⊥ => true
  | _ → _ => false
  | □ ψ | ◊ ψ => positiveb ψ
  end.

Lemma positiveb_sound (φ : form) : positiveb φ = true -> positive φ.
Proof.
  induction φ; cbn; intro H.
  - apply PosVar.
  - apply PosBot.
  - apply andb_true_iff in H. destruct H as [Hψ Hχ].
    apply PosAnd; auto.
  - apply andb_true_iff in H. destruct H as [Hψ Hχ].
    apply PosOr; auto.
  - destruct φ1; destruct φ2; cbn in H; try discriminate.
    apply PosTop.
  - apply PosBox. auto.
  - apply PosDiam. auto.
Qed.

Lemma positiveb_complete (φ : form) : positive φ -> positiveb φ = true.
Proof.
  intro H. induction H; cbn; auto.
  - rewrite IHpositive1, IHpositive2. reflexivity.
  - rewrite IHpositive1, IHpositive2. reflexivity.
Qed.

Theorem positiveb_correct (φ : form) :
  positiveb φ = true <-> positive φ.
Proof.
  split; [apply positiveb_sound | apply positiveb_complete].
Qed.

(** * Recovering the antecedent

    A boxed atom is determined by its proposition letter and the number
    of boxes around it. Recovering these pairs lets the recogniser
    reconstruct an [antecedent] from its constants, conjunctions and
    disjunctions. The proofs show that parsing and [antecedent_form]
    recover one another on this fragment. *)

Fixpoint recognise_boxed_atom (φ : form) : option boxed_atom :=
  match φ with
  | # p => Some (0, p)
  | □ ψ =>
      match recognise_boxed_atom ψ with
      | Some (n, p) => Some (S n, p)
      | None => None
      end
  | _ => None
  end.

Lemma recognise_boxed_atom_sound (φ : form) (n p : nat) :
  recognise_boxed_atom φ = Some (n, p) -> iter_box n (# p) = φ.
Proof.
  revert n p. induction φ; intros k q H; cbn in H; try discriminate.
  - inversion H. reflexivity.
  - destruct (recognise_boxed_atom φ) as [[j r]|] eqn:Hatom;
      try discriminate.
    inversion H; subst. cbn. f_equal.
    apply IHφ. reflexivity.
Qed.

Lemma recognise_boxed_atom_complete (n p : nat) :
  recognise_boxed_atom (iter_box n (# p)) = Some (n, p).
Proof.
  induction n; cbn; [reflexivity |]. rewrite IHn. reflexivity.
Qed.

Fixpoint recognise_antecedent (φ : form) : option antecedent :=
  match φ with
  | # p => Some (AntAtom 0 p)
  | ⊥ => Some AntBot
  | ψ ∧ χ =>
      match recognise_antecedent ψ, recognise_antecedent χ with
      | Some a, Some b => Some (AntAnd a b)
      | _, _ => None
      end
  | ψ ∨ χ =>
      match recognise_antecedent ψ, recognise_antecedent χ with
      | Some a, Some b => Some (AntOr a b)
      | _, _ => None
      end
  | ⊥ → ⊥ => Some AntTop
  | _ → _ => None
  | □ ψ =>
      match recognise_boxed_atom ψ with
      | Some (n, p) => Some (AntAtom (S n) p)
      | None => None
      end
  | ◊ _ => None
  end.

Lemma recognise_antecedent_sound (φ : form) (a : antecedent) :
  recognise_antecedent φ = Some a -> antecedent_form a = φ.
Proof.
  revert a. induction φ; intros a H; cbn in H; try discriminate.
  - inversion H. reflexivity.
  - inversion H. reflexivity.
  - destruct (recognise_antecedent φ1) as [b|] eqn:Hb;
      try discriminate.
    destruct (recognise_antecedent φ2) as [c|] eqn:Hc;
      try discriminate.
    inversion H; subst. cbn. f_equal.
    + apply IHφ1. reflexivity.
    + apply IHφ2. reflexivity.
  - destruct (recognise_antecedent φ1) as [b|] eqn:Hb;
      try discriminate.
    destruct (recognise_antecedent φ2) as [c|] eqn:Hc;
      try discriminate.
    inversion H; subst. cbn. f_equal.
    + apply IHφ1. reflexivity.
    + apply IHφ2. reflexivity.
  - destruct φ1; destruct φ2; cbn in H; try discriminate.
    inversion H. reflexivity.
  - destruct (recognise_boxed_atom φ) as [[n p]|] eqn:Hatom;
      try discriminate.
    inversion H; subst. cbn. f_equal.
    apply recognise_boxed_atom_sound. exact Hatom.
Qed.

Lemma recognise_antecedent_complete (a : antecedent) :
  recognise_antecedent (antecedent_form a) = Some a.
Proof.
  induction a; cbn.
  - destruct n; cbn; [reflexivity |].
    rewrite recognise_boxed_atom_complete. reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHa1, IHa2. reflexivity.
  - rewrite IHa1, IHa2. reflexivity.
Qed.

(** * Recognising a CK-Sahlqvist implication

    We combine the antecedent parser with the positivity test. The
    returned pair gives the correspondence algorithm its two inputs,
    and recognition succeeds exactly on the formulas satisfying [sahlqvist]. *)

Definition recognise_sahlqvist (φ : form) : option (antecedent * form) :=
  match φ with
  | α → ψ =>
      match recognise_antecedent α with
      | Some a => if positiveb ψ then Some (a, ψ) else None
      | None => None
      end
  | _ => None
  end.

Theorem recognise_sahlqvist_sound (φ : form) (a : antecedent) (ψ : form) :
  recognise_sahlqvist φ = Some (a, ψ) ->
  φ = (antecedent_form a → ψ) /\ positive ψ.
Proof.
  destruct φ; cbn; intro H; try discriminate.
  destruct (recognise_antecedent φ1) as [b|] eqn:Hb;
    try discriminate.
  destruct (positiveb φ2) eqn:Hpositive; try discriminate.
  inversion H; subst. split.
  - rewrite (recognise_antecedent_sound φ1 a Hb). reflexivity.
  - apply positiveb_sound. exact Hpositive.
Qed.

Lemma recognise_sahlqvist_complete (a : antecedent) (ψ : form) :
  positive ψ ->
  recognise_sahlqvist (antecedent_form a → ψ) = Some (a, ψ).
Proof.
  intro Hpositive. cbn [recognise_sahlqvist].
  rewrite recognise_antecedent_complete, (positiveb_complete ψ Hpositive).
  reflexivity.
Qed.

Theorem recognise_sahlqvist_correct (φ : form) :
  sahlqvist φ <-> exists a ψ, recognise_sahlqvist φ = Some (a, ψ).
Proof.
  split.
  - intros [a [ψ [Hφ Hpositive]]]. subst φ.
    exists a, ψ. apply recognise_sahlqvist_complete. exact Hpositive.
  - intros [a [ψ H]]. exists a, ψ.
    apply recognise_sahlqvist_sound. exact H.
Qed.
