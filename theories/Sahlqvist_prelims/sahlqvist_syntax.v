From Stdlib Require Import Lists.List.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.

Import ListNotations.

(** * Syntax of CK-Sahlqvist formulas

    A CK-Sahlqvist formula is an implication with an antecedent built from
    boxed atoms using [⊤], [⊥], [∧] and [∨], and a positive consequent.
    In the underlying formula type, [⊤] abbreviates [⊥ → ⊥]. *)

Fixpoint iter_box (n : nat) (φ : form) : form :=
  match n with
  | O => φ
  | S k => □ (iter_box k φ)
  end.

Definition boxed_atom := (nat * nat)%type.

Definition boxed_atom_form (a : boxed_atom) : form :=
  iter_box (fst a) (# (snd a)).

Inductive positive : form -> Prop :=
| PosVar : forall p, positive (# p)
| PosBot : positive ⊥
| PosTop : positive ⊤
| PosAnd : forall φ ψ,
    positive φ -> positive ψ -> positive (φ ∧ ψ)
| PosOr : forall φ ψ,
    positive φ -> positive ψ -> positive (φ ∨ ψ)
| PosBox : forall φ, positive φ -> positive (□ φ)
| PosDiam : forall φ, positive φ -> positive (◊ φ).

Inductive antecedent : Type :=
| AntAtom (n p : nat)
| AntTop
| AntBot
| AntAnd (a b : antecedent)
| AntOr (a b : antecedent).

Fixpoint antecedent_form (a : antecedent) : form :=
  match a with
  | AntAtom n p => iter_box n (# p)
  | AntTop => ⊤
  | AntBot => ⊥
  | AntAnd b c => antecedent_form b ∧ antecedent_form c
  | AntOr b c => antecedent_form b ∨ antecedent_form c
  end.

Definition sahlqvist (φ : form) : Prop :=
  exists a ψ,
    φ = (antecedent_form a → ψ) /\ positive ψ.

(** * Branches of an antecedent

    In Step 2 of the proof of Theorem 4.9 in Duality for Constructive
    Modal Logics (de Groot, Shillito and Clouston, arXiv:2601.03762v2),
    the authors use distributivity to write the antecedent as a disjunction
    of conjunctions of boxed atoms. A [branch] lists the atoms in one
    such conjunction. For example, [(□ p ∨ q) ∧ r] has two branches, one for
    [□ p ∧ r] and one for [q ∧ r]. At a fixed world, each branch has a
    least valuation making all its atoms true there. The correspondence
    proof checks the positive consequent under each of these valuations. *)

Definition branch := list boxed_atom.

Fixpoint branch_form (b : branch) : form :=
  match b with
  | [] => ⊤
  | a :: rest => boxed_atom_form a ∧ branch_form rest
  end.

Fixpoint dnf_form (bs : list branch) : form :=
  match bs with
  | [] => ⊥
  | b :: rest => branch_form b ∨ dnf_form rest
  end.

(** To compute the disjunctive normal form, a disjunction appends the two
    lists of branches. A conjunction pairs each branch on the left with
    each branch on the right and joins their lists of atoms. *)

Definition branch_product (bs cs : list branch) : list branch :=
  flat_map (fun b => map (fun c => b ++ c) cs) bs.

Fixpoint antecedent_dnf (a : antecedent) : list branch :=
  match a with
  | AntAtom n p => [[(n, p)]]
  | AntTop => [[]]
  | AntBot => []
  | AntAnd b c => branch_product (antecedent_dnf b) (antecedent_dnf c)
  | AntOr b c => antecedent_dnf b ++ antecedent_dnf c
  end.

(** * Positivity of antecedents and their normal forms *)

Lemma iter_box_positive : forall n φ,
  positive φ -> positive (iter_box n φ).
Proof.
  induction n; cbn; intros φ H; auto using PosBox.
Qed.

Lemma boxed_atom_positive : forall a, positive (boxed_atom_form a).
Proof.
  intros a. unfold boxed_atom_form.
  apply iter_box_positive, PosVar.
Qed.

Lemma positive_antecedent_form : forall a, positive (antecedent_form a).
Proof.
  induction a; cbn; auto using iter_box_positive, PosVar, PosTop,
    PosBot, PosAnd, PosOr.
Qed.

Lemma positive_branch_form : forall b, positive (branch_form b).
Proof.
  induction b; cbn; auto using PosTop, PosAnd, boxed_atom_positive.
Qed.

Lemma positive_dnf_form : forall bs, positive (dnf_form bs).
Proof.
  induction bs; cbn; auto using PosBot, PosOr, positive_branch_form.
Qed.

(** * Correctness of antecedent normalization

    We first identify the branches produced by a conjunction. We then
    show that normalization preserves forcing at every world. *)

Lemma in_branch_product : forall b bs cs,
  In b (branch_product bs cs) <->
  exists l r, In l bs /\ In r cs /\ b = l ++ r.
Proof.
  intros b bs cs. unfold branch_product.
  rewrite in_flat_map. split.
  - intros [l [Hl Hb]]. apply in_map_iff in Hb.
    destruct Hb as [r [Hr Hin]].
    exists l, r. repeat split; auto.
  - intros [l [r [Hl [Hr ->]]]].
    exists l. split; auto. apply in_map. exact Hr.
Qed.

(** Forcing a branch means forcing every boxed atom in it. The empty
    branch denotes [⊤]. An empty list of branches denotes [⊥], which is
    forced precisely at the exploding world. *)

Lemma forces_top : forall (M : model) (w : @nodes (@fra M)),
  forces M w ⊤.
Proof.
  intros M w. unfold Top. cbn. auto.
Qed.

Lemma forces_branch_form : forall (M : model) (w : @nodes (@fra M)) b,
  forces M w (branch_form b) <->
  forall a, In a b -> forces M w (boxed_atom_form a).
Proof.
  intros M w b. induction b as [|a b IH].
  - cbn [branch_form]. split.
    + intros _ a H. inversion H.
    + intros _. apply forces_top.
  - cbn [branch_form forces]. rewrite IH. split.
    + intros [Ha Hb] c [Hc | Hc].
      * subst c. exact Ha.
      * apply Hb. exact Hc.
    + intros H. split.
      * apply H. left. reflexivity.
      * intros c Hc. apply H. right. exact Hc.
Qed.

Lemma forces_branch_form_app : forall (M : model)
  (w : @nodes (@fra M)) b c,
  forces M w (branch_form (b ++ c)) <->
  forces M w (branch_form b) /\ forces M w (branch_form c).
Proof.
  intros M w b c. repeat rewrite forces_branch_form. split.
  - intros H. split; intros a Ha; apply H; apply in_or_app; auto.
  - intros [Hb Hc] a Ha. apply in_app_or in Ha.
    destruct Ha as [Ha | Ha]; auto.
Qed.

Lemma forces_dnf_form : forall (M : model) (w : @nodes (@fra M)) bs,
  forces M w (dnf_form bs) <->
  w = @expl (@fra M) \/
  exists b, In b bs /\ forces M w (branch_form b).
Proof.
  intros M w bs. induction bs as [|b bs IH].
  - cbn [dnf_form forces]. split.
    + auto.
    + intros [H | [c [H _]]]; auto. inversion H.
  - cbn [dnf_form forces]. rewrite IH. split.
    + intros [Hb | [He | [c [Hc Hforce]]]].
      * right. exists b. split; auto. left. reflexivity.
      * left. exact He.
      * right. exists c. split; auto. right. exact Hc.
    + intros [He | [c [[Hc | Hc] Hforce]]].
      * right. left. exact He.
      * subst c. left. exact Hforce.
      * right. right. exists c. auto.
Qed.

Lemma forces_dnf_form_app : forall (M : model)
  (w : @nodes (@fra M)) bs cs,
  forces M w (dnf_form (bs ++ cs)) <->
  forces M w (dnf_form bs) \/ forces M w (dnf_form cs).
Proof.
  intros M w bs cs. repeat rewrite forces_dnf_form. split.
  - intros [He | [b [Hb Hforce]]].
    + left. left. exact He.
    + apply in_app_or in Hb. destruct Hb as [Hb | Hb].
      * left. right. exists b. auto.
      * right. right. exists b. auto.
  - intros [[He | [b [Hb Hforce]]] | [He | [b [Hb Hforce]]]].
    + left. exact He.
    + right. exists b. split; auto. apply in_or_app. auto.
    + left. exact He.
    + right. exists b. split; auto. apply in_or_app. auto.
Qed.

Lemma forces_dnf_form_product : forall (M : model)
  (w : @nodes (@fra M)) bs cs,
  forces M w (dnf_form (branch_product bs cs)) <->
  forces M w (dnf_form bs) /\ forces M w (dnf_form cs).
Proof.
  intros M w bs cs. repeat rewrite forces_dnf_form. split.
  - intros [He | [b [Hb Hforce]]].
    + split; left; exact He.
    + apply in_branch_product in Hb.
      destruct Hb as [l [r [Hl [Hr ->]]]].
      apply forces_branch_form_app in Hforce.
      destruct Hforce as [Hleft Hright]. split; right.
      * exists l. auto.
      * exists r. auto.
  - intros [[He | [l [Hl Hleft]]] [He' | [r [Hr Hright]]]].
    + left. exact He.
    + left. exact He.
    + left. exact He'.
    + right. exists (l ++ r). split.
      * apply in_branch_product. exists l, r. auto.
      * apply forces_branch_form_app. auto.
Qed.

Theorem antecedent_dnf_correct : forall a (M : model)
  (w : @nodes (@fra M)),
  forces M w (antecedent_form a) <->
  forces M w (dnf_form (antecedent_dnf a)).
Proof.
  induction a; intros M w.
  - cbn [antecedent_form antecedent_dnf dnf_form branch_form
         boxed_atom_form fst snd forces].
    split.
    + intros H. left. split; auto using forces_top.
    + intros [[H _] | He]; auto. subst w. apply Expl.
  - cbn [antecedent_form antecedent_dnf dnf_form branch_form forces].
    split; auto using forces_top.
  - reflexivity.
  - cbn [antecedent_form antecedent_dnf forces].
    rewrite forces_dnf_form_product, <- IHa1, <- IHa2. reflexivity.
  - cbn [antecedent_form antecedent_dnf forces].
    rewrite forces_dnf_form_app, <- IHa1, <- IHa2. reflexivity.
Qed.
