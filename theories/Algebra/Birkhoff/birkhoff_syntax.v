(** * Algebraic terms and CK formulas

    In the proof of Birkhoff's theorem each element of a target algebra
    names a generator. This calls for terms whose variables range over an
    arbitrary type. [term_equation_from_formula_theory] shows why equations
    between such terms can still be tested with ordinary CK formulas. *)

From Stdlib Require Import Lists.List Logic.ClassicalChoice.
From Syntax Require Import im_syntax.
From Algebra.CK_algebras Require Import ck_algebra algebra_products.
Import ListNotations.

(** ** Terms and their evaluation

    Each operation of a CK-algebra gives a term constructor. Evaluation
    commutes with homomorphisms, so projecting the value of a term in a
    product gives its value in the corresponding factor. *)

Inductive alg_term (X : Type) : Type :=
| TVar : X -> alg_term X
| TTop : alg_term X
| TBot : alg_term X
| TMeet : alg_term X -> alg_term X -> alg_term X
| TJoin : alg_term X -> alg_term X -> alg_term X
| TImp : alg_term X -> alg_term X -> alg_term X
| TBox : alg_term X -> alg_term X
| TDiamond : alg_term X -> alg_term X.

Arguments TVar {X} _.
Arguments TTop {X}.
Arguments TBot {X}.
Arguments TMeet {X} _ _.
Arguments TJoin {X} _ _.
Arguments TImp {X} _ _.
Arguments TBox {X} _.
Arguments TDiamond {X} _.

Fixpoint term_eval {X : Type} (A : ck_algebra) (V : X -> alg_carrier A)
    (t : alg_term X) : alg_carrier A :=
  match t with
  | TVar x => V x
  | TTop => alg_top
  | TBot => alg_bot
  | TMeet s t => alg_meet (term_eval A V s) (term_eval A V t)
  | TJoin s t => alg_join (term_eval A V s) (term_eval A V t)
  | TImp s t => alg_imp (term_eval A V s) (term_eval A V t)
  | TBox s => alg_box (term_eval A V s)
  | TDiamond s => alg_diamond (term_eval A V s)
  end.

Lemma term_eval_hom {X : Type} {A B : ck_algebra} (h : alg_hom A B)
    (V : X -> alg_carrier A) (t : alg_term X) :
  hom_map h (term_eval A V t) =
  term_eval B (fun x => hom_map h (V x)) t.
Proof.
  induction t; cbn; rewrite ?hom_top, ?hom_bot, ?hom_meet, ?hom_join,
    ?hom_imp, ?hom_box, ?hom_diamond, ?IHt, ?IHt1, ?IHt2; reflexivity.
Qed.

Lemma term_eval_product {X I : Type} (A : I -> ck_algebra)
    (V : X -> alg_carrier (product_algebra A)) (t : alg_term X) (i : I) :
  term_eval (product_algebra A) V t i =
  term_eval (A i) (fun x => V x i) t.
Proof. exact (term_eval_hom (product_projection A i) V t). Qed.

(** ** The variables of an equation

    Evaluation only depends on the variables occurring in the term. By
    collecting those on both sides of an equation we can number them in
    the same way when translating both terms to formulas. *)

Fixpoint term_variables {X : Type} (t : alg_term X) : list X :=
  match t with
  | TVar x => [x]
  | TTop | TBot => []
  | TMeet s t | TJoin s t | TImp s t => term_variables s ++ term_variables t
  | TBox s | TDiamond s => term_variables s
  end.

Lemma term_eval_agree {X : Type} (A : ck_algebra)
    (V W : X -> alg_carrier A) (t : alg_term X) :
  (forall x, In x (term_variables t) -> V x = W x) ->
  term_eval A V t = term_eval A W t.
Proof.
  induction t; cbn; intro H; try reflexivity.
  - apply H. left. reflexivity.
  - rewrite IHt1, IHt2; [reflexivity | |];
      intros y Hy; apply H, in_app_iff; auto.
  - rewrite IHt1, IHt2; [reflexivity | |];
      intros y Hy; apply H, in_app_iff; auto.
  - rewrite IHt1, IHt2; [reflexivity | |];
      intros y Hy; apply H, in_app_iff; auto.
  - rewrite IHt; [reflexivity |exact H].
  - rewrite IHt; [reflexivity |exact H].
Qed.

Fixpoint term_to_form {X : Type} (r : X -> nat) (t : alg_term X) : form :=
  match t with
  | TVar x => # (r x)
  | TTop => ⊤
  | TBot => ⊥
  | TMeet s t => term_to_form r s ∧ term_to_form r t
  | TJoin s t => term_to_form r s ∨ term_to_form r t
  | TImp s t => term_to_form r s → term_to_form r t
  | TBox s => □ (term_to_form r s)
  | TDiamond s => ◊ (term_to_form r s)
  end.

Lemma term_to_form_eval {X : Type} (A : ck_algebra) (r : X -> nat)
    (V : nat -> alg_carrier A) (t : alg_term X) :
  alg_eval A V (term_to_form r t) = term_eval A (fun x => V (r x)) t.
Proof.
  induction t; cbn; rewrite ?IHt, ?IHt1, ?IHt2; try reflexivity.
  apply alg_le_antisym; [apply alg_le_top |].
  apply (proj1 (alg_imp_adjoint _ _ _)).
  rewrite alg_meet_comm, alg_meet_top. apply alg_le_refl.
Qed.

(** The coding need only be invertible on this finite support.  Functional
    choice supplies a total coding function; no decidable equality on X
    or bound on its cardinality is assumed. *)

Lemma finite_variable_coding (X : Type) (l : list X) :
  exists r : X -> nat, forall x, In x l -> nth_error l (r x) = Some x.
Proof.
  apply (@choice X nat (fun x n => In x l -> nth_error l n = Some x)).
  intro x. destruct (classic (In x l)) as [Hx | Hx].
  - destruct (In_nth_error l x Hx) as [n Hn]. exists n. intros _. exact Hn.
  - exists 0. intro H. contradiction.
Qed.

(** ** Transferring identities to the target algebra

    Suppose [A] satisfies every formula equation valid in [K]. Translate
    a term identity of [K] with the common numbering, apply the hypothesis
    in [A], and recover the original values using agreement on the two
    finite lists of variables. *)

Theorem term_equation_from_formula_theory (K : ck_algebra -> Prop)
    (A : ck_algebra) :
  (forall φ ψ,
    (forall B, K B -> forall W, alg_eval B W φ = alg_eval B W ψ) ->
    forall W, alg_eval A W φ = alg_eval A W ψ) ->
  forall (X : Type) (V : X -> alg_carrier A) (s t : alg_term X),
    (forall B, K B -> forall U, term_eval B U s = term_eval B U t) ->
    term_eval A V s = term_eval A V t.
Proof.
  intros Htheory X V s t Hst.
  set (l := term_variables s ++ term_variables t).
  destruct (finite_variable_coding X l) as [r Hr].
  set (W := fun n => match nth_error l n with
                    | Some x => V x | None => @alg_top A end).
  assert (Hcode : forall x, In x l -> W (r x) = V x).
  { intros x Hx. unfold W. rewrite (Hr x Hx). reflexivity. }
  assert (Hnatural : alg_eval A W (term_to_form r s) =
      alg_eval A W (term_to_form r t)).
  { apply Htheory. intros B HB U.
    rewrite !term_to_form_eval. apply Hst. exact HB. }
  rewrite !term_to_form_eval in Hnatural.
  rewrite (term_eval_agree A (fun x => W (r x)) V s) in Hnatural.
  2: { intros x Hx. apply Hcode, in_app_iff. left. exact Hx. }
  rewrite (term_eval_agree A (fun x => W (r x)) V t) in Hnatural.
  2: { intros x Hx. apply Hcode, in_app_iff. right. exact Hx. }
  exact Hnatural.
Qed.
