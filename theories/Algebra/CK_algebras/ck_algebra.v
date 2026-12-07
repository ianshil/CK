(** * CK-algebras and formula validity

    A CK-algebra interprets the intuitionistic connectives in a Heyting
    algebra and the two modalities by unary operations. We derive the
    lattice and modal order laws, interpret formulas under valuations,
    and prove that isomorphic CK-algebras validate the same formulas. *)

From Syntax Require Import im_syntax.
From Stdlib Require Import Arith.PeanoNat Lia.

(** ** The order and the modal operations

    Antisymmetry gives equality of elements in the carrier. The adjunction
    between meet and implication gives the Heyting structure. Box preserves
    top and binary meets. The two diamond laws compare its values across
    a join and relate it to box on a meet. *)

Record ck_algebra := {
  alg_carrier : Type;
  alg_le : alg_carrier -> alg_carrier -> Prop;
  alg_top : alg_carrier;
  alg_bot : alg_carrier;
  alg_meet : alg_carrier -> alg_carrier -> alg_carrier;
  alg_join : alg_carrier -> alg_carrier -> alg_carrier;
  alg_imp : alg_carrier -> alg_carrier -> alg_carrier;
  alg_box : alg_carrier -> alg_carrier;
  alg_diamond : alg_carrier -> alg_carrier;

  alg_le_refl : forall x, alg_le x x;
  alg_le_trans : forall x y z, alg_le x y -> alg_le y z -> alg_le x z;
  alg_le_antisym : forall x y, alg_le x y -> alg_le y x -> x = y;
  alg_bot_le : forall x, alg_le alg_bot x;
  alg_le_top : forall x, alg_le x alg_top;
  alg_meet_le_l : forall x y, alg_le (alg_meet x y) x;
  alg_meet_le_r : forall x y, alg_le (alg_meet x y) y;
  alg_le_meet : forall x y z, alg_le x y -> alg_le x z -> alg_le x (alg_meet y z);
  alg_le_join_l : forall x y, alg_le x (alg_join x y);
  alg_le_join_r : forall x y, alg_le y (alg_join x y);
  alg_join_le : forall x y z, alg_le x z -> alg_le y z -> alg_le (alg_join x y) z;
  alg_imp_adjoint : forall x y z,
    alg_le (alg_meet x y) z <-> alg_le x (alg_imp y z);

  alg_box_top : alg_box alg_top = alg_top;
  alg_box_meet : forall x y,
    alg_box (alg_meet x y) = alg_meet (alg_box x) (alg_box y);
  alg_diamond_join_l : forall x y,
    alg_le (alg_diamond x) (alg_diamond (alg_join x y));
  alg_box_diamond : forall x y,
    alg_le (alg_meet (alg_box x) (alg_diamond y))
      (alg_diamond (alg_meet x y))
}.

Arguments alg_le {_} _ _.
Arguments alg_top {_}.
Arguments alg_bot {_}.
Arguments alg_meet {_} _ _.
Arguments alg_join {_} _ _.
Arguments alg_imp {_} _ _.
Arguments alg_box {_} _.
Arguments alg_diamond {_} _.
Arguments alg_le_refl {_} _.
Arguments alg_le_trans {_} _ _ _ _ _.
Arguments alg_le_antisym {_} _ _ _ _.
Arguments alg_bot_le {_} _.
Arguments alg_le_top {_} _.
Arguments alg_meet_le_l {_} _ _.
Arguments alg_meet_le_r {_} _ _.
Arguments alg_le_meet {_} _ _ _ _ _.
Arguments alg_le_join_l {_} _ _.
Arguments alg_le_join_r {_} _ _.
Arguments alg_join_le {_} _ _ _ _ _.
Arguments alg_imp_adjoint {_} _ _ _.
Arguments alg_box_top {_}.
Arguments alg_box_meet {_} _ _.
Arguments alg_diamond_join_l {_} _ _.
Arguments alg_box_diamond {_} _ _.

(** ** Derived laws

    The universal properties of meet, join and implication give absorption
    and distributivity. Absorption then lets us read each modality's
    monotonicity from its defining laws. *)

Section AlgebraLaws.
  Context {A : ck_algebra}.

  Lemma alg_meet_comm (a b : alg_carrier A) : alg_meet a b = alg_meet b a.
  Proof.
    apply alg_le_antisym; apply alg_le_meet;
      auto using alg_meet_le_l, alg_meet_le_r.
  Qed.

  Lemma alg_meet_mono (a b c d : alg_carrier A) :
    alg_le a c -> alg_le b d -> alg_le (alg_meet a b) (alg_meet c d).
  Proof.
    intros Hac Hbd. apply alg_le_meet.
    - eapply alg_le_trans; [apply alg_meet_le_l | exact Hac].
    - eapply alg_le_trans; [apply alg_meet_le_r | exact Hbd].
  Qed.

  Lemma alg_join_mono (a b c d : alg_carrier A) :
    alg_le a c -> alg_le b d -> alg_le (alg_join a b) (alg_join c d).
  Proof.
    intros Hac Hbd. apply alg_join_le.
    - eapply alg_le_trans; [exact Hac | apply alg_le_join_l].
    - eapply alg_le_trans; [exact Hbd | apply alg_le_join_r].
  Qed.

  Lemma alg_meet_absorb (a b : alg_carrier A) :
    alg_le a b -> alg_meet a b = a.
  Proof.
    intro H. apply alg_le_antisym; [apply alg_meet_le_l |].
    apply alg_le_meet; [apply alg_le_refl | exact H].
  Qed.

  Lemma alg_join_absorb (a b : alg_carrier A) :
    alg_le a b -> alg_join a b = b.
  Proof.
    intro H. apply alg_le_antisym; [| apply alg_le_join_r].
    apply alg_join_le; [exact H | apply alg_le_refl].
  Qed.

  Lemma alg_meet_top (a : alg_carrier A) : alg_meet a alg_top = a.
  Proof. apply alg_meet_absorb, alg_le_top. Qed.

  Lemma alg_meet_join_distrib (a b c : alg_carrier A) :
    alg_meet a (alg_join b c) = alg_join (alg_meet a b) (alg_meet a c).
  Proof.
    apply alg_le_antisym.
    - rewrite alg_meet_comm. apply (proj2 (alg_imp_adjoint _ _ _)).
      apply alg_join_le; apply (proj1 (alg_imp_adjoint _ _ _));
        rewrite alg_meet_comm; auto using alg_le_join_l, alg_le_join_r.
    - apply alg_join_le; apply alg_meet_mono;
        auto using alg_le_refl, alg_le_join_l, alg_le_join_r.
  Qed.

  Lemma alg_imp_elim (a b : alg_carrier A) :
    alg_le (alg_meet (alg_imp a b) a) b.
  Proof. apply (proj2 (alg_imp_adjoint _ _ _)), alg_le_refl. Qed.

  Lemma alg_box_monotone (a b : alg_carrier A) :
    alg_le a b -> alg_le (alg_box a) (alg_box b).
  Proof.
    intro H. rewrite <- (alg_meet_absorb a b H) at 1.
    rewrite alg_box_meet. apply alg_meet_le_r.
  Qed.

  Lemma alg_diamond_monotone (a b : alg_carrier A) :
    alg_le a b -> alg_le (alg_diamond a) (alg_diamond b).
  Proof.
    intro H. pose proof (alg_diamond_join_l a b) as Hdia.
    rewrite (alg_join_absorb a b H) in Hdia. exact Hdia.
  Qed.
End AlgebraLaws.

(** ** Evaluating formulas

    A valuation gives an element of the algebra to each variable. Evaluation
    extends it along the formula constructors. Validity means that every
    valuation gives the formula the top element. *)

Fixpoint alg_eval (A : ck_algebra) (V : nat -> alg_carrier A)
    (φ : form) : alg_carrier A :=
  match φ with
  | # p => V p
  | ⊥ => alg_bot
  | ψ ∧ χ => alg_meet (alg_eval A V ψ) (alg_eval A V χ)
  | ψ ∨ χ => alg_join (alg_eval A V ψ) (alg_eval A V χ)
  | ψ → χ => alg_imp (alg_eval A V ψ) (alg_eval A V χ)
  | □ ψ => alg_box (alg_eval A V ψ)
  | ◊ ψ => alg_diamond (alg_eval A V ψ)
  end.

Definition alg_valid (A : ck_algebra) (φ : form) : Prop :=
  forall V, alg_eval A V φ = alg_top.

(** ** Homomorphisms and valuations

    A homomorphism preserves every operation in the interpretation.
    Consequently we can evaluate a formula and then apply the homomorphism,
    or first send the valuation across and evaluate in the target algebra. *)

Record alg_hom (A B : ck_algebra) := {
  hom_map : alg_carrier A -> alg_carrier B;
  hom_top : hom_map alg_top = alg_top;
  hom_bot : hom_map alg_bot = alg_bot;
  hom_meet : forall x y, hom_map (alg_meet x y) = alg_meet (hom_map x) (hom_map y);
  hom_join : forall x y, hom_map (alg_join x y) = alg_join (hom_map x) (hom_map y);
  hom_imp : forall x y, hom_map (alg_imp x y) = alg_imp (hom_map x) (hom_map y);
  hom_box : forall x, hom_map (alg_box x) = alg_box (hom_map x);
  hom_diamond : forall x, hom_map (alg_diamond x) = alg_diamond (hom_map x)
}.

Arguments hom_map {A B} _ _.
Arguments hom_top {A B} _.
Arguments hom_bot {A B} _.
Arguments hom_meet {A B} _ _ _.
Arguments hom_join {A B} _ _ _.
Arguments hom_imp {A B} _ _ _.
Arguments hom_box {A B} _ _.
Arguments hom_diamond {A B} _ _.

Record alg_isomorphism (A B : ck_algebra) := {
  iso_hom : alg_hom A B;
  iso_injective : forall x y, hom_map iso_hom x = hom_map iso_hom y -> x = y;
  iso_surjective : forall y, exists x, hom_map iso_hom x = y
}.

Arguments iso_hom {A B} _.
Arguments iso_injective {A B} _ _ _ _.
Arguments iso_surjective {A B} _ _.

Lemma alg_hom_eval {A B : ck_algebra} (h : alg_hom A B)
    (V : nat -> alg_carrier A) (φ : form) :
  hom_map h (alg_eval A V φ) = alg_eval B (fun p => hom_map h (V p)) φ.
Proof.
  induction φ; cbn; auto using hom_bot.
  - rewrite hom_meet, IHφ1, IHφ2. reflexivity.
  - rewrite hom_join, IHφ1, IHφ2. reflexivity.
  - rewrite hom_imp, IHφ1, IHφ2. reflexivity.
  - rewrite hom_box, IHφ. reflexivity.
  - rewrite hom_diamond, IHφ. reflexivity.
Qed.

Lemma alg_eval_extensional {A : ck_algebra}
    (V W : nat -> alg_carrier A) (φ : form) :
  (forall p, V p = W p) -> alg_eval A V φ = alg_eval A W φ.
Proof.
  intro H. induction φ; cbn; auto; f_equal; assumption.
Qed.

(** ** Validity under isomorphisms

    The value of a formula depends only on variables below a finite bound.
    To lift a valuation along a surjective homomorphism, we pick a preimage
    for each index below that bound by induction and use [alg_top] elsewhere.
    This gives a proof without choice that isomorphic algebras validate the
    same formulas. In the Birkhoff folder, [equational_classes] uses a common
    bound for both sides of an equation to show that validity of equations
    passes to homomorphic images. *)

Fixpoint term_variable_bound (φ : form) : nat :=
  match φ with
  | # p => S p
  | ⊥ => 0
  | φ ∧ ψ | φ ∨ ψ | φ → ψ =>
      Nat.max (term_variable_bound φ) (term_variable_bound ψ)
  | □ φ | ◊ φ => term_variable_bound φ
  end.

Lemma alg_eval_bounded_extensional (A : ck_algebra)
    (V W : nat -> alg_carrier A) (φ : form) :
  (forall p, p < term_variable_bound φ -> V p = W p) ->
  alg_eval A V φ = alg_eval A W φ.
Proof.
  induction φ; cbn; intro H; try reflexivity.
  - apply H. lia.
  - rewrite IHφ1, IHφ2; auto; intros p Hp; apply H; lia.
  - rewrite IHφ1, IHφ2; auto; intros p Hp; apply H; lia.
  - rewrite IHφ1, IHφ2; auto; intros p Hp; apply H; lia.
  - rewrite IHφ; auto.
  - rewrite IHφ; auto.
Qed.

Lemma hom_finite_valuation_lift {A B} (h : alg_hom A B)
    (Hsurj : forall b, exists a, hom_map h a = b)
    (V : nat -> alg_carrier B) (n : nat) :
  exists U : nat -> alg_carrier A, forall p, p < n -> hom_map h (U p) = V p.
Proof.
  induction n as [|n [U HU]].
  - exists (fun _ => alg_top). intros p Hp. lia.
  - destruct (Hsurj (V n)) as [a Ha].
    exists (fun p => if Nat.eq_dec p n then a else U p).
    intros p Hp. destruct (Nat.eq_dec p n) as [-> | Hne].
    + exact Ha.
    + apply HU. lia.
Qed.

Theorem alg_isomorphism_validity {A B : ck_algebra}
    (i : alg_isomorphism A B) (φ : form) :
  alg_valid A φ <-> alg_valid B φ.
Proof.
  split.
  - intros Hvalid V.
    destruct (hom_finite_valuation_lift (iso_hom i) (iso_surjective i) V
      (term_variable_bound φ)) as [U HU].
    pose proof (alg_hom_eval (iso_hom i) U φ) as Heval.
    rewrite (alg_eval_bounded_extensional B _ V φ HU) in Heval.
    rewrite (Hvalid U), hom_top in Heval. symmetry. exact Heval.
  - intros Hvalid V. apply (iso_injective i).
    rewrite alg_hom_eval, hom_top. apply Hvalid.
Qed.
