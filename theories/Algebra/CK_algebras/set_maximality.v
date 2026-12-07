(** * Zorn's lemma for families of sets

    The prime-filter extension proof needs a filter maximal among those that
    contain a given filter and avoid a given ideal. Here we derive the
    general set-theoretic result it uses. Membership in the family is an
    arbitrary predicate [Q] on subsets of [X]. *)

From Stdlib Require Import Logic.Classical_Prop Classes.RelationClasses.

(** ** The preorder form of Zorn's lemma

    If every chain, including the empty chain, has an upper bound,
    the preorder has a maximal element. *)

Axiom zorn_lemma :
  forall (T : Type) (R : T -> T -> Prop), PreOrder R ->
    (forall C : T -> Prop,
      (forall x y, C x -> C y -> R x y \/ R y x) ->
      exists u, forall x, C x -> R x u) ->
    exists m, forall x, R m x -> R x m.

(** ** Maximality under inclusion

    For a family of sets ordered by inclusion, closure under unions
    supplies an upper bound for each nonempty chain. An initial member
    bounds the empty chain. *)

Theorem set_family_maximality (X : Type) (Q : (X -> Prop) -> Prop) :
  (exists P, Q P) ->
  (forall C : (X -> Prop) -> Prop,
    (exists P, C P) ->
    (forall P, C P -> Q P) ->
    (forall P S, C P -> C S ->
      (forall x, P x -> S x) \/ (forall x, S x -> P x)) ->
    Q (fun x => exists P, C P /\ P x)) ->
  exists M, Q M /\ forall N, Q N ->
    (forall x, M x -> N x) -> forall x, N x -> M x.
Proof.
  intros [P0 HP0] Hunions.
  set (T := {P : X -> Prop | Q P}).
  set (R := fun P S : T => forall x, proj1_sig P x -> proj1_sig S x).
  assert (Horder : PreOrder R).
  { constructor.
    - intros P x Hx. exact Hx.
    - intros P S U HPS HSU x Hx. apply HSU, HPS, Hx. }
  assert (Hbounds : forall C : T -> Prop,
    (forall P S, C P -> C S -> R P S \/ R S P) ->
    exists U, forall P, C P -> R P U).
  { intros C Hchain.
    (* A chain here consists of sets bundled with proofs of [Q]. For an
       inhabited chain, take its underlying sets and apply union closure. *)
    destruct (classic (exists P, C P)) as [[P HP] | Hempty].
    - set (D := fun V : X -> Prop => exists S : T, C S /\ proj1_sig S = V).
      assert (HD : Q (fun x => exists V, D V /\ V x)).
      { apply Hunions.
        - exists (proj1_sig P), P. split; [exact HP | reflexivity].
        - intros V [S [HS Heq]]. rewrite <- Heq. exact (proj2_sig S).
        - intros V W [S [HS Heq]] [U [HU Heq']].
          rewrite <- Heq, <- Heq'. exact (Hchain S U HS HU). }
      exists (exist Q _ HD). intros S HS x Hx.
      exists (proj1_sig S). split; [exists S; split; [exact HS | reflexivity] | exact Hx].
    - exists (exist Q P0 HP0). intros P HP.
      exfalso. apply Hempty. exists P. exact HP. }
  destruct (@zorn_lemma T R Horder Hbounds) as [M Hmax].
  exists (proj1_sig M). split; [exact (proj2_sig M) |].
  intros N HN Hcontains. exact (Hmax (exist Q N HN) Hcontains).
Qed.
