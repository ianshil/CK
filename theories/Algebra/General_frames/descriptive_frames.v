(** * Descriptive general frames

    Descriptiveness connects the admissible sets of a general frame with its
    intuitionistic order and modal relation. The four conditions collected in
    [descriptive] are used to recover worlds from algebraic data. Two useful
    consequences are that admissible sets determine the order and that a
    world is determined by its cluster and its modal successors. *)

From Stdlib Require Import List Classical_Prop.
From Kripke Require Import kripke_sem.
From Algebra.General_frames Require Import general_frames.

Import ListNotations.

(** ** Order separation and saturation

    A cluster consists of worlds mutually reachable in the preorder. Every
    admissible set is constant on each cluster by persistence. D1 supplies an
    admissible set separating [x] from [y] whenever [x] is not below [y].
    D2 requires each set of modal successors to be a union of clusters. *)

Definition cluster {F : frame} (x y : @nodes F) : Prop :=
  @ireachable F x y /\ @ireachable F y x.

Definition saturated {F : frame} (U : @nodes F -> Prop) : Prop :=
  forall x y, U x -> cluster x y -> U y.

Definition condition_D1 {F : frame} (G : general_frame F) : Prop :=
  forall x y, ~ @ireachable F x y ->
    exists U, admissible G U /\ U x /\ ~ U y.

Definition condition_D2 (F : frame) : Prop :=
  forall x, saturated (@mreachable F x).

(** ** Compactness for signed admissible sets

    The subbasic clopens are the admissible sets and their complements.
    A signed test asks for membership in one of these sets. D3 gives a
    world satisfying all tests whenever each finite list of them has a
    common witness. The empty list is included. *)

Definition signed_set (F : frame) := ((@nodes F -> Prop) * bool)%type.

Definition test_holds {F : frame} (t : signed_set F) (x : @nodes F) : Prop :=
  if snd t then fst t x else ~ fst t x.

Definition finite_satisfiable {F : frame} (T : signed_set F -> Prop) : Prop :=
  forall ts : list (signed_set F),
    (forall t, In t ts -> T t) ->
    exists x, forall t, In t ts -> test_holds t x.

Definition condition_D3 {F : frame} (G : general_frame F) : Prop :=
  forall T : signed_set F -> Prop,
    (forall t, T t -> admissible G (fst t)) ->
    finite_satisfiable T ->
    exists x, forall t, T t -> test_holds t x.

(** ** Realising a prescribed set of successors

    For each admissible set [V], compatibility with [x] imposes two
    requirements on a proposed successor set. If [x] belongs to the box
    of [V], every proposed successor must lie in [V]. If [x] belongs to
    the diamond of [V], at least one must lie in [V]. D4 realises a
    saturated compatible set as the successors of a unique world in the
    cluster of [x]. *)

Definition compatible_tail {F : frame} (G : general_frame F)
    (x : @nodes F) (U : @nodes F -> Prop) : Prop :=
  (forall V, admissible G V -> set_box F V x -> forall y, U y -> V y) /\
  (forall V, admissible G V -> set_diamond F V x ->
    exists y, U y /\ V y).

Definition condition_D4 {F : frame} (G : general_frame F) : Prop :=
  forall x U, saturated U -> compatible_tail G x U ->
    exists! y, cluster x y /\ forall z, @mreachable F y z <-> U z.

Record descriptive {F : frame} (G : general_frame F) : Prop := {
  descriptive_D1 : condition_D1 G;
  descriptive_D2 : condition_D2 F;
  descriptive_D3 : condition_D3 G;
  descriptive_D4 : condition_D4 G
}.

(** ** Recovering order and equality of worlds

    Under D1, [y] lies above [x] exactly when it belongs to every
    admissible set containing [x]. In particular the exploding world
    is greatest, since it belongs to every admissible set. *)

Lemma cluster_refl {F : frame} (x : @nodes F) : cluster x x.
Proof. split; apply ireach_refl. Qed.

Lemma cluster_sym {F : frame} (x y : @nodes F) :
  cluster x y -> cluster y x.
Proof. intros [Hxy Hyx]. split; assumption. Qed.

Lemma cluster_trans {F : frame} (x y z : @nodes F) :
  cluster x y -> cluster y z -> cluster x z.
Proof.
  intros [Hxy Hyx] [Hyz Hzy]. split; eapply ireach_tran; eassumption.
Qed.

Lemma admissible_saturated {F : frame} (G : general_frame F) U :
  admissible G U -> saturated U.
Proof.
  intros HU x y Hx [Hxy _]. eapply adm_up; eassumption.
Qed.

Lemma D1_order_characterisation {F : frame} (G : general_frame F) :
  condition_D1 G -> forall x y,
  @ireachable F x y <-> forall U, admissible G U -> U x -> U y.
Proof.
  intros HD1 x y. split.
  - intros Hxy U HU Hx. eapply adm_up; eassumption.
  - intro H. apply NNPP. intro Hnot.
    destruct (HD1 x y Hnot) as [U [HU [Hx Hny]]].
    apply Hny. apply H; assumption.
Qed.

Lemma D1_expl_greatest {F : frame} (G : general_frame F) :
  condition_D1 G -> forall x, @ireachable F x (@expl F).
Proof.
  intros HD1 x. apply (proj2 (D1_order_characterisation G HD1 x (@expl F))).
  intros U HU _. exact (adm_expl G U HU).
Qed.

Lemma principal_upset_as_intersection {F : frame} (G : general_frame F) :
  condition_D1 G -> forall x y,
  @ireachable F x y <-> forall U, admissible G U -> U x -> U y.
Proof. apply D1_order_characterisation. Qed.

(** D2 makes the actual successor set of [x] saturated. Two worlds in
    its cluster with this same successor set must coincide by uniqueness
    in D4. *)

Lemma D4_extensionality {F : frame} (G : general_frame F) :
  condition_D2 F -> condition_D4 G ->
  forall x y, cluster x y ->
    (forall z, @mreachable F x z <-> @mreachable F y z) -> x = y.
Proof.
  intros HD2 HD4 x y Hcluster Htail.
  assert (Hcompat : compatible_tail G x (@mreachable F x)).
  { split.
    - intros V HV Hbox z Hxz. exact (Hbox x (@ireach_refl F x) z Hxz).
    - intros V HV Hdiamond. exact (Hdiamond x (@ireach_refl F x)). }
  destruct (HD4 x (@mreachable F x) (HD2 x) Hcompat) as [z [Hz Hunique]].
  assert (Hx : cluster x x /\ forall u, @mreachable F x u <-> @mreachable F x u).
  { split; [apply cluster_refl | intro u; reflexivity]. }
  assert (Hy : cluster x y /\ forall u, @mreachable F y u <-> @mreachable F x u).
  { split; [exact Hcluster | intro u; symmetry; apply Htail]. }
  transitivity z; [symmetry; apply Hunique; exact Hx | apply Hunique; exact Hy].
Qed.
