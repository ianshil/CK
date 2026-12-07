(** * General frames and their CK-algebras

    A general frame specifies which sets of worlds may serve as the values
    of propositional variables. These admissible sets form a CK-algebra.
    The main result, [general_algebra_truth], says that evaluating a formula
    in this algebra gives exactly the set of worlds that force it. Taking
    all admissible valuations gives the equivalence of general-frame and
    algebraic validity in [general_valid_iff_alg_valid]. *)

From Stdlib Require Import
  Logic.FunctionalExtensionality Logic.PropExtensionality.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra.

(** ** Operations on truth sets

    The forcing clauses for CK give operations on sets of worlds. Bottom
    is the singleton consisting of the exploding world, since this is
    exactly where falsity is forced. Both modal clauses look at every
    intuitionistic extension of the current world. At each such extension,
    box requires all modal successors to lie in the given set, and diamond
    requires at least one. The diamond witness may vary with the extension. *)

Definition set_top (F : frame) : @nodes F -> Prop := fun _ => True.

Definition set_bot (F : frame) : @nodes F -> Prop := fun x => x = @expl F.

Definition set_meet (F : frame) (U V : @nodes F -> Prop) : @nodes F -> Prop :=
  fun x => U x /\ V x.

Definition set_join (F : frame) (U V : @nodes F -> Prop) : @nodes F -> Prop :=
  fun x => U x \/ V x.

Definition set_imp (F : frame) (U V : @nodes F -> Prop) : @nodes F -> Prop :=
  fun x => forall y, @ireachable F x y -> U y -> V y.

Definition set_box (F : frame) (U : @nodes F -> Prop) : @nodes F -> Prop :=
  fun x => forall y, @ireachable F x y ->
    forall z, @mreachable F y z -> U z.
    
Definition set_diamond (F : frame) (U : @nodes F -> Prop) : @nodes F -> Prop :=
  fun x => forall y, @ireachable F x y ->
    exists z, @mreachable F y z /\ U z.

(** A general frame chooses a family of sets closed under these operations.
    Each member is upward closed for intuitionistic reachability and contains
    the exploding world. Thus it obeys the same two conditions as the truth
    set of a propositional variable in a Kripke model. *)

Record general_frame (F : frame) := {
  admissible : (@nodes F -> Prop) -> Prop;
  adm_ext : forall U V, (forall x, U x <-> V x) ->
    admissible U -> admissible V;
  adm_up : forall U, admissible U ->
    forall x y, @ireachable F x y -> U x -> U y;
  adm_expl : forall U, admissible U -> U (@expl F);
  adm_top : admissible (set_top F);
  adm_bot : admissible (set_bot F);
  adm_meet : forall U V, admissible U -> admissible V ->
    admissible (set_meet F U V);
  adm_join : forall U V, admissible U -> admissible V ->
    admissible (set_join F U V);
  adm_imp : forall U V, admissible U -> admissible V ->
    admissible (set_imp F U V);
  adm_box : forall U, admissible U -> admissible (set_box F U);
  adm_diamond : forall U, admissible U -> admissible (set_diamond F U)
}.

Arguments admissible {F} _ _.
Arguments adm_ext {F} _ _ _ _ _.
Arguments adm_up {F} _ _ _ _ _ _ _.
Arguments adm_expl {F} _ _ _.
Arguments adm_top {F} _.
Arguments adm_bot {F} _.
Arguments adm_meet {F} _ _ _ _ _.
Arguments adm_join {F} _ _ _ _ _.
Arguments adm_imp {F} _ _ _ _ _.
Arguments adm_box {F} _ _ _.
Arguments adm_diamond {F} _ _ _.

(** ** The CK-algebra of admissible sets

    An element of the algebra is a set together with its proof of
    admissibility. The order is inclusion. The closure conditions above
    let us equip the result of each set operation with its own proof of
    admissibility. *)

Definition admissible_set {F : frame} (G : general_frame F) : Type :=
  { U : @nodes F -> Prop | admissible G U }.

Definition aset_holds {F : frame} {G : general_frame F}
    (U : admissible_set G) : @nodes F -> Prop := proj1_sig U.

Lemma aset_admissible {F : frame} {G : general_frame F}
    (U : admissible_set G) : admissible G (aset_holds U).
Proof. exact (proj2_sig U). Qed.

(** To prove equality of algebra elements it suffices to check membership
    at each world. Functional and propositional extensionality identify the
    predicates, and proof irrelevance identifies their admissibility proofs. *)

Lemma admissible_set_ext {F : frame} {G : general_frame F}
    (U V : admissible_set G) :
  (forall x, aset_holds U x <-> aset_holds V x) -> U = V.
Proof.
  destruct U as [U HU], V as [V HV]. cbn [aset_holds]. intro H.
  assert (Heq : U = V).
  { apply functional_extensionality. intro x.
    apply propositional_extensionality. apply H. }
  subst V. assert (HU = HV) by apply PropExtensionality.proof_irrelevance.
  subst HV. reflexivity.
Qed.

Definition aset_le {F : frame} {G : general_frame F}
    (U V : admissible_set G) : Prop :=
  forall x, aset_holds U x -> aset_holds V x.

Definition aset_top {F : frame} (G : general_frame F) : admissible_set G :=
  exist _ (set_top F) (adm_top G).
Definition aset_bot {F : frame} (G : general_frame F) : admissible_set G :=
  exist _ (set_bot F) (adm_bot G).
Definition aset_meet {F : frame} {G : general_frame F}
    (U V : admissible_set G) : admissible_set G :=
  exist _ (set_meet F (aset_holds U) (aset_holds V))
    (adm_meet G _ _ (aset_admissible U) (aset_admissible V)).
Definition aset_join {F : frame} {G : general_frame F}
    (U V : admissible_set G) : admissible_set G :=
  exist _ (set_join F (aset_holds U) (aset_holds V))
    (adm_join G _ _ (aset_admissible U) (aset_admissible V)).
Definition aset_imp {F : frame} {G : general_frame F}
    (U V : admissible_set G) : admissible_set G :=
  exist _ (set_imp F (aset_holds U) (aset_holds V))
    (adm_imp G _ _ (aset_admissible U) (aset_admissible V)).
Definition aset_box {F : frame} {G : general_frame F}
    (U : admissible_set G) : admissible_set G :=
  exist _ (set_box F (aset_holds U)) (adm_box G _ (aset_admissible U)).
Definition aset_diamond {F : frame} {G : general_frame F}
    (U : admissible_set G) : admissible_set G :=
  exist _ (set_diamond F (aset_holds U))
    (adm_diamond G _ (aset_admissible U)).

(** Two features of the CK-algebra proof come directly from forcing.
    Upward closure gives the adjunction between meet and implication.
    For the mixed box-diamond law, the successor supplied by diamond also
    satisfies the boxed requirement, so it belongs to the intersection. *)

Definition general_algebra {F : frame} (G : general_frame F) : ck_algebra.
Proof.
  refine {| alg_carrier := admissible_set G;
    alg_le := aset_le;
    alg_top := aset_top G;
    alg_bot := aset_bot G;
    alg_meet := aset_meet;
    alg_join := aset_join;
    alg_imp := aset_imp;
    alg_box := aset_box;
    alg_diamond := aset_diamond |}.
  - intros U x Hx. exact Hx.
  - intros U V W HUV HVW x Hx. exact (HVW x (HUV x Hx)).
  - intros U V HUV HVU. apply admissible_set_ext. intro x. split; auto.
  - intros U x Hx. change (x = @expl F) in Hx. subst x.
    exact (adm_expl G _ (aset_admissible U)).
  - intros U x Hx. exact I.
  - intros U V x Hx. exact (proj1 Hx).
  - intros U V x Hx. exact (proj2 Hx).
  - intros U V W HUV HUW x Hx. split; [apply HUV | apply HUW]; exact Hx.
  - intros U V x Hx. left. exact Hx.
  - intros U V x Hx. right. exact Hx.
  - intros U V W HUW HVW x [Hx | Hx]; [apply HUW | apply HVW]; exact Hx.
  - intros U V W. split.
    + intros H x Hx y Hxy Hy. apply H. split; [|exact Hy].
      exact (adm_up G _ (aset_admissible U) x y Hxy Hx).
    + intros H x [Hx Hy]. exact (H x Hx x (@ireach_refl F x) Hy).
  - apply admissible_set_ext. intro x. split; [intros _; exact I |].
    intros _ y Hxy z Hyz. exact I.
  - intros U V. apply admissible_set_ext. intro x. split.
    + intro H. split; intros y Hxy z Hyz;
        specialize (H y Hxy z Hyz); [exact (proj1 H) | exact (proj2 H)].
    + intros [HU HV] y Hxy z Hyz. split.
      * exact (HU y Hxy z Hyz).
      * exact (HV y Hxy z Hyz).
  - intros U V x H y Hxy. destruct (H y Hxy) as [z [Hyz Hz]].
    exists z. split; [exact Hyz | left; exact Hz].
  - intros U V x [Hbox Hdiamond] y Hxy.
    destruct (Hdiamond y Hxy) as [z [Hyz Hz]].
    exists z. split; [exact Hyz |].
    split; [exact (Hbox y Hxy z Hyz) | exact Hz].
Defined.

(** ** The full general frame and the complex algebra

    Every CK-frame has a full general frame whose admissible sets are all
    the upsets containing the exploding world. Closure under the operations
    follows from the frame laws. For diamond at the exploding world, its
    only intuitionistic extension is itself, and its modal self-loop
    supplies the witness. The algebra of this full general frame is the
    complex algebra of [F]. *)

Definition upset_with_explosion (F : frame) (U : @nodes F -> Prop) : Prop :=
  (forall x y, @ireachable F x y -> U x -> U y) /\ U (@expl F).

Definition full_general_frame (F : frame) : general_frame F.
Proof.
  refine {| admissible := upset_with_explosion F |}.
  - intros U V Hiff [Hup He]. split.
    + intros x y Hxy Hx. apply (proj1 (Hiff y)).
      apply (Hup x y Hxy). apply (proj2 (Hiff x)). exact Hx.
    + apply (proj1 (Hiff _)). exact He.
  - intros U [Hup He]. exact Hup.
  - intros U [Hup He]. exact He.
  - split; unfold set_top; auto.
  - split.
    + intros x y Hxy Hx. unfold set_bot in *. subst x.
      exact (@ireach_expl F y Hxy).
    + reflexivity.
  - intros U V [HU HeU] [HV HeV]. split.
    + intros x y Hxy [HxU HxV]. split; [eapply HU | eapply HV]; eassumption.
    + split; assumption.
  - intros U V [HU HeU] [HV HeV]. split.
    + intros x y Hxy [HxU | HxV]; [left; eapply HU | right; eapply HV]; eassumption.
    + left. exact HeU.
  - intros U V [HU HeU] [HV HeV]. split.
    + intros x y Hxy H z Hyz Hz.
      exact (H z (@ireach_tran F x y z Hxy Hyz) Hz).
    + intros y Hey Hy. apply ireach_expl in Hey. subst y. exact HeV.
  - intros U [HU HeU]. split.
    + intros x y Hxy H z Hyz t Hzt.
      exact (H z (@ireach_tran F x y z Hxy Hyz) t Hzt).
    + intros y Hey z Hyz. apply ireach_expl in Hey. subst y.
      apply mreach_expl in Hyz. subst z. exact HeU.
  - intros U [HU HeU]. split.
    + intros x y Hxy H z Hyz.
      exact (H z (@ireach_tran F x y z Hxy Hyz)).
    + intros y Hey. apply ireach_expl in Hey. subst y.
      exists (@expl F). split; [apply mreach_expl; reflexivity | exact HeU].
Defined.

Definition complex_algebra (F : frame) : ck_algebra :=
  general_algebra (full_general_frame F).

(** ** Admissible valuations and the truth lemma

    A valuation assigns an admissible set to each variable. Reading set
    membership as atomic forcing gives a Kripke model on the underlying
    frame. Closure under the connectives then ensures that the truth set
    of every formula is admissible, as [forces_admissible] shows. *)

Definition general_valuation {F : frame} (G : general_frame F) : Type :=
  nat -> admissible_set G.

Definition general_model {F : frame} {G : general_frame F}
    (V : general_valuation G) : model.
Proof.
  refine {| fra := F; val := fun x p => aset_holds (V p) x |}.
  - intros x y Hxy p Hx.
    exact (adm_up G _ (aset_admissible (V p)) x y Hxy Hx).
  - intro p. exact (adm_expl G _ (aset_admissible (V p))).
Defined.

Definition general_valid {F : frame} (G : general_frame F) (φ : form) : Prop :=
  forall V : general_valuation G, mvalid (general_model V) φ.

Theorem forces_admissible {F : frame} (G : general_frame F)
    (V : general_valuation G) (φ : form) :
  admissible G (fun x => forces (general_model V) x φ).
Proof.
  induction φ; cbn [forces].
  - exact (aset_admissible (V n)).
  - exact (adm_bot G).
  - exact (adm_meet G _ _ IHφ1 IHφ2).
  - exact (adm_join G _ _ IHφ1 IHφ2).
  - exact (adm_imp G _ _ IHφ1 IHφ2).
  - exact (adm_box G _ IHφ).
  - exact (adm_diamond G _ IHφ).
Qed.

(** The same valuation can now be read in two ways. On the algebraic side
    it evaluates [φ] to an admissible set. On the Kripke side it tells us
    whether a world forces [φ]. The induction identifies membership in
    that set with forcing at each world. *)

Theorem general_algebra_truth {F : frame} (G : general_frame F)
    (V : general_valuation G) (φ : form) :
  forall x, aset_holds (alg_eval (general_algebra G) V φ) x <->
    forces (general_model V) x φ.
Proof.
  induction φ; intro x.
  - reflexivity.
  - reflexivity.
  - change ((aset_holds (alg_eval (general_algebra G) V φ1) x /\
      aset_holds (alg_eval (general_algebra G) V φ2) x) <->
      (forces (general_model V) x φ1 /\ forces (general_model V) x φ2)).
    rewrite IHφ1, IHφ2. reflexivity.
  - change ((aset_holds (alg_eval (general_algebra G) V φ1) x \/
      aset_holds (alg_eval (general_algebra G) V φ2) x) <->
      (forces (general_model V) x φ1 \/ forces (general_model V) x φ2)).
    rewrite IHφ1, IHφ2. reflexivity.
  - change ((forall y, @ireachable F x y ->
      aset_holds (alg_eval (general_algebra G) V φ1) y ->
      aset_holds (alg_eval (general_algebra G) V φ2) y) <->
      forall y, @ireachable F x y ->
      forces (general_model V) y φ1 -> forces (general_model V) y φ2).
    split; intros H y Hxy Hy.
    + apply (proj1 (IHφ2 y)). apply (H y Hxy).
      apply (proj2 (IHφ1 y)). exact Hy.
    + apply (proj2 (IHφ2 y)). apply (H y Hxy).
      apply (proj1 (IHφ1 y)). exact Hy.
  - change ((forall y, @ireachable F x y -> forall z, @mreachable F y z ->
      aset_holds (alg_eval (general_algebra G) V φ) z) <->
      forall y, @ireachable F x y -> forall z, @mreachable F y z ->
      forces (general_model V) z φ).
    split; intros H y Hxy z Hyz.
    + apply (proj1 (IHφ z)). exact (H y Hxy z Hyz).
    + apply (proj2 (IHφ z)). exact (H y Hxy z Hyz).
  - change ((forall y, @ireachable F x y -> exists z, @mreachable F y z /\
      aset_holds (alg_eval (general_algebra G) V φ) z) <->
      forall y, @ireachable F x y -> exists z, @mreachable F y z /\
      forces (general_model V) z φ).
    split; intros H y Hxy; destruct (H y Hxy) as [z [Hyz Hz]];
      exists z; split; [exact Hyz | |exact Hyz |].
    + apply (proj1 (IHφ z)). exact Hz.
    + apply (proj2 (IHφ z)). exact Hz.
Qed.

(** For a fixed valuation, a formula is true at every world exactly when
    its algebraic value is top, the set of all worlds. Quantifying over
    admissible valuations gives the equivalence of the two validities. *)

Theorem general_valid_iff_alg_valid {F : frame} (G : general_frame F)
    (φ : form) : general_valid G φ <-> alg_valid (general_algebra G) φ.
Proof.
  split.
  - intros H V. apply admissible_set_ext. intro x. split.
    + intros _. exact I.
    + intros _. apply (proj2 (general_algebra_truth G V φ x)). exact (H V x).
  - intros H V x. apply (proj1 (general_algebra_truth G V φ x)).
    rewrite (H V). exact I.
Qed.

(** ** Recovering validity on the underlying Kripke frame

    In an ordinary Kripke model, the truth set of each variable is already
    an upset containing the exploding world. Its valuation therefore belongs
    to the full general frame, and the induced model recovers the original
    one. Hence a frame and its complex algebra validate exactly the same
    formulas, as stated in [complex_algebra_validity]. *)

Definition model_general_valuation (M : model) :
    general_valuation (full_general_frame (@fra M)).
Proof.
  intro p. refine (exist _ (fun x => @val M x p) _).
  split.
  - intros x y Hxy Hx. exact (@persist M x y Hxy p Hx).
  - exact (@val_expl M p).
Defined.

Lemma general_model_model_valuation (M : model) :
  general_model (model_general_valuation M) = M.
Proof.
  destruct M as [F V Hup He].
  cbv [general_model model_general_valuation aset_holds full_general_frame].
  f_equal; apply PropExtensionality.proof_irrelevance.
Qed.

Theorem full_general_valid_iff_fvalid (F : frame) (φ : form) :
  general_valid (full_general_frame F) φ <-> fvalid F φ.
Proof.
  split.
  - intros H M Hframe. subst F.
    rewrite <- (general_model_model_valuation M).
    apply H.
  - intros H V x. exact (H (general_model V) eq_refl x).
Qed.

Corollary complex_algebra_validity (F : frame) (φ : form) :
  alg_valid (complex_algebra F) φ <-> fvalid F φ.
Proof.
  unfold complex_algebra.
  rewrite <- general_valid_iff_alg_valid. apply full_general_valid_iff_fvalid.
Qed.
