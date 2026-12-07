(** * Representing a CK-algebra by sets of segments

    Each element [a] represents the set [theta a] of segments whose head
    contains [a]. The main result, [algebra_segment_representation], identifies
    the algebra with the algebra of admissible sets on this frame. It gives
    an interpretation of every algebraic valuation as a Kripke model. *)

From Stdlib Require Import Classical_Prop FunctionalExtensionality
  PropExtensionality.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra prime_filters.
From Algebra.General_frames Require Import general_frames.

(** ** Segments and their frame

    A segment has a prime filter as its head and a family of prime filters
    as its tail. Box constrains every filter in the tail, while each
    diamond in the head needs a witness in the tail. These conditions
    allow arbitrary tails satisfying them, including tails containing
    the improper filter. *)

Record alg_segment (A : ck_algebra) := {
  seg_head : prime_filter A;
  seg_tail : prime_filter A -> Prop;
  seg_box : forall a, pf_holds seg_head (alg_box a) ->
    forall q, seg_tail q -> pf_holds q a;
  seg_diamond : forall a, pf_holds seg_head (alg_diamond a) ->
    exists q, seg_tail q /\ pf_holds q a
}.

Arguments seg_head {A} _.
Arguments seg_tail {A} _ _.
Arguments seg_box {A} _ _ _ _ _.
Arguments seg_diamond {A} _ _ _.

Lemma segment_extensionality {A : ck_algebra} (s t : alg_segment A) :
  seg_head s = seg_head t ->
  (forall p, seg_tail s p <-> seg_tail t p) -> s = t.
Proof.
  destruct s as [p U HU HU'], t as [q V HV HV']; cbn.
  intros Hhead Htail. subst q.
  assert (U = V) by (apply functional_extensionality; intro r;
    apply propositional_extensionality; apply Htail).
  subst V. f_equal; apply PropExtensionality.proof_irrelevance.
Qed.

Definition trivial_segment {A : ck_algebra} (p : prime_filter A) : alg_segment A.
Proof.
  refine {| seg_head := p; seg_tail := fun q => q = improper_pf A |}.
  - intros a Ha q Hq. subst q. exact I.
  - intros a Ha. exists (improper_pf A). split; [reflexivity | exact I].
Defined.

Definition exploding_segment (A : ck_algebra) : alg_segment A :=
  trivial_segment (improper_pf A).

Lemma segment_improper_expl {A : ck_algebra} (s : alg_segment A) :
  seg_head s = improper_pf A -> s = exploding_segment A.
Proof.
  intro Hhead. apply segment_extensionality; [exact Hhead |].
  intro q. change (seg_tail s q <-> q = improper_pf A). split.
  - intro Hq. apply pf_bot_improper.
    eapply seg_box; [rewrite Hhead; exact I | exact Hq].
  - intro Hq. subst q.
    assert (Hd : pf_holds (seg_head s) (alg_diamond alg_bot))
      by (rewrite Hhead; exact I).
    destruct (seg_diamond s alg_bot Hd) as [r [Hr Hbot]].
    rewrite (pf_bot_improper r Hbot) in Hr. exact Hr.
Qed.

(** The intuitionistic order compares heads by inclusion. A modal step
    from [s] to [t] means that the head of [t] belongs to the tail of [s]. *)

Definition segment_le {A : ck_algebra} (s t : alg_segment A) : Prop :=
  forall a, pf_holds (seg_head s) a -> pf_holds (seg_head t) a.

Definition segment_rel {A : ck_algebra} (s t : alg_segment A) : Prop :=
  seg_tail s (seg_head t).

Definition segment_frame (A : ck_algebra) : frame.
Proof.
  refine {| nodes := alg_segment A; expl := exploding_segment A;
    ireachable := segment_le; mreachable := segment_rel |}.
  - intros s a Ha. exact Ha.
  - intros s t u Hst Htu a Ha. apply Htu, Hst. exact Ha.
  - intros s Hs. apply segment_improper_expl, pf_extensionality.
    intro a. split; [intro H; exact I | intro H; apply Hs; exact I].
  - intro s. split.
    + intro H. apply segment_improper_expl. exact H.
    + intro H. subst s. reflexivity.
Defined.

(** ** The algebraic operations as operations on sets

    Testing membership in the head gives the clauses for top, bottom,
    meet and join directly. For implication, a prime-filter witness to a
    missing implication becomes an intuitionistic extension whose head
    contains the antecedent and omits the consequent. *)

Definition theta {A : ck_algebra} (a : alg_carrier A)
    (s : alg_segment A) : Prop := pf_holds (seg_head s) a.

Lemma theta_top {A : ck_algebra} (s : alg_segment A) : theta alg_top s.
Proof. apply pf_top. Qed.

Lemma theta_bot {A : ck_algebra} (s : alg_segment A) :
  theta alg_bot s <-> s = exploding_segment A.
Proof.
  split.
  - intro H. apply segment_improper_expl, pf_bot_improper. exact H.
  - intro H. subst s. exact I.
Qed.

Lemma theta_meet {A : ck_algebra} (a b : alg_carrier A) (s : alg_segment A) :
  theta (alg_meet a b) s <-> theta a s /\ theta b s.
Proof.
  split.
  - intro H. split; eapply pf_up; [apply alg_meet_le_l | exact H |
      apply alg_meet_le_r | exact H].
  - intros [Ha Hb]. apply pf_meet; assumption.
Qed.

Lemma theta_join {A : ck_algebra} (a b : alg_carrier A) (s : alg_segment A) :
  theta (alg_join a b) s <-> theta a s \/ theta b s.
Proof.
  split; [apply pf_prime |]. intros [Ha | Hb]; eapply pf_up;
    [apply alg_le_join_l | exact Ha | apply alg_le_join_r | exact Hb].
Qed.

Lemma theta_imp {A : ck_algebra} (a b : alg_carrier A) (s : alg_segment A) :
  theta (alg_imp a b) s <->
  set_imp (segment_frame A) (theta a) (theta b) s.
Proof.
  split.
  - intros Himp t Hst Ha.
    assert (Hi : pf_holds (seg_head t) (alg_imp a b)) by (apply Hst; exact Himp).
    eapply pf_up.
    + apply (proj2 (alg_imp_adjoint (alg_imp a b) a b)). apply alg_le_refl.
    + apply pf_meet; assumption.
  - intro H. apply NNPP. intro Hnot.
    destruct (prime_filter_implication_witness (seg_head s) a b Hnot)
      as [q [Hsq [Ha Hnb]]].
    apply Hnb. exact (H (trivial_segment q) Hsq Ha).
Qed.

(** For a missing box, a single successor omitting [a] refutes the box
    clause. For a missing diamond we need an intuitionistic extension
    all of whose successors omit [a]. The two constructions below keep
    the head fixed and choose tails that give the respective witnesses. *)

Definition two_tail_segment {A : ck_algebra} (p q : prime_filter A)
    (Hq : forall a, pf_holds p (alg_box a) -> pf_holds q a) : alg_segment A.
Proof.
  refine {| seg_head := p; seg_tail := fun r => r = improper_pf A \/ r = q |}.
  - intros a Ha r [Hr | Hr]; subst r; [exact I | apply Hq; exact Ha].
  - intros a Ha. exists (improper_pf A). split; [left; reflexivity | exact I].
Defined.

Lemma theta_box {A : ck_algebra} (a : alg_carrier A) (s : alg_segment A) :
  theta (alg_box a) s <-> set_box (segment_frame A) (theta a) s.
Proof.
  split.
  - intros Hbox t Hst u Htu. eapply seg_box; [apply Hst; exact Hbox | exact Htu].
  - intro H. apply NNPP. intro Hnot.
    destruct (box_prime_witness (seg_head s) a Hnot) as [q [Hq Hna]].
    apply Hna.
    exact (H (two_tail_segment (seg_head s) q Hq) (fun c Hc => Hc)
      (trivial_segment q) (or_intror eq_refl)).
Qed.

Definition avoiding_segment {A : ck_algebra} (p : prime_filter A)
    (a : alg_carrier A) (Hnot : ~ pf_holds p (alg_diamond a)) : alg_segment A.
Proof.
  refine {| seg_head := p;
    seg_tail := fun q => (forall c, pf_holds p (alg_box c) -> pf_holds q c) /\
      ~ pf_holds q a |}.
  - intros c Hc q [Hq _]. apply Hq. exact Hc.
  - intros b Hb.
    destruct (diamond_prime_witness p a b Hb Hnot) as [q [Hq [Hqb Hqa]]].
    exists q. split; [split; assumption | exact Hqb].
Defined.

Lemma theta_diamond {A : ck_algebra} (a : alg_carrier A) (s : alg_segment A) :
  theta (alg_diamond a) s <-> set_diamond (segment_frame A) (theta a) s.
Proof.
  split.
  - intros Hdiamond t Hst.
    destruct (seg_diamond t a (Hst _ Hdiamond)) as [q [Hq Hqa]].
    exists (trivial_segment q). split; assumption.
  - intro H. apply NNPP. intro Hnot.
    destruct (H (avoiding_segment (seg_head s) a Hnot) (fun c Hc => Hc))
      as [t [Ht Ha]].
    exact (proj2 Ht Ha).
Qed.

(** ** The representation isomorphism

    Prime-filter separation makes [theta] reflect the algebraic order and
    therefore distinguish distinct elements. We take its image as the
    family of admissible sets. The preceding operation laws give closure,
    and each admissible set now has a unique algebra representative. *)

Theorem theta_order {A : ck_algebra} (a b : alg_carrier A) :
  alg_le a b <-> forall s : alg_segment A, theta a s -> theta b s.
Proof.
  split.
  - intros Hab s Ha. eapply pf_up; eassumption.
  - intro H. apply NNPP. intro Hnot.
    destruct (prime_filter_separation a b Hnot) as [p [Ha Hnb]].
    apply Hnb. exact (H (trivial_segment p) Ha).
Qed.

Theorem theta_injective {A : ck_algebra} (a b : alg_carrier A) :
  (forall s : alg_segment A, theta a s <-> theta b s) -> a = b.
Proof.
  intro H. apply alg_le_antisym; apply (proj2 (theta_order _ _));
    intros s Hs; [apply (proj1 (H s)) | apply (proj2 (H s))]; exact Hs.
Qed.

Definition segment_general_frame (A : ck_algebra) : general_frame (segment_frame A).
Proof.
  refine (@Build_general_frame (segment_frame A)
    (fun U => exists a : alg_carrier A, forall s, U s <-> theta a s)
    _ _ _ _ _ _ _ _ _ _).
  - intros U V HUV [a Ha]. exists a. intro s. rewrite <- Ha. symmetry. apply HUV.
  - intros U [a Ha] s t Hst Hs. apply (proj2 (Ha t)), Hst, (proj1 (Ha s)), Hs.
  - intros U [a Ha]. apply (proj2 (Ha _)). exact I.
  - exists alg_top. intro s. split; [intro H; apply theta_top | intro H; exact I].
  - exists alg_bot. intro s. symmetry. apply theta_bot.
  - intros U V [a Ha] [b Hb]. exists (alg_meet a b). intro s.
    rewrite theta_meet. unfold set_meet. rewrite Ha, Hb. reflexivity.
  - intros U V [a Ha] [b Hb]. exists (alg_join a b). intro s.
    rewrite theta_join. unfold set_join. rewrite Ha, Hb. reflexivity.
  - intros U V [a Ha] [b Hb]. exists (alg_imp a b). intro s.
    rewrite theta_imp. unfold set_imp. split; intros H t Hst Ht.
    + apply (proj1 (Hb t)), (H t Hst), (proj2 (Ha t)), Ht.
    + apply (proj2 (Hb t)), (H t Hst), (proj1 (Ha t)), Ht.
  - intros U [a Ha]. exists (alg_box a). intro s.
    rewrite theta_box. unfold set_box. split; intros H t Hst u Htu.
    + apply (proj1 (Ha u)), (H t Hst u Htu).
    + apply (proj2 (Ha u)), (H t Hst u Htu).
  - intros U [a Ha]. exists (alg_diamond a). intro s.
    rewrite theta_diamond. unfold set_diamond. split; intros H t Hst;
      destruct (H t Hst) as [u [Htu Hu]]; exists u; split; [exact Htu | | exact Htu |].
    + apply (proj1 (Ha u)). exact Hu.
    + apply (proj2 (Ha u)). exact Hu.
Defined.

(* A bijective, operation-preserving representation into the algebra of
   admissible sets.  No map between different segment frames is used. *)

Definition theta_admissible {A : ck_algebra} (a : alg_carrier A) :
    admissible_set (segment_general_frame A) :=
  exist _ (theta a) (ex_intro _ a (fun s => iff_refl _)).

Theorem theta_admissible_surjective {A : ck_algebra}
    (U : admissible_set (segment_general_frame A)) :
  exists a, theta_admissible a = U.
Proof.
  destruct U as [U [a Ha]]. exists a. unfold theta_admissible.
  assert (theta a = U) by (apply functional_extensionality; intro s;
    apply propositional_extensionality; symmetry; apply Ha).
  destruct H. f_equal; apply PropExtensionality.proof_irrelevance.
Qed.

Theorem theta_admissible_injective {A : ck_algebra} (a b : alg_carrier A) :
  theta_admissible a = theta_admissible b -> a = b.
Proof.
  intro H. apply theta_injective. intro s.
  change (aset_holds (theta_admissible a) s <-> aset_holds (theta_admissible b) s).
  rewrite H. reflexivity.
Qed.

Definition theta_hom (A : ck_algebra) :
    alg_hom A (general_algebra (segment_general_frame A)).
Proof.
  refine (@Build_alg_hom A (general_algebra (segment_general_frame A))
    (@theta_admissible A) _ _ _ _ _ _ _).
  - apply admissible_set_ext. intro s. split;
      [intro H; exact I | intro H; apply theta_top].
  - apply admissible_set_ext. intro s. apply theta_bot.
  - intros a b. apply admissible_set_ext. intro s. apply theta_meet.
  - intros a b. apply admissible_set_ext. intro s. apply theta_join.
  - intros a b. apply admissible_set_ext. intro s. apply theta_imp.
  - intro a. apply admissible_set_ext. intro s. apply theta_box.
  - intro a. apply admissible_set_ext. intro s. apply theta_diamond.
Defined.

Theorem algebra_segment_representation (A : ck_algebra) :
    alg_isomorphism A (general_algebra (segment_general_frame A)).
Proof.
  refine {| iso_hom := theta_hom A |}.
  - apply theta_admissible_injective.
  - apply theta_admissible_surjective.
Defined.

(** ** Truth and validity

    Applying [theta] to each variable translates an algebraic valuation
    into an admissible valuation. At a segment, forcing then amounts to
    membership of the formula's algebraic value in the head. *)

Theorem theta_truth (A : ck_algebra) (V : nat -> alg_carrier A)
    (φ : form) (s : alg_segment A) :
  forces (general_model (fun p => theta_admissible (V p))) s φ <->
  theta (alg_eval A V φ) s.
Proof.
  rewrite <- (general_algebra_truth (segment_general_frame A)
    (fun p => theta_admissible (V p)) φ s).
  change (aset_holds (alg_eval (general_algebra (segment_general_frame A))
    (fun p => hom_map (theta_hom A) (V p)) φ) s <-> theta (alg_eval A V φ) s).
  rewrite <- alg_hom_eval. reflexivity.
Qed.

Theorem algebra_segment_validity (A : ck_algebra) (φ : form) :
  alg_valid A φ <-> general_valid (segment_general_frame A) φ.
Proof.
  rewrite general_valid_iff_alg_valid.
  apply (alg_isomorphism_validity (algebra_segment_representation A)).
Qed.
