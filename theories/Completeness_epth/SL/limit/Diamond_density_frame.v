From Stdlib Require Import Ensembles Logic.Classical_Prop.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Complepth Require Import general_epth_completeness.
From Complepth.SL.limit Require Import Diamond_density_algebra.
From Complepth.SL.limit Require Import Diamond_density_interpretation Diamond_density_classification.

(** * Intuitionistic futures of a world over a point

    An ep-theory lies over x when its prime theory is the theory of x.
    Boolean negation makes this point theory maximal among proper closed
    theories. Thus every intuitionistic future either lies over the same
    point, possibly with a different forbidden set, or is the exploding
    world. *)

Local Abbreviation world := (ep_theory density_axioms).
Local Abbreviation theory := (pt density_axioms).

Lemma density_box_inverse x :
  box_inverse (density_point_theory x) = (fun A => forall y, density_eval A y).
Proof. reflexivity. Qed.

Lemma density_point_maximal x D :
  closed density_axioms D -> ~ D ⊥ -> Included _ (density_point_theory x) D ->
  D = density_point_theory x.
Proof.
  intros Hclosed Hproper Hinc. apply Extensionality_Ensembles. split; [|exact Hinc].
  intros A HA. apply NNPP. intro Hnot. apply Hproper, Hclosed.
  apply (MP _ _ A); apply Id; [apply (Hinc (¬ A)); exact Hnot | exact HA].
Qed.

Lemma density_futures x (s t : world) : theory s = density_point_theory x ->
  (cireach density_axioms s t <->
   theory t = density_point_theory x \/ t = cexpl density_axioms).
Proof.
  intro Hs. unfold cireach. rewrite Hs. split.
  - intro Hinc. destruct (classic (theory t ⊥)) as [Hbot | Hproper].
    + right. apply pt_bot_expl, Hbot.
    + left. apply density_point_maximal; [apply pt_closed | exact Hproper | exact Hinc].
  - intros [Ht | ->].
    + rewrite Ht. intros A HA. exact HA.
    + intros A HA. exact I.
Qed.

(** * Modal successors and the forbidden set

    Diamond of bottom fails at every point, which rules out an exploding
    modal successor. The box requirements put all globally true formulas
    in the successor's theory, so the classification theorem identifies
    it with the theory of some y. A world over y is accessible exactly
    when every formula forbidden at the source is false at y. *)

Lemma density_modal_successors x (s t : world) : theory s = density_point_theory x ->
  (cmreach density_axioms s t <->
   exists y, theory t = density_point_theory y /\
     forall A, uds density_axioms s A -> ~ density_eval A y).
Proof.
  intro Hs. split.
  - intro Hst.
    assert (Hproper : ~ theory t ⊥).
    { intro Hbot. apply pt_bot_expl in Hbot. subst t.
      pose proof (empty_uds_diam_bot density_axioms s
        (proj1 (cmreach_expl_iff density_axioms s) Hst)) as H.
      rewrite Hs in H. exact (density_diamond_bottom x H). }
    destruct Hst as [Hbox Havoid]. rewrite Hs, density_box_inverse in Hbox.
    destruct (density_classify (theory t) (pt_closed density_axioms t)
      (pt_prime density_axioms t) Hproper Hbox) as [y Hy].
    assert (Ht : theory t = density_point_theory y).
    { apply Extensionality_Ensembles. split; intros A HA; apply Hy, HA. }
    exists y. split; [exact Ht |]. rewrite Ht in Havoid. exact Havoid.
  - intros [y [Ht Havoid]]. split.
    + rewrite Hs, density_box_inverse, Ht. intros A HA. apply HA.
    + rewrite Ht. exact Havoid.
Qed.
