From Stdlib Require Import List Classical_Prop.
From Kripke Require Import kripke_sem.
From Algebra.General_frames Require Import general_frames descriptive_frames.

Import ListNotations.

(** * Signed closure and semi-descriptive frame conditions

    A signed constraint asks that a world belong to an admissible set
    or to its complement. The signed hull of [C] consists of the worlds
    satisfying every such constraint shared by all members of [C].
    The semi-descriptive frame conditions are from Definition 4.14 of
    Duality for Constructive Modal Logics (de Groot, Shillito and Clouston,
    arXiv:2601.03762v2). D2′ requires each set of modal successors to be
    closed in this sense.
    D4′ describes the successors of a representative of each preorder
    cluster using the admissible box constraints at the original world. *)

Definition signed_hull {F : frame} (G : general_frame F)
    (C : @nodes F -> Prop) (x : @nodes F) : Prop :=
  forall U, admissible G U ->
    ((forall z, C z -> U z) -> U x) /\
    ((forall z, C z -> ~ U z) -> ~ U x).

Definition signed_closed {F : frame} (G : general_frame F)
    (C : @nodes F -> Prop) : Prop :=
  forall x, C x <-> signed_hull G C x.

Definition condition_D2p {F : frame} (G : general_frame F) : Prop :=
  forall x, signed_closed G (@mreachable F x).

Definition condition_D4p {F : frame} (G : general_frame F) : Prop :=
  forall x, exists h, cluster x h /\
    forall y, @mreachable F h y <->
      forall U, admissible G U -> set_box F U x -> U y.

Record semi_descriptive {F : frame} (G : general_frame F) : Prop := {
  semi_D1 : condition_D1 G;
  semi_D2p : condition_D2p G;
  semi_D3 : condition_D3 G;
  semi_D4p : condition_D4p G
}.

(** In “Canonicity of Sahlqvist formulas” in Canonicity chronicles for
    constructive modal logics, de Groot, Padhiar and Shillito weaken D4′
    to D4†. The representative's modal successors together with the
    exploding world must meet the same description. Every admissible set
    contains that world, so D4′ implies D4†. *)

Definition condition_D4dagger {F : frame} (G : general_frame F) : Prop :=
  forall x, exists h, cluster x h /\
    forall y, (@mreachable F h y \/ y = @expl F) <->
      forall U, admissible G U -> set_box F U x -> U y.

Record semi_descriptive_dagger {F : frame} (G : general_frame F) : Prop := {
  dagger_D1 : condition_D1 G;
  dagger_D2p : condition_D2p G;
  dagger_D3 : condition_D3 G;
  dagger_D4dagger : condition_D4dagger G
}.

Lemma D4p_implies_D4dagger {F : frame} (G : general_frame F) :
  condition_D4p G -> condition_D4dagger G.
Proof.
  intros HD x. destruct (HD x) as [h [Hxh Htail]].
  exists h. split; [exact Hxh |]. intro y. split.
  - intros [Hy | ->] U HU Hbox.
    + exact (proj1 (Htail y) Hy U HU Hbox).
    + exact (adm_expl G U HU).
  - intro Hy. left. exact (proj2 (Htail y) Hy).
Qed.

Lemma semi_descriptive_to_dagger {F : frame} (G : general_frame F) :
  semi_descriptive G -> semi_descriptive_dagger G.
Proof.
  intro HS. constructor.
  - exact (semi_D1 G HS).
  - exact (semi_D2p G HS).
  - exact (semi_D3 G HS).
  - apply D4p_implies_D4dagger. exact (semi_D4p G HS).
Qed.

(** * Intersections of admissible sets

    [closed_admissible] describes sets that are intersections of admissible
    supersets. Such sets are upward closed, contain the exploding world,
    and are signed-closed. Signed closure also allows the empty set.
    Separation by an admissible superset gives closure under binary
    unions, and D1 gives closedness of principal upsets. *)

Definition closed_admissible {F : frame} (G : general_frame F)
    (C : @nodes F -> Prop) : Prop :=
  forall x, C x <-> forall U, admissible G U ->
    (forall z, C z -> U z) -> U x.

Lemma closed_admissible_ext {F : frame} (G : general_frame F)
    (C D : @nodes F -> Prop) :
  (forall x, C x <-> D x) -> closed_admissible G C -> closed_admissible G D.
Proof.
  intros Heq HC x. split; [intros Hx U HU Hsup; apply Hsup; exact Hx |].
  intro H. apply (proj1 (Heq x)), (proj2 (HC x)).
  intros U HU Hsup. apply H; [exact HU |].
  intros z Hz. apply Hsup, (proj2 (Heq z)), Hz.
Qed.

Lemma admissible_closed {F : frame} (G : general_frame F) C :
  admissible G C -> closed_admissible G C.
Proof.
  intros HC x. split; [intros Hx U HU Hsup; apply Hsup; exact Hx |].
  intro H. apply (H C HC). auto.
Qed.

Lemma closed_admissible_bot {F : frame} (G : general_frame F) :
  closed_admissible G (set_bot F).
Proof. apply admissible_closed, adm_bot. Qed.

Lemma closed_admissible_up {F : frame} (G : general_frame F) C :
  closed_admissible G C -> forall x y, @ireachable F x y -> C x -> C y.
Proof.
  intros HC x y Hxy Hx. apply (proj2 (HC y)). intros U HU Hsup.
  eapply adm_up; [exact HU | exact Hxy | apply Hsup; exact Hx].
Qed.

Lemma closed_admissible_expl {F : frame} (G : general_frame F) C :
  closed_admissible G C -> C (@expl F).
Proof.
  intro HC. apply (proj2 (HC _)). intros U HU _. exact (adm_expl G U HU).
Qed.

Lemma closed_admissible_signed {F : frame} (G : general_frame F) C :
  closed_admissible G C -> signed_closed G C.
Proof.
  intros HC x. split.
  - intros Hx U HU. split; intros H; exact (H x Hx).
  - intro H. apply (proj2 (HC x)). intros U HU Hsup.
    exact (proj1 (H U HU) Hsup).
Qed.

Lemma closed_admissible_separate {F : frame} (G : general_frame F) C :
  closed_admissible G C -> forall x, ~ C x ->
    exists U, admissible G U /\ (forall z, C z -> U z) /\ ~ U x.
Proof.
  intros HC x Hnx. apply NNPP. intro Hnone. apply Hnx, (proj2 (HC x)).
  intros U HU Hsup. apply NNPP. intro Hnot. apply Hnone.
  exists U. repeat split; assumption.
Qed.

Lemma closed_admissible_join {F : frame} (G : general_frame F) C D :
  closed_admissible G C -> closed_admissible G D ->
  closed_admissible G (set_join F C D).
Proof.
  intros HC HD x. split; [intros Hx U HU Hsup; exact (Hsup x Hx) |].
  intro H. destruct (classic (C x)) as [Hx | Hnx]; [left; exact Hx |].
  destruct (classic (D x)) as [Hx | Hnx']; [right; exact Hx |].
  destruct (closed_admissible_separate G C HC x Hnx) as [U [HU [HCU HnU]]].
  destruct (closed_admissible_separate G D HD x Hnx') as [V [HV [HDV HnV]]].
  destruct (H (set_join F U V) (adm_join G U V HU HV)) as [Hx | Hx].
  - intros z [Hz | Hz]; [left; apply HCU | right; apply HDV]; exact Hz.
  - contradiction.
  - contradiction.
Qed.

Lemma closed_admissible_principal_dagger {F : frame} (G : general_frame F) :
  semi_descriptive_dagger G -> forall w, closed_admissible G (@ireachable F w).
Proof.
  intros HS w x. split; [intros Hx U HU Hsup; exact (Hsup x Hx) |].
  intro H. apply (proj2 (D1_order_characterisation G (dagger_D1 G HS) w x)).
  intros U HU Hw. apply H; [exact HU |].
  intros z Hwz. eapply adm_up; eassumption.
Qed.

(** * Compactness for directed families of constraints

    If any two constraints have a common refinement in the family, any
    finite list of them has one as well. In a nonempty family, witnesses
    in a signed-closed set [C] for the individual constraints then give,
    by D3, a single world in [C] satisfying all of them. *)

Theorem signed_closed_directed_compact {F : frame} (G : general_frame F)
    (C : @nodes F -> Prop) (J : Type) (t : J -> signed_set F) :
  condition_D3 G -> signed_closed G C ->
  (exists j : J, True) ->
  (forall j, admissible G (fst (t j))) ->
  (forall i j, exists k, forall x,
    test_holds (t k) x -> test_holds (t i) x /\ test_holds (t j) x) ->
  (forall j, exists x, C x /\ test_holds (t j) x) ->
  exists x, C x /\ forall j, test_holds (t j) x.
Proof.
  intros HD3 HC [j0 _] Hadm Hdir Hnonempty.
  set (T := fun s : signed_set F =>
    (admissible G (fst s) /\ forall x, C x -> test_holds s x) \/
    exists j, s = t j).
  assert (HTadm : forall s, T s -> admissible G (fst s)).
  { intros s [[Hs _] | [j ->]]; [exact Hs | apply Hadm]. }
  assert (Hbound : forall ts : list (signed_set F),
    (forall s, In s ts -> T s) ->
    exists j, forall x, C x -> test_holds (t j) x ->
      forall s, In s ts -> test_holds s x).
  { intro ts. induction ts as [|s ts IH]; intro HT.
    - exists j0. intros x Hx Hj s Hs. inversion Hs.
    - destruct (IH (fun u Hu => HT u (or_intror Hu))) as [j Hj].
      destruct (HT s (or_introl eq_refl)) as [[Hs HCs] | [i Hsi]].
      + exists j. intros x Hx Htx u [Hu | Hu].
        * subst u. apply HCs. exact Hx.
        * apply Hj; assumption.
      + destruct (Hdir i j) as [k Hk]. exists k.
        intros x Hx Htx u [Hu | Hu].
        * subst u. rewrite Hsi. exact (proj1 (Hk x Htx)).
        * apply Hj; [exact Hx | exact (proj2 (Hk x Htx)) | exact Hu]. }
  assert (Hfinite : finite_satisfiable T).
  { intros ts HT. destruct (Hbound ts HT) as [j Hj].
    destruct (Hnonempty j) as [x [HCx Htx]].
    exists x. apply Hj; assumption. }
  destruct (HD3 T HTadm Hfinite) as [x Hx]. exists x. split.
  - apply (proj2 (HC x)). intros U HU. split; intro Hsup.
    + apply (Hx (U, true)). left. split; [exact HU | exact Hsup].
    + apply (Hx (U, false)). left. split; [exact HU | exact Hsup].
  - intro j. apply Hx. right. exists j. reflexivity.
Qed.

(** * Closedness of modal images

    Compactness and D4† show that the modal image of a signed-closed
    upset containing the exploding world is an intersection of admissible
    sets. Taking membership of the exploding world as a premise here
    lets the proof use D3 and D4† alone. *)

Lemma closed_admissible_modal_image_dagger {F : frame} (G : general_frame F) :
  semi_descriptive_dagger G -> forall C,
  signed_closed G C ->
  (forall x y, @ireachable F x y -> C x -> C y) ->
  C (@expl F) ->
  closed_admissible G (fun y => exists x, C x /\ @mreachable F x y).
Proof.
  intros HS C HC Hup HCe y.
  split; [intros Hy U HU Hsup; exact (Hsup y Hy) |].
  intro Hinter. apply NNPP. intro Houtside.
  assert (Hne : y <> @expl F).
  { intro He. subst y. apply Houtside. exists (@expl F).
    split; [exact HCe | apply mreach_expl; reflexivity]. }
  set (J := {U : admissible_set G | ~ aset_holds U y}).
  set (tests := fun j : J => (set_box F (aset_holds (proj1_sig j)), false)).
  assert (HJ : exists j : J, True).
  { exists (exist _ (aset_bot G) Hne). exact I. }
  assert (Htests : forall j : J, admissible G (fst (tests j))).
  { intro j. apply adm_box, aset_admissible. }
  assert (Hdirected : forall i j : J, exists k : J, forall x,
    test_holds (tests k) x ->
      test_holds (tests i) x /\ test_holds (tests j) x).
  { intros [U HUy] [V HVy].
    assert (HUVy : ~ aset_holds (aset_join U V) y).
    { intros [Hy | Hy]; contradiction. }
    exists (exist _ (aset_join U V) HUVy).
    intros x Hnot. split; intro Hbox; apply Hnot;
      intros u Hxu v Huv; [left | right]; apply (Hbox u Hxu v Huv). }
  assert (Hnonempty : forall j : J, exists x, C x /\ test_holds (tests j) x).
  { intros [U HUy]. apply NNPP. intro Hnone. apply HUy.
    apply Hinter; [apply aset_admissible |].
    intros z [x [HCx Hxz]].
    assert (Hbox : set_box F (aset_holds U) x).
    { apply NNPP. intro Hnot. apply Hnone. exists x. split; assumption. }
    exact (Hbox x (@ireach_refl F x) z Hxz). }
  destruct (signed_closed_directed_compact G C J tests
    (dagger_D3 G HS) HC HJ Htests Hdirected Hnonempty) as [x [HCx Hx]].
  destruct (dagger_D4dagger G HS x) as [h [Hxh Htail]].
  assert (HCh : C h).
  { exact (Hup x h (proj1 Hxh) HCx). }
  assert (Hex : exists U, admissible G U /\ set_box F U x /\ ~ U y).
  { apply NNPP. intro Hnone. apply Houtside. exists h. split; [exact HCh |].
    assert (Hy : @mreachable F h y \/ y = @expl F).
    { apply (proj2 (Htail y)).
      intros U HU Hbox. apply NNPP. intro Hnot. apply Hnone.
      exists U. repeat split; assumption. }
    destruct Hy as [Hy | Hy]; [exact Hy | contradiction]. }
  destruct Hex as [U [HU [Hbox HUy]]].
  exact (Hx (exist _ (exist _ U HU) HUy) Hbox).
Qed.

(** D1 places the exploding world above every world, so the preceding
    lemma covers every nonempty signed-closed upset. The image of the
    empty set is itself empty and hence signed-closed as well. *)

Theorem signed_closed_modal_image_dagger {F : frame} (G : general_frame F) :
  semi_descriptive_dagger G -> forall C,
  signed_closed G C ->
  (forall x y, @ireachable F x y -> C x -> C y) ->
  signed_closed G (fun y => exists x, C x /\ @mreachable F x y).
Proof.
  intros HS C HC Hup. destruct (classic (exists x, C x)) as [[x HCx] | Hempty].
  - apply closed_admissible_signed, closed_admissible_modal_image_dagger;
      try assumption.
    exact (Hup x (@expl F) (D1_expl_greatest G (dagger_D1 G HS) x) HCx).
  - intro y. split.
    + intros [x [HCx _]]. exfalso. apply Hempty. exists x. exact HCx.
    + intro Hhull. exfalso.
      apply (proj2 (Hhull (set_top F) (adm_top G))).
      * intros z [x [HCx _]]. exfalso. apply Hempty. exists x. exact HCx.
      * exact I.
Qed.

Theorem closed_admissible_up_modal_image_dagger {F : frame} (G : general_frame F) :
  semi_descriptive_dagger G -> forall C,
  closed_admissible G C ->
  closed_admissible G (fun z => exists x y,
    C x /\ @mreachable F x y /\ @ireachable F y z).
Proof.
  intros HS C HC.
  assert (HR : closed_admissible G
    (fun y => exists x, C x /\ @mreachable F x y)).
  { apply closed_admissible_modal_image_dagger; [exact HS | | |].
    - exact (closed_admissible_signed G C HC).
    - exact (closed_admissible_up G C HC).
    - exact (closed_admissible_expl G C HC). }
  eapply closed_admissible_ext; [|exact HR]. intro z. split.
  - intros [x [HCx Hxz]]. exists x, z.
    repeat split; try assumption. apply ireach_refl.
  - intros [x [y [HCx [Hxy Hyz]]]].
    apply (closed_admissible_up G
      (fun u => exists x, C x /\ @mreachable F x u) HR y z Hyz).
    exists x. split; assumption.
Qed.

(** Since D4′ implies D4†, semi-descriptive frames satisfying D4′ also
    have the two closure properties needed for box paths. *)

Lemma closed_admissible_principal {F : frame} (G : general_frame F) :
  semi_descriptive G -> forall w, closed_admissible G (@ireachable F w).
Proof. intro HS. apply closed_admissible_principal_dagger, semi_descriptive_to_dagger, HS. Qed.

Theorem closed_admissible_up_modal_image {F : frame} (G : general_frame F) :
  semi_descriptive G -> forall C,
  closed_admissible G C ->
  closed_admissible G (fun z => exists x y,
    C x /\ @mreachable F x y /\ @ireachable F y z).
Proof. intro HS. apply closed_admissible_up_modal_image_dagger, semi_descriptive_to_dagger, HS. Qed.
