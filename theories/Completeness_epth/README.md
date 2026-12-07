# Completeness through EP-theories

The logical namespace of this directory is `Complepth`. Its canonical worlds are
the enhanced prime theories (EP-theories) of de Groot, Padhiar and Shillito's
[*Canonicity chronicles for constructive modal logics*](../../latex/Advanced%20version/CK/main.tex).
The earlier constructions in `Completeness_seg`, `Completeness_segAB`, `Completeness_segP`,
and `Completeness_th` remain available.

## General construction

`general_epth_completeness.v` is parameterised by `AdAx : form -> Prop`, the
predicate of additional Hilbert axioms. An `ep_theory` is a pair (Γ, I).
The field `pt` is the deductively closed prime theory Γ, and `uds` is the
upward directed set of formulas I. If φ ∈ I, then ◇φ ∉ Γ. If I is empty,
then ◇⊥ ∈ Γ.

The definition of `directed` and the proof rules for closed theories,
finite contexts, and modal monotonicity are shared with the other extensions
of CK. They are in [extra_properties.v](../GHC/extra_properties.v).

The intuitionistic relation holds from (Γ, I) to (Δ, J) exactly when Γ ⊆ Δ.
The modal relation holds exactly when □⁻¹Γ ⊆ Δ and Δ ∩ I = ∅. At the
exploding EP-theory, Γ is the full language and I is empty.

The file shows how to extend each prime theory to an EP-theory and provides the canonical frame and model,
backward confluence, modal witness lemmas, the Truth Lemma, and generic strong
completeness. Empty forbidden sets are treated separately in the modal witness
arguments. Record equality is proved using standard proof irrelevance and set
extensionality.

The principal exported results are `CF_backward_confluent`,
`ep_theory_existence`, `truth_lemma`, `canonical_countermodel`,
`QuasiCompleteness`, and `Strong_Completeness`. The last theorem requires only
that the chosen frame class contain `CF AdAx`; soundness is supplied separately.

`AdAx` is the predicate of additional Hilbert axioms. For a unary scheme
`S : form -> form`, `extend_with_scheme AdAx S` adds every formula of the
form `S A` to this predicate. The Hilbert axiom rule then derives each
instance in any context. The specific logic files below use the same
predicates as the existing Hilbert-calculus aliases.

## Common frame conditions

The `Cd` section of [correspondence.v](../Kripke/correspondence.v) defines
`cluster_Cd_frame` and proves `cluster_Cd_is_suff`. Its `Idb` section defines
`stable_Idb_frame` and proves `stable_Idb_is_suff` under backward confluence.
[CK_IK/common_epth_conditions.v](CK_IK/common_epth_conditions.v) proves that
the canonical frame satisfies the conditions for `Nd`, `Ndb`, `Cd`, and `Idb`
when the corresponding axioms are present.

## Scott--Lemmon logics

[`Syntax/Scott_Lemmon_syntax.v`](../Syntax/Scott_Lemmon_syntax.v) defines the four-parameter family
`Scott_Lemmon m n k ell A`, its `Scott_Lemmon_34` restriction (`ell = 0`),
and its `Scott_Lemmon_34_one_diamond` restriction (`ell = 1`).

`Scott_Lemmon_conditions.v` defines the geometric condition from “A sufficient
frame condition for a class of Scott-Lemmon axioms” using
pure modal paths and the alternating choice of an intuitionistic future followed
by every modal successor. The named conditions are
`Scott_Lemmon_34_frame_condition` and
`Scott_Lemmon_34_one_diamond_frame_condition`. Zero-length paths mean equality,
and zero initial diamonds omit the alternating block. The exploding-world
alternative is `v = expl` for `ell = 0` and `v R expl` for `ell = 1`. [Manuscript section](../../latex/Advanced%20version/CK/34SL.tex)

The principal results are `sufficient_Scott_Lemmon` (with the explicit restriction
`ell = 0 \/ ell = 1`), `sufficient_Scott_Lemmon_34`, and
`sufficient_Scott_Lemmon_34_one_diamond`. They prove validity of every formula
instance on backward confluent CK-frames satisfying the corresponding condition,
for all `m`, `n`, and `k`, including zero. Diamond distributivity is not assumed.
These semantic sufficiency results are closed under the global context.
For Geach, `sufficient_geach` specialises the one-diamond result to
`Scott_Lemmon_34_one_diamond_frame_condition F 1 1 1` on backward confluent CK-frames.
For four diamond, `sufficient_four_diamond` proves validity on every CK-frame
`F` satisfying `Scott_Lemmon_34_one_diamond_frame_condition F 2 0 0`, without
assuming backward confluence. See [Scott_Lemmon_conditions.v](SL/Scott_Lemmon_conditions.v).

`Scott_Lemmon_34_epth_conditions.v` proves canonical satisfaction for `ell = 0`
as `CF_Scott_Lemmon_34_frame`, canonical validity as
`CF_valid_Scott_Lemmon_34`, and `Scott_Lemmon_34_canonical`.
`Scott_Lemmon_34_one_diamond_frame.v` proves canonical satisfaction for `ell = 1`
as `CF_Scott_Lemmon_34_one_diamond_frame`, and `Scott_Lemmon_34_one_diamond.v`
proves the corresponding general canonicity theorem. Both frame proofs
use the canonical frame for `AdAx` extended by the relevant Scott–Lemmon
scheme, for any ambient `AdAx`. A zero-length path is equality, and inclusion
of prime theories supplies an intuitionistic future in the terminal zero-box case.

[Scott_Lemmon_34_up_to_one_diamond_completeness.v](SL/Scott_Lemmon_34_up_to_one_diamond_completeness.v)
defines the axiom-instance predicate `Scott_Lemmon_axioms` and the derivability
relation `Scott_LemmonH_prv`. It proves soundness and strong completeness for
`ell = 0` or `ell = 1`. `Scott_Lemmon_34_completeness.v` specialises these
results to `ell = 0`, and `Scott_Lemmon_34_one_diamond_completeness.v`
specialises them to `ell = 1`. Both give the `Sound_Complete` equivalence
for the following frame classes.

- backward confluent CK-frames satisfying the sufficient condition;
- all CK-frames validating the relevant scheme.

The `Examples` section specialises `Scott_Lemmon_34_one_diamond_canonical` to
`1 1 1` for `Geach_canonical` and to `2 0 0` for `Four_diamond_canonical`.
See [Scott_Lemmon_34_one_diamond.v](SL/Scott_Lemmon_34_one_diamond.v).

### The limits of canonicity

At `ell = 2`, `Diamond_density_not_canonical` proves
`~ canonical (Scott_Lemmon_density (# 0))`. Write ρ for the density formula
◇p → ◇◇p. The countermodel uses `CF (epth_schema_axioms {ρ})`, the EP-theory
canonical frame for CK extended by every substitution instance of ρ.
[Paper appendix](../../latex/Advanced%20version/CK/example.tex) · [Rocq theorem](SL/limit/Diamond_density_noncanonicity.v)

1. The clopen algebra validates density. The chosen set of points, called
   `density_countervaluation`, witnesses failure of density for the π-extension.
   [Density algebra](SL/limit/Diamond_density_algebra.v)
2. `density_ck_algebra` packages the clopens as a CK-algebra. Every clopen has
   a naming atom, obtained by coding the root and the two eventually constant
   sequences. For each point *x*, the formulas whose denotations contain *x*
   form a proper prime theory Γₓ. Deductive closure uses algebraic soundness
   for finite sets of premises. [Formula interpretation](SL/limit/Diamond_density_interpretation.v)
3. `density_classify` proves that every proper prime theory containing the
   top-valued formulas is Γₓ for a unique point *x* (uniqueness uses
   `density_points_separate`). The proof uses finite intersections. A clopen
   missing a limit point misses its sequence from some index onward. If no
   point realised the theory, finitely many of its formulas would therefore
   have empty intersection, contradicting properness. [Classification](SL/limit/Diamond_density_classification.v)
4. An intuitionistic future of (Γₓ, I) either has prime theory Γₓ or is the
   exploding world. The modal successors are exactly the worlds with prime
   theory Γᵧ for which *y* avoids the denotation of every formula in I.
   [Canonical frame](SL/limit/Diamond_density_frame.v)
5. At a finite nonroot point, a singleton forbidden set supplies a future
   with no modal successor satisfying *p*. At either limit, the forbidden set
   consists of all formulas denoting one of the clopens (1, ℕ, {0, …, n}).
   Disjunction gives a common upper bound for two such formulas in the
   calculus. [Forbidden sets](SL/limit/Diamond_density_nonroot_futures.v)
6. The valuation makes every atom true at the exploding world. Elsewhere *p*
   holds exactly above B∞ and the finite Cₙ, and the other atoms are false.
   For every admissible I, (Γₓ, I) forces ◇p exactly when *x* is the root.
   At the root, take the singleton forbidden set naming the root clopen. Every
   modal successor then lies over a nonroot point, so this world refutes ◇◇p.
   This gives `density_canonical_frame_refutes_density` and hence
   `Diamond_density_not_canonical`. [Countermodel](SL/limit/Diamond_density_noncanonicity.v)

## Canonicity

`epth_canonicity.v` formalises the definition of canonicity from “A canonical
model construction” with explicit substitution-instance closure. It also
provides relative canonicity, jointly
canonical families, and soundness/strong-completeness results for their unions. [Manuscript section](../../latex/Advanced%20version/CK/prelims.tex)

## Specific logics

| File | Derivability |
| --- | --- |
| `CK_completeness.v` | `CKH_prv` |
| `WK_completeness.v` | `WKH_prv` |
| `CK_Cd_completeness.v` | `CKCdH_prv` |
| `CK_Idb_completeness.v` | `CKIdbH_prv` |
| `CK_Cd_Nd_completeness.v` | `CKCdNdH_prv` |
| `CK_Idb_Nd_completeness.v` | `CKIdbNdH_prv` |
| `CK_Cd_Idb_completeness.v` | `CKCdIdbH_prv` |
| `IK_completeness.v` | `IKH_prv` |
| `CK_Ndb_completeness.v` | `CKNdbH_prv` |
| `CK_Cd_Ndb_completeness.v` | `CKCdNdbH_prv` |
| `CK_Idb_Ndb_completeness.v` | `CKIdbNdbH_prv` |
| `CK_Cd_Idb_Ndb_completeness.v` | `CKCdIdbNdbH_prv` |
| `Scott_Lemmon_34_completeness.v` | `Scott_Lemmon_34H_prv m n k` |
| `Scott_Lemmon_34_one_diamond_completeness.v` | `Scott_Lemmon_34_one_diamondH_prv m n k` |

Each CK–IK and weak-normality instance proves strong completeness for its existing
correspondence frame class and for a backward-confluent class satisfying the
sufficient conditions.

All completeness proofs in this directory use the new EP-theory canonical model.
The Sahlqvist persistence extension to `D4†` and its application to this
construction are in [Sahlqvist_epth](../Sahlqvist_epth/README.md), with common proofs
in [Sahlqvist_prelims](../Sahlqvist_prelims/README.md).

## Validation and assumptions

The initial 14 EP-theory modules were compiled and independently kernel-checked
with Rocq 9.2. Their assumption audit covers the main canonical results
and all 48 logic-specific completeness/equivalence theorems.

The canonical construction and the new completeness proofs require only standard
excluded middle, proof irrelevance, and set extensionality. They introduce no
custom axioms, admitted proofs, choice assumptions, or dependency on the old
segment-record equality axiom. Some equivalences inherit the original
`correspondence.LEM` assumption through the reused soundness theorems.

The Scott--Lemmon canonical-condition and completeness results also use only
excluded middle, proof irrelevance, and set extensionality. Both named families
were included in a clean full build and full kernel validation. The audit covers
25 principal declarations; see
[the validation record](../../setup/Scott-Lemmon-validation.json).

Validation logs are in `.build/segI-full-build.log`,
`.build/segI-kernel-check.log`, and `.build/segI-assumptions.log` at the project
root. The source hashes and validation summary are recorded in
`setup/segI-validation.json`. The historical validation records for the
former CS4 modules and the general canonicity interface are
`.build/CS4-full-build.log`, `.build/CS4-kernel-check.log`,
`.build/CS4-assumptions.log`, and `setup/CS4-validation.json`.
