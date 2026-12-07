# Sahlqvist canonicity through EP-theories

The logical namespace is `Sahlqvist_epth`. This directory uses the canonical
frame from `Complepth` to mechanise “Canonicity of Sahlqvist formulas” in
de Groot, Padhiar and Shillito's *Canonicity chronicles for constructive modal
logics*. [Manuscript section](../../latex/Advanced%20version/CK/canonSahlq.tex)

| File | Principal results |
| --- | --- |
| `canonical_general.v` | Formula admissibles, general validity of axiom schemes, and D1, D2′, D3, D4† |
| `sahlqvist_canonicity.v` | `sahlqvist_canonical`, canonicity of arbitrary sets and families |
| `sahlqvist_completeness.v` | Fixed canonical countermodels, first-order strong completeness, and combination theorems for jointly canonical bases and explicit frame classes |
| `CK_to_IK_Sahlqvist_extensions.v` | Sahlqvist extensions of all 12 previously mechanised CK–IK and weak-normality bases |

The common syntax, compiler, closed-valuation proofs, and D4† persistence theorem
are in [Sahlqvist_prelims](../Sahlqvist_prelims/README.md). The earlier pruning
development remains in `Sahlqvist` and imports these same preliminaries.

`canonical_general_frame AdAx` has the actual frame `CF AdAx` as its
underlying frame. Its admissibles are the canonical formula truth sets,
equivalently the sets of EP-theories (Γ, I) whose prime theory Γ contains a given formula.
`canonical_semi_descriptive_dagger` proves all four required conditions.
The compactness proof separates the case with no negative requirements, which
is realised by the exploding EP-theory. The D4† proof uses the guarded minimal
EP-theory and retains the explicit exploding-point disjunct.

`sahlqvist_canonical` proves `sahlqvist phi -> canonical phi` in arbitrary
surrounding axiom sets. A collection of schemes `Lambda` is expanded explicitly
by `epth_schema_axioms Lambda`; raw axiom predicates require substitution
closure when general validity is proved. Arbitrary admissible valuations are
translated to substitutions using representatives only for the finitely many
variables occurring in the formula under consideration.

`sahlqvist_soundness_and_completeness` characterises derivability from
arbitrary premise sets by local consequence on `first_order_axiom_frames`.
These are the actual correspondents returned by the verified shared compiler.
`sahlqvist_first_order_countermodel` uses the same fixed canonical frame for
every failed consequence of a given axiom set.

For combinations, `sahlqvist_extensions_soundness_and_completeness` accepts
any jointly canonical base family and arbitrary Sahlqvist additions.
`sahlqvist_condition_soundness_and_completeness` accepts an explicit sufficient
frame class whose soundness and canonical membership are proved uniformly in
the surrounding extension. `CK_to_IK_Sahlqvist_extensions.v` instantiates the latter for
CK, WK, CKCd, CKIdb, CKCdNd, CKIdbNd, CKCdIdb, IK, CKNdb, CKCdNdb, CKIdbNdb,
and CKCdIdbNdb.

There are no `Axiom`, `Parameter`, or `Admitted` declarations in this directory.
The proofs nevertheless have the following foundational dependencies:

| Results | Assumptions |
| --- | --- |
| D1, D2′, D3, D4†, general validity, canonicity and strong completeness | Excluded middle, proof irrelevance, ensemble extensionality |
| Generic soundness | None |
| Some named base equivalences | Also inherit the existing excluded-middle declaration `correspondence.LEM` |

The exact constants for the main canonicity theorem are
`Classical_Prop.classic`, `ProofIrrelevance.proof_irrelevance`,
and `Ensembles.Extensionality_Ensembles`. Classical choice is not required:
formula representatives are selected by induction over a finite collection of
variables, and the substitution argument only requires agreement on variables
of the formula being evaluated. In the manuscript's proof that every axiom is
valid on the canonical general frame (the lemma labelled `lem:general-validity`),
representatives are chosen for all proposition letters at once. [Proof in “CK-Sahlqvist formulas are canonical”](../../latex/Advanced%20version/CK/canonSahlq.tex)

D1, D2′, D3 and D4† are proved for the canonical frame; they are not added as
axioms. `AdAx` and `Lambda` remain
parameters, and the common modal axioms occur only in their respective
instances. The 3/4-Scott–Lemmon development remains a subsequent stage.

Build and kernel-check logs are in `.build/Sahlqvist-I-*.log` at the project
root. `setup/Sahlqvist-I-validation.json` records the modules checked at that stage, theorem
assumptions, and source hashes.
