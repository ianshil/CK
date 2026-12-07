# Shared Sahlqvist preliminaries

The logical namespace is `Sahlqvist_prelims`. These files contain the common
proofs used by the earlier pruning construction in `Sahlqvist` and the new
EP-theory construction in `Sahlqvist_epth`.

| Files | Contents |
| --- | --- |
| `sahlqvist_syntax.v`, `sahlqvist_semantics.v` | CK-Sahlqvist syntax, normalization, and semantic monotonicity |
| `minimum_valuation.v`, `boxed_path_images.v` | Minimum valuations and iterated modal paths |
| `first_order.v`, `first_order_minimum.v`, `first_order_correspondence.v` | Reified first-order language and correspondence proofs |
| `sahlqvist_recognition.v`, `sahlqvist_compiler.v`, `sahlqvist_frame_classes.v` | Recognition, verified compilation, and frame classes |
| `semi_descriptive.v` | General-frame conditions, compactness, and modal-image closedness |
| `closed_valuations.v`, `minimum_closed.v`, `sahlqvist_persistence.v` | Closed valuations and Sahlqvist persistence |

`condition_D4dagger` states that each point has an intuitionistically equivalent
representative whose modal successors, together with the exploding point,
equal the intersection of its admissible box constraints.
`semi_descriptive_dagger` groups D1, D2′, D3, and D4†.

`signed_closed_modal_image_dagger` proves that `R[C]` is closed for every closed
upset, including the empty set. This is the D4† lemma in “Canonicity of
Sahlqvist formulas” in de Groot, Padhiar and Shillito's *Canonicity chronicles
for constructive modal logics*. [Manuscript section](../../latex/Advanced%20version/CK/canonSahlq.tex)

Here `signed_closed` permits both positive and negative admissible constraints.
The separate `closed_admissible` notion is an intersection of positive
admissibles, so its sets always contain the exploding point. The proofs keep
these notions distinct.

`semi_descriptive_dagger_sahlqvist` transfers general validity of a CK-Sahlqvist
formula to validity on the underlying Kripke frame. The older
`semi_descriptive_sahlqvist` theorem follows through `semi_descriptive_to_dagger`.
The former D4′ proof interfaces remain as corollaries of the shared proofs.

The eleven relocated-module compatibility files have been removed from
`Sahlqvist`. Its files import these preliminaries directly, as does
`Algebra.General_frames.pruning` for `Sahlqvist_prelims.semi_descriptive`. The
pruning-specific theorem is in `Sahlqvist.sahlqvist_persistence`, alongside
the completeness construction and examples in the same directory.

The migration record is `setup/sahlqvist-prelims-migration.json` at the project
root. The shared D4† transfer and closedness proofs require only standard
excluded middle. They introduce no custom axioms or admitted proofs.
