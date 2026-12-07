# Rocq library for intuitionistic modal logics extending CK

This library gathers results on intuitionistic modal logics, with both diamond and box, above CK.
This far, it contains three distinct projects:

- **Semantical Analysis of Intuitionistic Modal Logics between CK and IK:** This project mechanises (non-)conservativity results between the intuitionistic modal logics CK and IK, via semantic means (see branch LICS2025). The results of this project were published in [a paper](https://ieeexplore.ieee.org/document/11186337/) by Jim de Groot, Ian Shillito and Ranald Clouston at LICS 2025.
- **Uniform interpolation for CK and WK**: This project mechanises terminating calculi for CK and WK, and their exploitation in a proof of uniform interpolation for the two logics (see branch uniform_interpolation). The results of this project were published in [a paper](https://doi.org/10.1007/978-3-032-32589-1_22) by Iris van der Giessen and Ian Shillito at IJCAR 2026.
- **Duality for Constructive Modal Logics: from Sahqlvist to Goldblatt-Thomason**: This project mechanises a categorical duality linking algebras and birelational Kripke frames. This duality is then used to prove a Sahlqvist style correspondence and completeness results, as well as the forward direction of a Goldblatt-Thomason style theorem on definability of classes of frames. The results of this project were published in [a paper](https://arxiv.org/abs/2601.03762) by Jim de Groot, Ian Shillito and Ranald Clouston in the book [Algebraic and Intensional Logic - Essays in Honour of Rob Goldblatt](https://www.collegepublications.co.uk/tributes/?00056).

## Building
Compiling the project requires Rocq version 9.3.0 and may not compile on other versions. One may enforce this locally by running
`opam pin coq 9.3.0` in the project folder.

### Instruction

The proof library compiles with `make all`.
The documentation builds with `make doc`.
