# Power substitution and the first row in Foulkes’ conjecture

[Manuscript](output/pdf/Power-substitution.pdf) · [Editable source](main.tex)

This byline-free research draft concerns a single equivariant map between the ordinary Foulkes modules. It uses the convention that a is the smaller parameter. The companion manuscript on orbit harmonics follows Zhu’s opposite convention.

* Sections 1–5 describe the transfer, a symmetric-product pullback, the coefficient expansion, and a proof on complete isotypic components for every fixed quotient at least two.
* Section 6 gives the explicit sufficient threshold for the double-power range.
* Section 7 makes the bound uniform for growing quotients. The example on page 10 displays an exact binary kernel outside the stated range.
* Section 8 constructs two independent source vectors and an additional target copy on an infinite family.

The proofs are provisional. Neither the full conjecture nor a general injectivity theorem for this map is claimed. No Lean verification is attached.

## Reproduction

From this folder run `python3 -B verify.py` with Python 3.9 or later. The scripts in checks use the standard library. The numerical check includes rational bounds for the logarithms, determinant evaluations, and a binary rank calculation. The graph script verifies the pinned quadratic form on 24,239 matrices and the effective estimate on 172 paths or cycles. Neither calculation is a substitute for the proofs.

The supplied main.tex and components.pdf are sufficient to typeset the note. Run `pdflatex -halt-on-error main.tex` twice. To rebuild the vector diagram use `python3 diagram.py` with ReportLab. The generated PDF has no author field populated.
