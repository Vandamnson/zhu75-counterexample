# Rectangular orbit harmonics and Foulkes’ conjecture

[Read the manuscript](output/pdf/Rectangular-orbit-harmonics.pdf) · [Edit the LaTeX](main.tex)

This is a byline-free review draft. The mathematical arguments and computer-assisted parts await independent review. The proofs use the convention in [Hai Zhu, Conjecture 3.2](https://arxiv.org/pdf/2602.12623v1#page=7). The source has $a$ blocks of size $b$ and the target has $b$ blocks of size $a$.

## Reading guide

- Sections 1 and 2 distinguish the three quotient questions and build the test on a marked set of labels.
- Section 3 works through the seven-label example, then proves the family for remainders at least two. Section 4 establishes a limitation of that construction and handles the adjacent rectangles by canceling every balanced cut.
- Section 5 locates the obstruction in an irreducible representation. Section 6 recovers the edge classes from the algebra.
- Section 7 uses exact finite calculations to resolve $(4,3)$ and identify the full obstruction ideal at $(5,3)$. Its two nonzero pieces compare distinct kernels on representations of equal multiplicity. The translates of one degree-four relation generate the ideal.
- Section 8 proves Theorem D. A single copy of $(6k+2,6k+2,2)$ changes edge degree at every $(4k+2,3)$ with $k\ge1$, excluding even a graded linear equivariant quotient. This proof uses no computation.
- Section 9 proves Theorem E for all cubic rectangles. The graded equivariant quotient fails precisely when $a\equiv 2\bmod 4$, with just one deficiency.
- Section 10 describes remaining questions, computational dependencies, and use of AI.

## Reproduce the exact checks

Run `python3 verify.py` from this folder with Python 3.9 or later. No external Python packages are needed for the mathematical calculations. The verifier runs the five programs below with assertions enabled and compares their complete output with the saved tables. It also checks the five printed degrees and pairings in Table 1 against the cycle calculation. The rational elimination in colors.py is the longest calculation.

| Program | Purpose | Expected output |
| --- | --- | --- |
| [colors.py](checks/colors.py) | Rational elimination retaining all three colors, through degree five | [Ranks in Table 2](checks/colors.txt) |
| [profiles.py](checks/profiles.py) | Integer elimination on two colors, then Jacobi–Trudi, including the individual signed weights | [Multiplicities in Table 3](checks/profiles.txt) |
| [product.py](checks/product.py) | Ranks before and after adjoining the three-term expression in equation (14) and its degree-five multiple | [Four tests of membership](checks/product.txt) |
| [check.py](checks/check.py) | Additional direct cycle enumeration for 275 general and 14 adjacent examples | [Sample pairings](checks/check.txt) |
| [cubic.py](checks/cubic.py) | Exact determinant products for Section 9 plus an optional dimension check | [All coefficients](checks/cubic.txt) |

An additional check is available with `python3 -B checks/cubic_audit.py`. It computes the complete three-site grading by exact highest-weight elimination for $3\le a\le12$ using [profile_kernel.py](checks/profile_kernel.py), and checks every predicted deficiency on the cubic side. See the [output](checks/cubic_audit.txt). This optional check is outside the main verifier.

The first three scripts support Section 7. The proofs of Theorems A, B and D do not use computations. Theorem E uses ten finite determinant expansions. The program product.py uses the profile enumeration in colors.py and the integer elimination in profiles.py.

## Build the paper

The vector figure [range.pdf](range.pdf) is included. With a full TeX Live installation run the following two passes.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The file main.pdf is the manuscript. No bibliography processor or shell escape is required. The source of Figure 2 is TikZ in main.tex. Optionally regenerate Figure 1 with `python3 range.py` and ReportLab. The supplied figure uses ReportLab 4.4.1. The manuscript was compiled with pdfLaTeX from TeX Live 2025.

## Provenance

The preceding [family note and code](https://github.com/Vandamnson/zhu75-counterexample/tree/main/family) are public. This manuscript develops the proofs further, including the limitation in Proposition 4.1 and the complete ideal calculation in Section 7. The [Lean development at the original revision](https://github.com/Vandamnson/zhu75-counterexample/tree/0661702a8239616e7eb20ce6378285f5f76422c1) verifies a separate degree-nine counterexample at $(7,5)$. The new manuscript is not Lean-verified. Theorem D answers the general graded character question negatively. The ordinary Foulkes conjecture remains open in this work.
