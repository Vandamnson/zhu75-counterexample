# Two comparisons in Foulkes’ conjecture

The papers use opposite parameter conventions. The distinction matters when reading their conclusions together.

| Manuscript | Parameters | Question |
| --- | --- | --- |
| [Power substitution and the first row in Foulkes’ conjecture](power-substitution/output/pdf/Power-substitution.pdf) | $a\le b$, with $b=qa+r$ | On which irreducible types does one explicit map give the ordinary comparison? |
| [Rectangular orbit harmonics and Foulkes’ conjecture](orbit-harmonics/output/pdf/Rectangular-orbit-harmonics.pdf) | $a\ge b$, with $a$ blocks of size $b$ on the source side of the quotient | Can a quotient also preserve the edge grading or the algebra structure? |

The [power-substitution paper](power-substitution/) proves injectivity on entire isotypic components within the bounds of Theorems 1–3. The [orbit-harmonics paper](orbit-harmonics/) separates the stronger requirements. At $(5,3)$ a graded equivariant linear quotient exists even though the algebra quotient fails. At $(6,3)$ one irreducible changes degree. Forgetting the grading removes that obstruction.

Both manuscripts are AI-assisted drafts awaiting external review. The [Lean proof](../Zhu75.lean) covers a separate degree-nine witness at $(7,5)$. The general results in these manuscripts have no Lean verification.

## Reproduce the calculations

From the repository root, run the two verifiers with Python 3.9 or later. They use the standard library.

```sh
python3 -B papers/power-substitution/verify.py
python3 -B papers/orbit-harmonics/verify.py
```

The optional [three-site audit](orbit-harmonics/checks/cubic_audit.py) computes ranks for $3\le a\le12$. Compare its output with the [recorded values](orbit-harmonics/checks/cubic_audit.txt).

```sh
python3 -B papers/orbit-harmonics/checks/cubic_audit.py
```

Each folder contains the LaTeX source, vector figure, build instructions and a SHA-256 inventory. From the repository root, `shasum -a 256 -c SHA256SUMS` checks the entire distribution.
