# Zhu’s Conjecture 3.2 fails at (7,5)

## Research manuscripts

* [Rectangular orbit harmonics and Foulkes’ conjecture](papers/orbit-harmonics/output/pdf/Rectangular-orbit-harmonics.pdf) gives two infinite families of counterexamples to Zhu’s inclusion. For three sites it classifies when a graded equivariant linear quotient exists. [Source and checks](papers/orbit-harmonics/)
* [Power substitution and the first row in Foulkes’ conjecture](papers/power-substitution/output/pdf/Power-substitution.pdf) constructs an equivariant map for the ordinary comparison and proves injectivity under first-row bounds. [Source and checks](papers/power-substitution/)

Both are AI-assisted research drafts awaiting external mathematical review. The full ordinary conjecture remains open in this work. See the [reading guide](papers/) for the parameter conventions and verification commands.

**Correction to the [earlier family note](family/output/pdf/Zhu-families.pdf).** The pairing at $(12,5)$ on page 5 is 1,632,960,000. The original table dropped a zero. The formula, [saved calculation](family/check.txt) and nonvanishing conclusion are unchanged.

## The formal counterexample at (7,5)

This project formalizes a counterexample to the proposed graded ideal inclusion in [Hai Zhu, *Plethysm and orbit harmonics*, Conjecture 3.2, p. 7](https://arxiv.org/pdf/2602.12623v1#page=7). The base field is the complex numbers. Seven blocks of size five are on the left of Zhu’s inclusion. Five blocks of size seven are on the right.

* [Mathematical proof](Proof.md) gives the explicit degree-nine polynomial and the integer certificate.
* [Main Lean file](Zhu75.lean) proves the noncontainment and exhibits the polynomial in the set difference.
* [Eleven-label proof](Eleven-label-proof.md) gives a separate degree-eight argument on paper. No minimal degree is claimed.

The ordinary Foulkes comparison for these parameters holds by [Cheung, Ikenmeyer and Mkrtchyan, Theorem 5](https://arxiv.org/pdf/1509.03944#page=2). This example distinguishes the particular graded ideal claim from the representation-theoretic comparison.

## What Lean proves

| Declaration in namespace `Zhu75` | Meaning |
| --- | --- |
| [counterexample](Zhu75.lean) | The inclusion of Zhu’s two graded ideals is false. |
| [explicit_counterexample](Zhu75.lean) | The two-term relation belongs to the first ideal and lies outside the second. |
| [unordered_counterexample](Zhu75.lean) | The same witness works for equivalence relations with uniform class sizes, without choosing any block names. |
| [relation_degree](Zhu75.lean) | The separating relation has total degree nine. |
| [descent](Zhu75/Polynomials.lean) | Every polynomial of bounded degree representing a function of the marked counts descends to a combination of power-sum products within the same bound. |
| [pairing_value](Zhu75/Certificate.lean) | The full integer pairing is 1,128,701,952,000. |

[Basic](Zhu75/Basic.lean) indexes the 595 coordinates by increasing pairs in `Fin 35`. [Partitions](Zhu75/Partitions.lean) proves the equivalence of the labeled and unlabelled descriptions. [Graded](Zhu75/Graded.lean) defines the full ideal span of the highest homogeneous parts and proves that its homogeneous elements lift to vanishing polynomials. [Short](Zhu75/Short.lean) identifies the degree-nine component of the 44-term certificate with 4536 times the displayed relation.

## Verification record

The Lake build and Lean’s fresh kernel replay both passed. The [project inventory](verification/inventory.txt) found 160 theorem declarations in 15 modules, including auxiliary declarations, and zero project axioms. The only axioms reached from the project’s safe, total declarations were `propext`, `Classical.choice` and `Quot.sound`. The inventory tool is a separate environment inspector and is never imported by the proof.

See the [build log](verification/build.log), [axiom report](verification/axioms.txt), [fresh replay](verification/replay.log), [integer cross-check](verification/integer-check.txt) and [direct ranks](verification/direct-rank.txt). [Checksums](SHA256SUMS) cover every supplied file except the checksum list itself.

## Reproduction

The project pins Lean 4.34.1 and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. In a fresh checkout with Elan and Python 3.9 or later, run these commands from this directory.

```sh
lake exe cache get
sh verification/verify.sh
```

The script runs these six checks.

```sh
lake build
lake env lean verification/Audit.lean
lake env lean --run verification/Inventory.lean
lake env leanchecker --fresh -v Zhu75
python3 verification/check.py
python3 verification/direct_rank.py
```

Both Python programs use only the standard library. The first reads the same integer lists as Lean. The second derives the ranks and annihilators directly from the two-term polynomial without reading the certificate. The Lean proof is self-contained given Mathlib and does not depend on Python or its output. The finite checks use kernel reduction. The fresh replay is a second pass by Lean’s own kernel.

## Scope

The conjecture number and parameter order refer to the linked preprint. The claim addresses the specific ideal inclusion. The project does not assert priority or a resolution of general Foulkes.
