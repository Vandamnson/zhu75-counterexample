# Counterexamples to Zhu’s graded ideal inclusion

[Read the research draft](output/pdf/Zhu-families.pdf) or open the [LaTeX source](family.tex).

This note uses the parameter order in [Hai Zhu, *Plethysm and orbit harmonics*, Conjecture 3.2](https://arxiv.org/pdf/2602.12623v1#page=7). Write $Y$ for $a$ blocks of size $b$ and $X$ for $b$ blocks of size $a$. The question is whether the graded ideal of $Y$ is contained in that of $X$.

## Results

For $a>b\ge3$, the draft constructs counterexamples in the following ranges.

| Parameters | Degree | Marks | Proof |
| --- | --- | --- | --- |
| $a=b+1$, $b\ge4$ | $2b-3$ | $2b$ | Sections 1 and 2 |
| $a=(k-1)b+s$, $k\ge2$, $2\le s<b$ | $k(b-1)$ | $kb+1$ | Sections 1, 3 and 4 |

For $m$ marked labels, each family exhibits a copy of $S^{(ab-m,a,m-a)}$ in the image of the source ideal in the target ring. Sections 7 and 8 rule out every surjective complex algebra map between the rings in that direction, even without grading or equivariance.

The two families cover a density-one set when pairs are ordered by $a\le T$. In the entire range $3\le b<a<2b$, the inclusion holds exactly at $(4,3)$. The smallest failure by number of labels is $(5,3)$. Its first failure is in degree four and the obstruction there is precisely one copy of $S^{(8,5,2)}$.

For $a\ge2b$ and $a\equiv0,1\pmod b$, this note leaves inclusion undecided. The results do not settle ordinary Foulkes or the comparison of the graded multiplicities. The families are mathematical proofs awaiting independent review. No Lean verification or priority is claimed for this draft. The separate [Lean project](https://github.com/Vandamnson/zhu75-counterexample/tree/0661702a8239616e7eb20ce6378285f5f76422c1) covers a degree-nine witness at $(7,5)$.

## Reproduce the calculations

Run with Python 3.9 or later, standard library only, with assertions enabled. The supplied text files are the expected outputs.

```sh
python3 check.py
python3 small.py
python3 colors.py
```

- [check.py](check.py) counts the retained terms using cycle recursion. Its [output](check.txt) covers 275 choices in the general family and 14 adjacent choices, including the balanced-cut cancellations. The infinite proofs do not rely on these checks.
- [small.py](small.py) verifies the exceptional positive case by integer ranks after eliminating one color, as in Section 6. See the [rank table](small.txt).
- [colors.py](colors.py) uses a separate rational elimination with three colors and no omitted labels, as in Section 9. It recovers the ranks at $(4,3)$ and locates the first failure at $(5,3)$. See the [rank tables](colors.txt).

The small classification and minimal-degree results use these exact finite calculations. The remaining proofs are independent of finite ranks.

## Build the note

Run `python3 build.py` with pdfLaTeX and the packages listed in the source, ReportLab and pypdf. The supplied PDF was built using TeX Live 2025, ReportLab 4.4.9 and pypdf 6.21.4. The script runs pdfLaTeX twice and adds the running headers and footers.

This research draft was prepared with OpenAI Codex assistance in developing arguments, writing verification code and preparing the text. It draws on the earlier eleven-label proof at $(7,5)$ and the local research notes on truncated indicators, marked labels and rigidity.
