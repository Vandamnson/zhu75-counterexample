# A second proof with eleven labels

This argument gives a degree-eight obstruction at Zhu’s \((7,5)\) without a matrix computation. It is a separate mathematical proof. The [Lean project](Zhu75.lean) verifies the degree-nine witness of [Proof.md](Proof.md).

Keep the same notation \(Y=\Pi_{(5^7)}\), \(X=\Pi_{(7^5)}\). Mark eleven labels, consisting of four pairs \((u_i,v_i)\) and three single labels. Let \(\delta\) partition the marks into the block \(U=\{u_1,u_2,u_3,u_4\}\) and seven singletons.

## A truncated indicator

For every coarsening \(\rho\) of \(\delta\), take \(m_\rho\) to be a product of edge variables along one spanning tree in each block of \(\rho\). It has degree \(11-|\rho|\) and evaluates to one precisely when every block of \(\rho\) is contained in a block of the observed partition. Let \(r_B\) be the number of blocks of \(\delta\) in \(B\). Form
\[
 F=\sum_{\substack{\rho\ge\delta\\ \max |B|\le5}}
 m_\rho\prod_{B\in\rho}(-1)^{r_B-1}(r_B-1)! .
\]
Without the size bound the sum evaluates to the indicator of observing \(\delta\) exactly on the marks. Indeed, when the observation coarsens \(\delta\), the sum counts permutations of its eight units with their signs, requiring every cycle to stay inside an observed block. Any observed block with two or more units gives a zero signed sum. If the observation does not coarsen \(\delta\), every term is zero.

On \(Y\), the deleted terms vanish and the observed partition of the marks cannot have eight blocks. Hence \(F|_Y=0\). Every retained term has at least three blocks, giving degree at most eight.

## A functional killing every degree below eight

Number the five blocks of \(X\) by \(\mathbb Z/5\) and fix a primitive fifth root \(\zeta\). For an assignment \(t\) of the marks to blocks use weight
\[
 W(t)=\prod_{j\,\mathrm{single}}\zeta^{t_j}
  \prod_{i=1}^4\big(\zeta^{t_{u_i}+2t_{v_i}}-\zeta^{2t_{u_i}+t_{v_i}}\big).
\]
If the weight is nonzero, each pair is split, so any block receives at most four endpoints and three singles. All such assignments extend to \(X\). Define \(L\) by summing, with weight \(W(t)\), the mean of the input over uniform completions of each feasible assignment. Infeasible assignments have weight zero.

First reduce a monomial to marked labels. To eliminate an unmarked active label \(k\), choose a neighbor \(i\). Given the edge \(x_{ik}\), each other edge \(x_{kj}\) can be replaced by \(x_{ij}\) on the locus, deleting repeated factors and taking \(x_{ii}=1\). Let \(S\) contain all marks and all remaining active labels except \(k\). Conditional on their assigned blocks, the mean of \(x_{ik}\) is
\[
 \frac{6-\sum_{j\in S\setminus\{i\}} x_{ij}}{35-|S|}.
\]
This counts unused positions in the block of \(i\). The substitution never raises degree. Repetition and conditional expectation give a polynomial in the marked edges of at most the initial degree.

Now a monomial of degree below eight has at least four connected components on eleven marks, counting isolated vertices. In every expanded term of \(W\) the eleven positive exponents sum to fifteen. Summing the assignments independently over the five possible block numbers for each component gives zero unless each component has total exponent divisible by five. Four positive multiples of five cannot sum to fifteen. Thus \(L\) vanishes on every polynomial of degree below eight.

## Exact value on the indicator

Only three-block coarsenings contribute. For each surviving character term, every block has total exponent five, so the sum over assignments gives \(5^3\). The common Möbius sign is \((-1)^{8-3}=-1\). A swap in the expansion of a pair changes its sign and puts exponent two on its \(u_i\).

* With no swaps the block containing \(U\) needs one of the three singles. The remaining two blocks each have one exponent one and two exponents two. Assign the four labeled twos to the two labeled remaining singles in \(\binom42=6\) ways. The factorial weight is \(1!\,2!\,2!=4\). The unsigned contribution is \(3\cdot6\cdot4=72\).
* With one swap the block \(U\) is complete. Four ones and three twos remain. One block has one one and two twos. The other has three ones and one two. There are four choices of the swap and \(4\binom32=12\) choices for the first block. The factorial weight is \(0!\,2!\,3!=12\). This contributes \(4\cdot12\cdot12=576\) with opposite sign.
* Two or more swaps give \(U\) exponent at least six.

It follows that \(L(F)=5^3(576-72)=63{,}000\). Therefore the degree-eight component belongs to \(J_Y\) and cannot belong to \(J_X\), by the lifting criterion in [Proof.md](Proof.md). The calculation does not assert minimality of the degree.
