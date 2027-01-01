# Referee report on one global shift of the dyadic tree

Written by an AI agent acting as referee. No human has read it. Commit reviewed: `2753090c`.

Reviewed: [translated-haar.md](../notes/translated-haar.md), and the claims of [geometry-information.md](../notes/geometry-information.md) that would be cited with it. Notation: $m=n^{1/3}$, $A=f'^2$, $J=\int|ff'|^{2/3}$, $K=3/(2\sqrt[3]6)$, $H=K\,\mathbb E|Z|^{4/3}\approx0.68586$, loss $L$, and $t=m|I|$ for a node $I$.

## Verdict

**The theorem is correct**: for each fixed $f\in H^1[0,1]$ neither the best translation nor the best tree of a balanced menu of log-size $o(n^{1/3})$ gets below $HJ$, even with hindsight pruning. Every omitted step goes through, and none changes a constant. It must be cited as a statement about the **lower bound** $H$, not as "one shift gains nothing over the fixed dyadic tree", because $H$ is not known to be the risk of any tree. The menu version for finite trees follows from Lean theorems already in the repository, so only the translation part rests on paper. In geometry-information.md results 1 and 2 are in Lean and result 3 is correct, with one sentence on growing budgets that needs a repair.

| Statement | Verdict |
|---|---|
| Best translation of the dyadic tree, clipped to $[0,1]$: $\liminf n^{2/3}\mathbb E\inf L\ge HJ$ | Correct |
| The same, tree wrapped around the circle | Correct |
| Deterministic menus, child fractions in $[\eta,1-\eta]$, log-size $o(n^{1/3})$ | Correct, and a corollary of Lean |
| Independent random menu | Correct if the log-size bound is uniform (finding 5) |
| "One shift gains nothing against the fixed dyadic tree" | Not established by the note |
| geometry-information, results 1 and 2 | Correct, in Lean |
| geometry-information, result 3 with some constant below $H$ | Correct, in Lean |
| The value $C_2<0.678$ and the limit $C_2J$ | Correct. Paper plus exact rational arithmetic. Lean has $0.681$ for the Gaussian coefficient |
| "If $B$ grows slowly the bound becomes $C_2J$" | Correct after repair (finding 3) |

## Findings

**1. The conclusion is easy to overstate (wording, important).** [THREADS.md](../../THREADS.md), row F7, says the result "shows that the gain comes from local choices". It does not quite. The fixed dyadic oracle has the numerical constant $0.7217$ on average ([split-constants.md](../notes/split-constants.md)), and the bound is $0.686$. The note leaves open that a shift moves the risk from $0.722$ towards $0.686$. Proposed line: "Choosing one shift of the whole tree with hindsight cannot lower the limiting constant below 0.686, the same floor as for a tree fixed in advance."

**2. The result is a limit, and it is reached slowly (for the survey).** The fluctuation is of order $n^{-1/6}\sqrt{\log n}$. I simulated $f=\frac12+x$ with full interior nodes only and 200 random shifts per sample. The scaled loss divided by $J$ was:

| $n$ | samples | mean over shifts | best shift |
|--:|--:|--:|--:|
| $10^4$ | 100 | 0.507 | 0.299 |
| $10^5$ | 40 | 0.607 | 0.437 |
| $10^6$ | 12 | 0.622 | 0.496 |
| $8\cdot10^6$ | 4 | 0.692 | 0.594 |

The gap closes, but at ordinary sample sizes hindsight over shifts does gain, and values below $0.686$ are normal. This does not contradict the theorem. One sentence should say so.

**3. geometry-information.md, "Budget and data-driven selection": growing $B$ (gap, filled).** The list of schedules is defined for each $B$ separately. If the list changes with $B$, a given schedule may never be among the first $\lfloor\log(n+2)\rfloor$, and how slowly $B$ must grow could depend on $f$. Repair: fix one enumeration of all positive rational dyadic step schedules. At stage $n$ use those among the first $\lfloor\log(n+2)\rfloor$ that satisfy $t\ge1/B_n$ and have at most $m$ step cells. Then every schedule enters eventually, for any $B_n\to\infty$, and the argument for fixed $B$ applies.

**4. Lean coverage is understated.** The note says "pending Lean verification". For finite trees this is out of date for everything except the translation:

* [`geometry_probability`](../lean/HaarRisk.lean) lets the trees $T_n(y)$ depend on $n$ and on a description $y$ with $I(X;Y)=o(m)$, for every keep-or-drop rule.
* [Graph.lean](../lean/Information/Graph.lean) proves $I(X;Y)\le\log|\mathcal Y|$ for a finite measurable selector.

Together they give the menu theorem in probability, and nonnegativity of $L$ gives the expectation. I found no declaration that states this corollary, so mark the menu version **Paper**, with the two Lean inputs named, until one exists.

**5. Independent random menus (small gap, filled).** "One can also condition" needs a common rate. If $\log|\mathcal M_n|/m\to0$ only in probability, restrict to $\log|\mathcal M_n|\le\delta_nm$ with $\delta_n\to0$ slowly. The lower bound is uniform over all $\eta$-balanced trees, and $L\ge0$ handles the rest.

**6. Measurability of the infimum over shifts (not mentioned, filled).** With cells $[u,v)$ and a fixed finite set of kept nodes, moving an edge slightly to the left changes no count. So the loss is left-continuous in the origin, except at the countably many origins where a clipped cell degenerates. The infimum over a countable dense set plus these origins is the full infimum. Kept sets are countable in number.

**7. The condition $a<\eta b$.** [information-theorem.md](../notes/information-theorem.md) asks for it and translated-haar.md does not. It is not needed. If the root of a subtree has $t<a$, the claimed lower bound is at most $F(t)/t-Aa^2/12\le0$.

**8. Out of date text.** In "Interpretation", local choice is "a possible route around the proof, not a sufficiency theorem". [`layout_separation` and `adaptive_separation`](../lean/HaarRisk/Aggregate.lean) now prove that local choice does beat $HJ$.

**9. geometry-information.md, "For the linear density".** The bounded positive widths need $f$ bounded away from zero. This holds for $f=\frac12+x$, the density used there, but not for $f=2x$. Name the density.

## The omitted steps, written out

**From loss to score.** $n^{2/3}L=m^{-1}\,nL$. Each node costs $n\beta_I^2$ or $n[(P_n-P)\psi_I]^2$, and unsplit nodes cost $n\beta_I^2$. The interior dyadic contrasts are orthonormal, so Bessel gives $m^2L\ge S$. *Goes through.*

**Clipping and wrapping.** For large $n$ all band nodes have width at most $b/m<1$. A cell inside $[0,1]$ is the same cell whether the tree is clipped, split first at the origin, or wrapped. The contrasts of cut or wrapped cells are orthogonal to the interior ones and cost at least 0, so they are dropped. A wrapped bin that joins the two ends is covered too, and no periodicity of $f$ enters. *Goes through.*

**One observation.** A point lies in at most $D$ band nodes, since widths shrink by a factor at most $1-\eta$. One replacement touches at most $2D$ terms. Each changes by at most $2\sqrt M\cdot2\|\psi_I\|_\infty/\sqrt n\le4\sqrt{M/(\eta a)}\,/m$, because $n|I|\ge am^2$. After the factor $1/m$ the total is $c/m^2$. McDiarmid gives $\exp\{-2u^2m/c^2\}$, which beats a menu of size $e^{o(m)}$ and any polynomial net. *Goes through.*

**Net over origins.** Let $w$ be half the finest band width, so $w\asymp1/m$. All band edges and midpoints lie in $\theta+w\mathbb Z$. Two observations are within $2n^{-4}$ modulo $w$ with probability $O(\|f\|_\infty n^{-4}m)$, and the union over pairs is $O(n^{-5/3})$. On the good event at most one observation is crossed between $\theta$ and the nearest net point. It changes at most $2D$ terms, and at most $O(D)$ nodes enter or leave at the ends, which costs $O(DM/m)$. On the other nodes the counts agree, and $\sqrt n\beta_I$ moves by $O(\sqrt{n/|I|}\,n^{-4})$. Summed over $O(m)$ nodes this vanishes. *Goes through.*

**Expected score of a node.** For slope $s$, $\beta_I=-\frac s2|I|^{3/2}\sqrt{p(1-p)}$ to first order, so $n\beta_I^2\to At^3p(1-p)/4$. The variance tends to $f(x)$, and the summands are $O(m^{-1})$. The limit is continuous in $(t,p)\in[a,b]\times[\eta,1-\eta]$, so convergence holds along every sequence of nodes. Working with a sequence of trees that nearly attains the infimum avoids a possibly nonmeasurable supremum. *Goes through.*

**The split inequality.** $At^3/12-F$ is convex, is 0 at 0, and has derivative 0 up to $d$. It is therefore superadditive, and $t^3-u^3-v^3=3tuv$ gives the first bound. For the second, above $d$ the difference is at most $(ct-B')-(ct-2B')=B'$, and below $d$ it is at most $F(d)=B'/2$. The constant $K$ is right: the slope at $d$ is $Ad^2/4=\frac{6^{2/3}}4A^{1/3}B'^{2/3}$. Also checked at $10^6$ random points, and proved in [Potential.lean](../lean/HaarRisk/Potential.lean) (`F_split`). *Goes through.*

**Freezing $A$ and $B'$.** The minimum is 1-Lipschitz in each argument, $t^3p(1-p)/4\le b^3/16$, and there are at most $D$ nodes of weight at most $1/a$. This is the stated $L^1$ bound. Here $f$ is already continuous, so only $A$ needs an approximant $\tilde A$. Roots have width at most $b/m\to0$, so uniform continuity makes the freezing error vanish. The sum over a subtree leaves $F(t_R)-\sum_jF(t_j)$. Terminal nodes give at most $\frac{Aa^2}{12}\sum_jt_j=\frac{Aa^2}{12}t_R$. With $t_R\ge\eta b$ the rest is $c-B'/(\eta b)$ per unit length. To return to $A$, use $|A^{1/3}-\tilde A^{1/3}|\le|A-\tilde A|^{1/3}$ and Hölder with exponents $3$ and $3/2$. *Goes through.*

**Ends of the interval.** The first level of width at most $b/m$ leaves at most two partial roots, of total length $O(b/m)$. The full roots contain only full nodes. The integrand of the lower bound is integrable, so the lost part vanishes. *Goes through.*

**Limits in $a$, $b$, $M$.** After $n\to\infty$ the errors are at most $a^2\int A/12$ and $1/(\eta b)$, and $\mathbb E\,c$ increases to $H(Af^2)^{1/3}$ as $M\to\infty$. The order of these three limits does not matter. They must come after $n$. *Goes through.*

**Expectation.** $L\ge0$ and the score bound holds with probability tending to one. *Goes through.*

**An independent route.** Merge each partial root with the full root next to it and build a balanced tree on the resulting list of intervals, whose lengths are within a factor 2. Child fractions are at least $\frac14$, and the extra band terms cost $O(DM/m)$. With the net step above, [`band_converse`](../lean/HaarRisk/Band.lean) with the net point as description then gives the translation theorem. So the net lemma is the only part not covered by Lean.

## What the Lean theorems cover

| Declaration | Covers | Does not cover |
|---|---|---|
| `geometry` | Pruning of finite balanced trees with $I(X;Y)=o(m)$, expectation | Continuous shifts. Assumes measurable scores, integrable loss and finite information |
| `geometry_contrasts`, `geometry_probability` | Arbitrary kept sets, constant retained | The same shifts |
| [`prescribed`](../lean/HaarRisk/Kakutani.lean) | Every finite pruning, sample-dependent depth, of one infinite hierarchy that is the same for all $n$ | Menus, trees that change with $n$, unrestricted kept sets |

The file cited for `prescribed` should be Kakutani.lean, not HaarRisk.lean.

## Claims checked in geometry-information.md

* **Information inequality.** The constant $c\sqrt{I/(2m)}$ is right.
* **Arbitrary partitions.** $c=4\sqrt M$ is right. The cases for $mh$ and $nh$ are exhaustive, including cells with bounded expected count. This matches `theorem_one` in [Main.lean](../lean/Information/Main.lean) and `probability_converse` in [Information.lean](../lean/Information.lean).
* **Shifts through families.** An infimum of scores keeps the bounded differences, so the argument is valid given the net step.
* **Two locations.** The formula for $D(t,x)$, the correlation $2/3$, the domination and the capping bounds ($\int A/(12B^2)$ above, $2f/R$ below) are right. Quadrature gives $C_2=0.675621$. I read [certificate.py](../sim/haar_adaptive/certificate.py) line by line and ran it: all roundings go the safe way, and it returns $0.676122$.

## Dependencies

| Input | Status |
|---|---|
| [Potential.lean](../lean/HaarRisk/Potential.lean), [Floor.lean](../lean/HaarRisk/Floor.lean) | Lean. Statements read, not built |
| [wavelet-oracle.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/wavelet-oracle.md) | Draft. Its fixed-basis bound and $C<0.621$ were rechecked here and are correct. Neither is needed for the translation theorem |
| [information-theorem.md](../notes/information-theorem.md) | Theorem 1 in Lean. The lemma in section 2 is correct |
| $0.7217$ for the dyadic tree | Numerical, from split-constants.md. Used only in finding 1 |
| McDiarmid, Lindeberg | Textbook |

## Not checked

* Lean was not built and the axiom report was not rerun.
* The external papers cited in the notes were not opened, so nothing here supports a claim of novelty.
* The experiment `paired.py`, the later sections of information-theorem.md (achievability, large budgets), and the proof of `layout_separation` beyond its statement.
* Whether the best shift has the same limiting constant as the fixed dyadic tree. The note does not claim it.
