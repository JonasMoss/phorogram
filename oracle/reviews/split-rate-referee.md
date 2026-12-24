# Referee report on split-rate.md

*This report was written by an AI agent (Claude). No human has checked it.*

Read: [split-rate.md](../notes/split-rate.md) in full, [split-constants.md](../notes/split-constants.md), sections 1 to 3 of [brownian-constant.md](../notes/brownian-constant.md), Lemmas 0 and 3 of [mesh-excess.md](../notes/mesh-excess.md), and [check_lower.py](../sim/splitconst/check_lower.py). Formula (1) of split-constants.md was taken as given.

**Verdict.** Theorem 1, Corollary 2, Theorem 3 and Proposition 4 are correct as proved. I found no fatal error and no gap that needs a new argument. No exponent changes. The one finding of substance is in the heuristic section 4: the lower end $\frac23$ of its range is not supported and should be $\frac12$ (finding 1). The other findings are matters of wording.

## 1. Verdict per statement

| Statement | Verdict |
|---|---|
| Proposition 4, Step 1 (merge tree) | Correct |
| Proposition 4, Step 2 (zeros of the bridges) | Correct |
| Proposition 4, Step 3 | Correct, all constants rederived |
| Proposition 4, Step 4 | Correct, the margin $\frac12\sum x_i$ is enough |
| Proposition 4 implies Theorem 1 | Correct, $\kappa$ is absolute for all $A\ge1$ |
| Corollary 2, with the lattice case and the remarks on menus and patterns | Correct |
| Theorem 3 | Correct |
| Display with $q$ equally spaced fractions | Correct, one line is missing (finding 3) |
| Section 4 | Clearly labelled. The end $2$ is plausible as a first-moment heuristic. The end $\frac23$ is not (finding 1) |

## 2. Findings, by severity

**1. (Moderate, heuristic only.) The lower end of the exponent range should be $\frac12$.** Section 4 takes the probability $\varepsilon^{3/2}$ that a fixed position is $\varepsilon$-good and concludes $\varepsilon\approx q^{-2/3}$ for $q$ positions per knot. This is a first-moment count. It shows when the expected number of good positions reaches one, so it can only bound the excess from below.

* The mean is dominated by rare knots. A typical optimal knot has $|\kappa_p|$ of order one. Around it the path stays on one side, and the set of $\varepsilon$-good positions has measure about $\varepsilon^2$, not $\varepsilon^{3/2}$. The value $\varepsilon^{3/2}$ comes from the fraction $\sqrt\varepsilon$ of knots with $|\kappa_p|\lesssim\sqrt\varepsilon$, each with a good set of measure $\varepsilon$. A partition needs most of its knots to be good, so without extra cuts the scale is $q\varepsilon^2\approx1$, or $\varepsilon\approx q^{-1/2}$.
* The repository has a proved example. A mesh of width $\frac1r$ offers $r$ positions per unit length. The count of section 4 without extra cuts would give $r^{-2/3}$. Theorem 2 of mesh-excess.md gives the exact order $r^{-1/2}$.

*Repair.* Give the range as $\frac12$ to $2$, and say that $\frac23$ is what the first moment allows without extra cuts. The value $\frac12$ also agrees with the last sentence of section 3. The measured exponent $0.86$ lies inside either range.

A smaller remark on the same count. If the two cells have different lengths $a<b$, moving the knot into the longer cell gains bias $\approx\frac{b^2-a^2}4u$ at distance $u$. So the bridge must stay outside a parabola $\sqrt{cu}$ with $c=\frac{(b-a)ab}4$ there, and not only avoid zero. This makes the probability smaller by a power of $\varepsilon$ that depends on $b-a$. The exponent $\frac32$ is therefore right only for nearly equal neighbours.

**2. (Minor.) The description of the test is too strong in two places.**

* "(1) and (2) hold": the script does not use zeros. For the second bound it takes the best gain $\frac{z(h-z)h}4-\frac{h\,B(z)^2}{z(h-z)}$ over mesh points, where $B$ is the bridge. That is a sound test of the idea behind (2), but not of (2) with $\zeta_i$. The script also asserts $b_w\le\frac12\beta_w$, while the note claims and proves $\frac14$.
* "stays below $2.3$" is true for the runs reported, but it is not the supremum, even below 300 cells. Hill climbing gave $2.333$ with 255 cells. The constant sequence $x_i=0$ gives $2.295$ with 255 cells and $2.364$ with $2^{17}-1$ cells.

*Repair.* Say that the test covers a mesh version of (2), and replace "below $2.3$" by "at most about $2.4$ in all runs".

**3. (Minor.) $C_S$ for equally spaced $S$.** The display before section 2 uses that $P_S$ is constant. One line is missing: $S$ contains $\frac1{q+1}$ and $\frac q{q+1}$, so the group contains $\log(q+1)$ and $\log q$. Their ratio is irrational for $q\ge2$, since $q$ and $q+1$ are coprime. So the group is dense.

**4. (Minor.) Theorem 1, wording.** $\mathcal T_L$ may be infinite, so $\min$ should be $\inf$. It is measurable because the family is countable. $N=0$ has one partition, and Proposition 4 excludes it. This is harmless: for $L>12$ it has at most $\frac L6$ cells and falls under the first case. Say so.

**5. (Minor.) Theorem 3, wording.**

* The fine mesh must contain both ends of the block. Lemma 3 is stated for $\varepsilon>0$. Its first claim holds for $\varepsilon=0$, because removing a knot changes the cost by $\frac{ab(a+b)}4-\kappa^2\frac{ab}{a+b}\ge0$. The other two claims are empty there and are not used.
* "By induction each node is an interval whose ends are within $\sigma$ of knots" should include the second half of the induction: a node with ends $t_{p_i},t_{p_j}$ contains exactly the unused knots $p_{i+1},\dots,p_{j-1}$. They lie at distance at least $3\sigma$ from its ends, since $\rho\ge4\sigma$. A shifted knot lies at least $2\sigma$ inside. This gives the order, and that the final tree has exactly the shifted knots.
* After the last piece has joined, the last group consists of one cell and runs of total length below $2\rho$. The bound stays true with another $K$.

**6. (Remark.) The size of $\kappa$.** My bookkeeping gives $13.9\,(N+1)$ for the exponent in (3), so $K_1\le e^{35}$. Only large $N$ matter for Theorem 1, and there $e^{17.5}$ suffices. This gives $\kappa$ of order $10^{-19}$ in Theorem 1 and $10^{-20}$ in Corollary 2. The result is one about the power of $q$. For any practical $q$ the bound is numerically empty, and the note could say so.

## 3. What I verified by proof

**Step 1.**

* Each $Y_w$ is a unit vector in the span of the increments inside the merged interval, orthogonal to its total increment. Later merges use only that total, and disjoint merges use disjoint increments. So the $Y_w$ are orthonormal. The tree depends on $T$ and $\varepsilon$ only.
* First merge at $v$: the merged pieces are the side $\ell$ and the top, both inside $v$, so $ab(a+b)\le\ell\,\ell_v^2$. Second merge: $a+b=\ell_v$. Hence $b_w\le\frac14\beta_w$ in both.
* The cases for $w'$ inside $w$ are complete: inside the merged side ($\beta_{w'}\le\ell^3$), the first merge at the same $v$, or inside the shorter side.
* So $\{u_w\ge t\}$ contains with $w$ every merge inside $w$. Such a set can be carried out alone, and the change of cost is the same sum. Integration over $t$ gives (1).

**Step 2.** $z(h-z)\ge\frac h2\min(z,h-z)$. The function $\arcsin\frac s{1-s}$ is convex on $[0,\frac12]$ with end values $0$ and $\frac\pi2$, so it lies below $\pi s$. This gives $2s$. The formula for $p(s,1-s)$ is used correctly.

**Step 3.** $\frac{u_wb_w}{2\varepsilon}\le\frac18$. The factors are $e^{1/8}(1+\frac{u_w}\varepsilon)^{-1/2}\le e^{1/8}\sqrt{\max(\varepsilon,\beta_w)}$ and $\frac2{\theta h}=\frac{32\varepsilon}{h^3}$. Adding half of each bound is allowed although (1) may be negative.

**Step 4.**

* Every cell is the top of exactly one block. $x_c$ is used at most twice with weight 1 and once with weight $\frac12$.
* A maximal block $V$ of cells of level at most $\theta$ does arise in the recursion, because every block that strictly contains it has a top outside $V$. Inside $V$ the list of the $m$ cells is halved.
* All depths but the last are full. For the halving constant, with $m=a2^D$ and $1\le a<2$, the full depths give at most $\frac{\log a+2\log2}a\,m$, and the last one at most $\frac me$. Together this is at most $1.76\,m$.
* Both concavity steps are the log-sum inequality, once over disjoint blocks at one depth and once over the disjoint $V$ of one level.
* The Gibbs step has $\log\frac1{1-e^{-1/6}}=1.874$, and $\sum_\theta\theta M_\theta\le\sum x_i$. So the totals are $\frac52+\frac12=3$, exactly what (3) pays. All constants are absolute and there is no loss in the number of levels.

**Proposition 4 implies Theorem 1.** The numbers fit: at most $\frac L6$ cells cost at least $3L$, $\frac{\eta L}\varepsilon=\frac L6<N+1$, and $AK_1\sqrt\varepsilon=e^{-3}$. The sum is a geometric tail. The passage from probability to mean uses only $E\ge0$. $\varepsilon\le1$ holds for all $A\ge1$, and $A$ near 1 is not special: $\kappa=\frac1{6e^6K_1^2}$.

**Corollary 2.** Different trees may give the same partition, which only helps. Theorem 1 holds along every sequence $L\to\infty$, so $P_S(x)\ge C+\kappa/q^2$ for every $x$, also in the lattice case. For node-dependent menus the labels are chosen from the root down, so $q^N$ still bounds the count for each shape. For patterns, grafting one tree onto the leftmost leaf of another is injective. So the counts are supermultiplicative and at most $(3+2\sqrt2)^N\le6^N$. The number of labelled nodes is at most $N$.

**Theorem 3.**

* The fraction nearest to $\frac12$ is within $\frac\delta2\le\frac18$ of it, and blocks have length in $[\ell,4\ell]$. The boundary cost follows from $A(T)-D(T)\le K$ and $D(T)\le CT$.
* (5): $\frac{(r+h)^3-h^3}{12}\le\frac14r(r+h)^2$ for a run of length $r$.
* Averaging over consecutive groups does not raise the total variation: choose in each group where the averages turn a member beyond the average.
* The nearest point of $S$ to $p$ is within one full gap, also when $p$ lies in the first or last gap, and is always strictly inside the node.
* (6): with $x=\frac{2\sigma}\rho\le\frac12$ one has $\frac1{1-x}\le1+2x$ and $(1+x)^3\le1+4.75x$. The summation by parts is right, as $e=0$ at the block ends.
* The choice of $\rho$ and $\ell$: $\rho\le1\le\ell$ hold for all $\delta\le\frac14$, since $\delta\Lambda\le0.52$, after reducing to $\sigma\Lambda\le1$. $4\sigma\le\rho$ means $64\sigma^2\le\Lambda$, true for small $\delta$. For moderate $\delta$ the right side is bounded below, and the crude tree is enough.

## 4. What I checked by computer

All code is new and was not taken from the repository.

* **Proposition 4 directly.** 24,000 paths per pattern on a mesh of 192 points, optimum by dynamic programming. The mesh optimum is above the free one, so the test is conservative. Nine patterns with 2 to 5 cells of lengths $0.04$ to $2$, $\varepsilon\in\{1,0.3,0.1,0.03,0.01\}$, and three cells of length $\varepsilon^{1/3}$ for $\varepsilon$ down to $0.003$. In all 49 cases the mean of $e^{-E/\varepsilon}$ was below the explicit product in Step 3, by a factor between $1.4$ and many orders of magnitude. (Mean)$^{1/N}/\sqrt\varepsilon$ was never above $0.75$. For cells of length $\varepsilon^{1/3}$ it stayed between $0.66$ and $0.75$, so the factor $\sqrt\varepsilon$ per knot is sharp there, as section 4 says. For very small $\varepsilon$ with long cells the means rest on few paths and show only that nothing goes wrong.
* **Step 4.** Constant, ruler, exponential, sparse, ramp, random walk and Cauchy sequences. The block length bound and (4) were asserted for each one. The exponent divided by $N+1$ was at most $2.364$ up to $2^{17}-1$ cells, and $3\sum\log n_{v(c)}-\frac12\sum x_i$ at most $3.04\,(N+1)$. The values settle with growing length. The largest halving constant for $m\le5000$ is $1.606$. Lengths were summed in logarithms up to $2^{14}-1$ cells. The runs with $2^{17}-1$ cells used plain sums, which lose digits for the sequences with a huge range, but not for the constant and ruler sequences that gave the maxima.
* **Theorem 3.** 300 cases (100 optimal partitions, three values of $\rho$, random menus, random order of the cuts). Every cut was strictly inside its node, the order was kept, all knots were used, $|t_p-p|\le\sigma$, the total variation never increased, and (5) and (6) held with room.
* **Counts.** The number of plane trees without single-child nodes is at most $6^N$ for $N<200$.

## 5. What I did not check

* Formula (1) of split-constants.md and the Lean files behind it, beyond reading the statement with $(q+1)^{-10}$.
* The proof of Theorem 2 in mesh-excess.md, used in finding 1, and the numbers of the simulation quoted from split-constants.md.
* The remark that the exponent in Theorem 3 can be raised to $\frac12$. It is plausible and labelled as not written.
* The heuristic probabilities in section 4 by simulation. Finding 1 rests on the argument given there and on the quoted theorem.
