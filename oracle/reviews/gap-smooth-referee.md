# Referee report: gap-smooth.md (the gap for smooth positive densities)

*This report is by an AI agent. The proofs in section 3 are mine, and nobody has checked them.*

## 1. Verdict

**Theorem 1 and parts A, B, C, D are correct. Theorem 2 is true, but section 4 does not prove it as written.** It has one real gap (G1) and one false choice (E1). Both can be repaired with what is already in Lean. The repair also makes the proof shorter and the theorem stronger.

| Item | Verdict |
|---|---|
| Part A | Correct |
| Part B | Correct. Dropping convexity is legitimate. The constant is $60$, so $c_0=\frac1{72}$ is safe |
| Part C | Correct for cuts of $f$ itself. Not enough for the shells (G1) |
| Part D | Correct. It needs no lower bound on $\lvert f'\rvert$ |
| Theorem 1 | Correct. Much more is true, with a shorter proof (section 3.2) |
| Theorem 2 | True after repairs G1 and E1 to E4 |
| `Rigid/Interface.lean` | All propositions are true, and none is vacuous. `SharedKnots` is weaker than what is easy to prove. Theorem 2 is not in this file |

**Best simple form.** Only local maxima and minima inside $(0,1)$ matter. If there are none, the best histogram is unique with probability $1-Ce^{-cn^{1/6}}$. If there are some, every $\varepsilon<\frac1{12+6\alpha}$ works with the present shells, and every $\varepsilon<\frac1{6+4\alpha}$ with a better last shell. For $f''\ne0$ at the extrema these are $\frac1{18}$ and $\frac1{10}$.

## 2. Errors and gaps

### G1. A cut for $(g,N)$ is not yet a cut for $(f,n)$. Gap, the main point

*Place.* Section 4: "A cut for $(g,N)$ on the image is a cut for $(f,n)$: an affine map changes the costs of all partitions of an interval by a common factor."

*What is wrong.* `Splits g N w c d τ` speaks about marked minimizers on intervals $[a,b]\supseteq[c,d]$ whose ends are knots with the left count. The affine map helps only if $[a,b]$ lies in the shell, because $g$ is not $f/v$ elsewhere. A best histogram on $[0,1]$ is a minimizer on $[a,b]$ only if it has knots at $a$ and $b$. Nothing in the note gives such knots inside the shell. A bin could reach from the block to the outside of the shell. Also the data outside the image do not have the law of $g$.

*Repair.* Go inwards shell by shell. This works since the first density of `exists_shell_density` for the index $j$ belongs to the **whole zone** $|x-z|\le r_j$, and it is steep for $|x-z|\ge r_{j+2}$. So it covers shell $j$ and shell $j+1$. See section 3.3. No new estimate is needed. In Lean one needs in addition:

* The map $x\mapsto t+sx$ carries marked minimizers (`WinMin`) to marked minimizers. `Zoomed.cost` and `Zoomed.winCounts_eq` are about partitions without marks.
* The event must depend on the data in the zone only, so that `Zoomed.law` applies. Use `Splits` restricted to windows inside the image. The event may fail to be measurable, so work with a measurable set that contains it, or with the event of the cutter.

### E1. One $J$ with the largest order is wrong. Error

*Place.* "Let $\alpha$ be the largest order", and $J$ is defined with this $\alpha$ for all $z$.

*What is wrong.* The bound of the core in `shell_units` needs $n^{1/(4+2\alpha_z)}<2^{J+1}$ with the order $\alpha_z$ **of this point**. With a larger $\alpha$ the core of $z$ is too big. In general
$$
N^{2/3}q_J\asymp n^{\frac23-\frac{3+\alpha_z}{3(4+2\alpha)}} ,
$$
and this is at least $\sqrt n$ as soon as $\alpha\ge\alpha_z+1$. Examples: orders $1$ and $2$ give $n^{1/2}$, orders $1$ and $3$ give $n^{8/15}$.

*Repair.* Take $J_z$ with $\alpha_z$ for each $z$. The exponent $\frac12-\frac1{12+6\alpha_z}$ is increasing in $\alpha_z$. So at the end the largest order decides.

### E2. The interval around the core is not the core. Small gap

*Place.* "For the core take $j=J$."

*What is wrong.* The edge of the core is not a cut. What is left there is the interval between the innermost cuts on the two sides. These lie in shell $J-1$, so the interval is longer than the core, and its count is not bounded by the counts of parts. The same holds for a row that covers parts of two shells: `envelope_row` is about one density.

*Repair.* Take one more shell, so that the innermost cuts lie in the zone $|x-z|\le r_J$. Then one use of the envelope for $g_J$ on this zone is enough. It is the bound $N^{2/3}q_J\le Cn^{1/2-e}$ of the note.

### E3. `envelope` and `envelope_row` are not uniform in the density. Gap in the citation

Both have the form "for this $f$ there is $M$, and for all large $n$". The densities $g_j$ change with $j$, and $j$ goes up to $J(n)$. So neither the constants nor "large" are uniform as cited. **Use `envelope_at`.** Its constants `envCell lo hi Λ b q` depend on the bounds only. `exists_tools_unif` does the same. `exists_local_cuts` is fine: its constants and its threshold serve all $f$ and $U$ with the same `lo hi S κ Λ`.

### E4. The passage to fixed $n$ needs high moments. Gap in the citation

The argument of the note is right. But `defect_transfer` has only $q=4$, and it loses $n^{1/8}$. The note needs $\frac1{2q}<\frac e2$, that is $q>12+6\alpha$. This is $q>18$ already for $\alpha=1$. So one needs a new lemma for all $q$. The proof is the same: Jensen and `poisson_atom_bounds`.

### E5. "Finite order" is not stated precisely. Small

* The text allows a different $\alpha$ on each side. `CritAt` has one $\alpha$ for both sides. The two are not the same for $C^2$: take $f'=x^2$ on one side and $x^3$ on the other. Say "with the same $\alpha$ on both sides".
* For $f\in C^2$ always $\alpha\ge1$, since $|f'(x)|\le C|x-z|$. So "for some $\alpha>0$" promises too much.
* The $\vartheta$ must be smaller than half the distance between any two points of $Z$, and than the distance of an inner $z$ to $0$ and $1$.

### E6. The remark on convex $f$ after part B loses a factor 2. Trivial

If $f'$ is monotone, then $I\le2\operatorname{osc}_Jf$ for the right $e$. So (2.1) follows from $\operatorname{osc}_Jf\le\frac{c_0}2\mathfrak m$, and only for $f\in C^2$. It does not contain [CG, Lemma 2] literally.

### E7. Enough observations between random cuts. One line is missing

The cuts are random, so "all pairs" needs a bound that is uniform in the ends. Use $\sup|W|\le\eta$ with $8\eta\le\mathfrak m\cdot$(least distance), as in section 3 of the note. With the least distance $cr_J$ this fails with probability at most $2e^{-cnr_J^2}$, and $nr_J^2\ge n^{1/2}$ for the $J$ of the note.

### E8. Small points on Lean

* The usable statements for part C are `exists_sideCuts` and `exists_local_cuts`, not `Ready.splits`. The latter needs all the data of one block.
* `CountClt` asks for `Continuous f` on $\mathbb R$. `IsDensity` asks for $f=0$ outside $[0,1]$. So pass to a continuous extension first (`Sloped.exists_cont`, `Bumpy.exists_cont`).
* The step from `IsOptimal` to `WinMin` needs distinct observations, none at $0$ or $1$. This holds almost surely.
* In section 4 the letter $q$ is a length and also a moment.

## 3. A shorter and stronger proof

### 3.1 What the note does not use

Part D needs a distance of at most $\delta$, and $\delta$ is a **constant**. So the cuts need not be close to each other. In particular part D applies

* between neighbouring shells on one side of $z$, and between the first shell and the outside,
* across a zero $z$ of $f'$ at which $f'$ does not change its sign, since $f$ is strictly monotone there,
* next to $0$ and $1$, also if $f'(0)=0$ or $f'(1)=0$, since $0$ and $1$ are shared knots.

So the rows between the end cuts are not left over. One interval around each local extremum in $(0,1)$ is all that is left.

### 3.2 Uniqueness for every strictly monotone $f$

> **Theorem 1\*.** Let $f>0$ be $C^2$ and strictly monotone on $[0,1]$. Then the best histogram is unique with probability at least $1-Ce^{-cn^{1/6}}$. The derivative may have zeros, of any order and any number.

*Proof.* Take $\delta$ from part D. Divide $[0,1]$ into finitely many equal intervals of length at most $\frac\delta4$. In the middle third of each there is a point with $f'\ne0$, because $f$ is strictly monotone. So there is a compact interval $U_i$ around it, on a neighbourhood of which $\kappa\le|f'|\le\frac1\kappa$. Then `KinkedAt f` holds on $U_i$. By `exists_local_cuts` a row of $cn^{1/3}$ blocks in $U_i$ has a cut, up to a probability of $Ce^{-cn^{1/6}}$. For fixed $n$ this costs a factor $C\sqrt n$. So there are shared knots with distances between two positive constants, the larger one at most $\delta$, and $0$, $1$ are among them. Off an event of probability $2e^{-cn}$ there are at least $\frac34nP$ observations between neighbours. Part D applies to each pair. $\square$

This needs no rows of length $\log^3n$ and no small $\eta n^{-1/3}$.

### 3.3 The gap

> **Theorem 2\*.** Let $f>0$ be $C^2$ on $[0,1]$ with finitely many local extrema in $(0,1)$. At each one let $|f'(x)|\asymp|x-z|^{\alpha_z}$, with the same $\alpha_z$ on both sides. Let $\alpha$ be the largest $\alpha_z$. Then for each $\varepsilon<\frac1{12+6\alpha}$
> $$\mathbb E(m^+-m^-)\le n^{1/2-\varepsilon}\qquad\text{for all large }n .$$

Other zeros of $f'$ may be of any kind, if $f$ is strictly monotone between neighbouring extrema.

*Proof.* Poisson model first. Fix an extremum $z$ of order $\alpha_z$, with $J=J_z$ and $e_z=\frac1{12+6\alpha_z}$. Shell $j$ is $r_{j+1}\le|x-z|\le r_j$.

*Step 1: cuts in all shells.* **Claim:** off an event of small probability, for each $j\le J$ there are shared knots $a_j$, $b_j$ with left counts, in the left and in the right side of shell $j$.

* $j=0$. The part of shell $0$ is fixed and $|f'|$ is bounded below there. Use `exists_local_cuts` for $f$ itself.
* From $j$ to $j+1\le J$. Let $H$ be a best histogram. It has the knots $a_j,b_j$ with left counts. So its part between them is a marked minimizer on $[a_j,b_j]$ for $(f,n)$. This interval lies in the zone $|x-z|\le r_j$. So it is also one for $(g_j,N_j)$, where $g_j$ is the density of the whole zone. $g_j$ is steep where $|x-z|\ge r_{j+2}$, and this contains shell $j+1$. By `shell_units` each side of this shell holds at least $cn^{e_z}$ blocks, as $2^j\le n^{1/(4+2\alpha_z)}$. By `exists_local_cuts` one of them has a cut $\tau$. It is a knot of all marked minimizers on **all** windows that contain the block, so also on $[a_j,b_j]$. So $H$ has the knot $\tau$ with its left count. The event does not depend on $a_j,b_j$ or $H$.

There are at most $C\log n$ steps. Together they fail with probability at most $C\log n\,e^{-cn^{e_z/2}}$.

*Step 2: agreement.* Between two neighbouring extrema, and between an extremum and an end of $[0,1]$, take cuts of $f$ itself at constant distances of at most $\frac\delta2$, as in 3.2. With the innermost cuts $a_J$, $b_J$ all distances are at most $\delta$, and at least $cr_J$. By E7 there are enough observations. So by part D all best histograms agree outside of the intervals $L_z=[a_J,b_J]$. Only the shells' innermost cuts are used here.

*Step 3: what is left.* So $m^+-m^-\le\sum_zm^+(L_z)$. $L_z$ lies in the zone $|x-z|\le r_J$. By `envelope_at` for $g_J$ and by `shell_units` $\|m^+(L_z)\|_q\le C_qN^{2/3}q_J\le C_qn^{1/2-e_z}$. No logarithm is needed.

*Step 4: fixed $n$.* As in the note, with E4 and large $q$. The loss is $n^{1/(2q)}$. $\square$

### 3.4 Which $\varepsilon$ is natural

Let the last shell have $2^J\approx n^\gamma$. Then
$$
N^{1/3}q_J\asymp n^{\frac13-\gamma(1+\frac{2\alpha}3)},\qquad N^{2/3}q_J\asymp n^{\frac23-\gamma(1+\frac\alpha3)} .
$$
The first is the number of blocks. It must be a power of $n$, or at least a large power of $\log n$. So every $\gamma<\frac1{3+2\alpha}$ is allowed. The note has $\gamma=\frac1{4+2\alpha}$, which is not the best choice. In the limit
$$
\mathbb E(m^+-m^-)\le n^{\frac{1+\alpha}{3+2\alpha}+\eta}\quad(\eta>0),\qquad\frac{1+\alpha}{3+2\alpha}=\frac12-\frac1{6+4\alpha}.
$$

| $\alpha$ | $1$ | $3$ | $5$ |
|---|---:|---:|---:|
| Exponent with the shells of the note | $4/9$ | $7/15$ | $10/21$ |
| Limit exponent | $2/5$ | $4/9$ | $6/13$ |

This is the natural bound of the method. The zone of radius $n^{-1/(3+2\alpha)}$ is where the noise hides the slope of $f$. It holds $n^{2(1+\alpha)/(3+2\alpha)}$ observations, and the bound is the square root of this. The same square root appears for flat pieces in [CG, Theorem 1]. Whether the true gap is as large I do not know. It may be much smaller, since exact ties need an exact equality.

For Lean I recommend Theorem 2\* with "there is $\varepsilon>0$", or with every $\varepsilon<\frac1{12+6\alpha}$. Then `shell_units` can be used as it is.

## 4. The Lean propositions

### `Rigid/Interface.lean`

| Name | Says what the note says? | True? | Edge cases |
|---|---|---|---|
| `CommonKnots` | Yes | Yes | $n=0$: all heights are $\frac00=0$, so all forces are $0$. Inner knots lie in $(0,1)$, so continuity on $[0,1]$ is enough. Zeros of $f$ and empty bins do no harm |
| `IsBest` | Yes | | For any set $A$ of knots. If there is no best list, nothing is claimed |
| `Rigidity` | Yes, slightly more general ($m$ is any lower bound, $A$ any set) | Yes | $0<n$ is asked. $f'$ and $f''$ are continuous on $[a,b]$, so no integral is junk. The derivative within the interval at the ends is what the proof uses. The condition on $A$ allows to insert a knot of one list into the other. Knots at one place with different counts are covered |
| `Smooth2` | Yes | | $f$ jumps to $0$ outside $[0,1]$. The derivative within $[0,1]$ is right for this, and it is unique |
| `Shared` | Yes | | If $X$ has no best histogram, `mem` is empty. This has probability zero |
| `SharedKnots` | Yes | Yes | `.real` of a set that is not measurable is its outer measure. This is the strong reading. The integral is not affected |
| `Agreement` | Yes | Yes | $n=0$ is excluded, and must be: there all partitions are best. At $z_1=p_1$ both lists have only the knot $p$ |
| `UniqueBest` | Yes | Yes | Uniqueness of the list of knots with counts. This is stronger than uniqueness of the function |

**Not vacuous.** $f=\frac12+x$ on $[0,1]$ satisfies `Smooth2` and has $f'\ne0$.

**Weaker than what is easy.** By 3.2 one can prove `SharedKnots` and `UniqueBest` with "$f$ is strictly monotone" in place of "$f'\ne0$". Then the steps in `SharedKnots` can be between two constants $c(\delta)$ and $\delta$. The rate $n^{-k}$ can stay.

**The parts fit.** `UniqueBest` follows from `SharedKnots`, `Agreement`, `exists_optimal` and a bound for $\sup|W|$. The number $\frac34nP$ is not a part of `SharedKnots`. It must be added in this step.

### Theorem 2

It is not in `Interface.lean`. There is a trap. `mMax` and `mMin` have no lemma on measurability, and the integral of a function that is not measurable is $0$ in Lean. So a bare statement on the integral could be true for a wrong reason. State integrability too, or use `hiCount` and `loCount`, which are measurable (`H1Counts/Public.lean`).

While I worked, a new file `Rigid/GapInterface.lean` appeared. I read it, but I was not asked to referee it, and it may still change.

* `SmallGap` states integrability, so it avoids the trap. It uses `CritAt`, so it has the same order on both sides (E5). I believe it is true.
* `FewHard` fits the proof of 3.3. A cut found by going inwards satisfies `Splits g n w 0 1 τ`, and `CutList` allows $c=0$, $d=1$. `Easy` allows a constant distance and asks for monotonicity only, so it uses 3.1. I believe it is true too.

## 5. What I checked, and how

**Part A.** I went through the proof for $f$ continuous on $[0,1]$ only. The sign argument for the counts is right: a knot with the left count can move to the left. The formula for `force` is the derivative of the loss in the place of the knot.

**Part B.** I recomputed all steps.

* Steps 1 to 3 of [CG, Lemma 2] use monotonicity of $f$ in three places: $G_B\ge0$, the single point where $f=\bar f_B$, and $\sum_B\operatorname{osc}_Bf\le\operatorname{osc}_Jf$. They do not use convexity.
* $D$ is Lipschitz and $f'$ is $C^1$, so the integration by parts is right for each of the two ends.
* $\int_J|\beta|\le16cI$, $|J||\psi(e)|\le2(16+4)cI=40cI$, and $2c\le\frac2{\mathfrak m}(40+4+16)cI$. So $c\le\frac{60I}{\mathfrak m}c$.
* $w\le\frac2{\mathfrak m}$ and $\sup w\le2\inf w$ need $8\operatorname{osc}f\le\frac12\mathfrak m$, which holds for $I\le\frac{\mathfrak m}{72}$.
* The last step needs $G_B>0$ inside of bins. This is strict monotonicity. **A lower bound on $|f'|$ is used nowhere.**

**Part D.** The heights are at least $\frac34\mathfrak m-\frac1{40}\mathfrak m=0.725\,\mathfrak m$, and half of $\frac{81}{80}\mathfrak m$ is $0.507\,\mathfrak m$. A knot keeps its force in a part, since its neighbours stay. The null set comes from part A and does not depend on $a$, $b$.

**Section 4.**

| Question | Answer |
|---|---|
| Enough blocks for all $j<J$ | Yes. $N^{1/3}q\ge cn^e$ is recomputed: $\frac13-\frac{3+2\alpha}{3(4+2\alpha)}=\frac1{12+6\alpha}$. It holds for each $\alpha>0$, and $n^e$ beats $\log^3n$. One must use $\alpha_z$ (E1) |
| Other exponents | $N^{1/3}\le2n^{1/2-2e}$, which is better than stated. $N^{2/3}q_J\le Cn^{1/2-e}$. Both right |
| Uniform constants of `exists_local_cuts` | Yes. All $g_j$ have the bounds $\frac14$, $\frac74$, $S$, and one pair $\kappa,\Lambda$. The threshold is for $N\ge n$ |
| `KinkedAt` on the image of the shell | Yes. The densities of the two sides have it everywhere, the density of the zone for $\lvert x-z\rvert\ge r_{j+2}$ |
| $z=0$ or $z=1$ | `exists_shell_density` allows it. By 3.1 nothing is left there |
| Same sign of $f'$ on both sides | The core of the note does no harm. By 3.1 nothing is left there |
| Observations between two cuts | Right with E7 |
| Sum of $\log n$ pieces | Right by the triangle inequality, if the constants are uniform (E3). Not needed after 3.1 |
| Fixed $n$ | Right with E4 |
| Bad event | Right. Its probability is smaller than each power of $n$. By Cauchy and Schwarz, or by $m^+\le n$ for fixed $n$, it adds $o(1)$ |

**Numerical experiments** (python, double precision; they can refute, not prove).

* *Part B.* $n=5$ on $[0,1]$, $f=1+\epsilon g$ with $g'$ the square of a random polynomial. So $f$ is increasing, in general neither convex nor concave, and $g'$ may have zeros. I computed the stationary chain by Newton's method for each choice of counts. Then I compared each pair with the best list that uses knots of both. Part B says that the two are never both best. I ran $\epsilon=0.004$, $0.1$, $0.3$, with $310$, $284$ and $234$ densities. The larger of the two losses was always above the best, by at least $2.8\cdot10^{-7}\epsilon^2$. For the control $1+\epsilon\cos2\pi x$, which is not monotone, the difference is $0$. The last two values of $\epsilon$ are outside the range of part B.
* *Part D and Theorem 1\*.* $n=2,3,4,5$, with $4000$ samples each. I minimized the loss for each choice of counts and compared the best two. A tie with positive probability shows as a mass at $0$.

| Density | Share of samples with a difference below $10^{-9}$, $n=2,3,4,5$ |
|---|---|
| $1+0.8(x-\frac12)^3$, $f'=0$ inside | $0,\ 0,\ 0,\ 0$ |
| $1+0.1\cos\pi x$, $f'=0$ at both ends | $0,\ 0,\ 0,\ 0$ |
| Control $1+0.1\cos2\pi x$ | $0.495,\ 0,\ 0.159,\ 0.0003$ |

* *Theorem 2.* I checked all exponents, and the failure in E1, with exact fractions. I did not simulate the gap for large $n$.

**Not done.** I ran no Lean build. I took [CG] sections 1 to 3 and the cited Lean theorems as proved, and compared only their statements with their use here. I read the proofs of `exists_shell_density`, `shell_units`, `shell_bounds` and `Ready.splits` as far as needed for G1.
