# Referee report on section 4 of clt-class-lean.md (a smooth maximum)

Subject: the design (b) in [clt-class-lean.md](../notes/clt-class-lean.md), sections 4.1 to 4.5. I compared it with the Lean files in `lean/CountClt`. I ran no Lean build. Names in code font are existing Lean names unless I say "new".

## Verdict

The idea is right and I expect the theorem to be true. The scaling is exact, the geometric sum works, and the bound $\alpha<\frac32$ is correct for the method. The design is not ready to be typed in. There are four gaps that change statements, and two simplifications that remove most of the risk named in 4.5.

| Point | Verdict |
|---|---|
| 1. Scaling, sample sizes $n/k_j$ | Correct. Different sizes per shell are allowed. Most of the lemma is already in Lean |
| 2. Rows of blocks between $f$ and $F$ | Does not work from `HasCutter F` as written. It can be avoided |
| 3. $\operatorname{Var}m(Z)\le C\vartheta n$ | Correct after two repairs: the choice of $F$ (E1) and the core step (E3) |
| 4. $\alpha<\frac32$ | Correct. It comes only from the crude envelope. The class text must say it |
| 5. About 1600 lines | Too low. My guess is 2000 to 2700 |
| Not in the note: passage to fixed $n$ | Gap (E2). The Lean proof cuts at the median, which can be the critical point |

## Errors and repairs

### E1. The constant $C$ is not independent of $\vartheta$ with this $F$

In 4.2 the shells start at $\vartheta$. So $F$ depends on $\vartheta$, and so do all constants of the theorems for $F$. Then "$C$ independent of $\vartheta$" in 4.3 has no proof. The normal limit needs exactly this, as $\vartheta\to0$ is taken after $C$ is fixed.

One density cannot do both jobs. If $F$ is fixed from $\vartheta_0$, then 4.4 fails: between $\vartheta$ and $\vartheta_0$ the density $f$ is not a shift of $F$.

**Repair.** Use two densities.

* $F$ is built once, from the shells $2^{-j}\vartheta_0$ for a fixed $\vartheta_0$. Take $\vartheta=2^{-J}\vartheta_0$. Then $Z(\vartheta)$ is a union of shells of the same $F$, and $C=C(F)$ serves all $J$.
* $G_\vartheta=f$ outside $Z(\vartheta)$, with a steep zigzag inside that has the same end values and the same mass. $G_\vartheta$ is kinked. If $f$ has finitely many steep pieces outside $Z(\vartheta)$, this is `kinked_of_pieces`. If $f$ is only kinked there, one more lemma is needed: finitely many kinked parts side by side are kinked. Its constants depend on $\vartheta$. This is harmless, because the window length $L$ is chosen after $\vartheta$. The $F$ of the note can also play this part.

The order is: $\varepsilon$, then $\vartheta$ with $C(F)\vartheta\le c\varepsilon^2$, then $G_\vartheta$ and $L$, then $n$.

### E2. The passage from the Poisson model to fixed $n$ cuts at the median

`exists_grid_approx` uses `HalfGrid f q k p`. The median $q$ is a knot, and `near_iid` treats $[0,q)$ and $[q,1)$ as two parts of probability $\frac12$. The defect at $q$ goes through `defect_transfer`, which gives
$$(\mathbb E_nD^2)^2\le C\sqrt n\;\mathbb E_{\mathrm{Poi}}D^4 .$$
So the standard deviation loses a factor $n^{1/8}$, and one needs $\|D\|_4=o(n^{3/8})$. The size $n^{1/3}$ of a normal point is fine.

For a symmetric bump the median **is** the critical point. There the defect has the size of the core:

| $\alpha=1$ | size of $D$ | after the loss | needed |
|---|---|---|---|
| crude envelope | $n^{7/15}$ | $n^{0.592}$ | $o(n^{1/2})$ |
| true size of the core | $n^{2/5}$ | $n^{0.525}$ | $o(n^{1/2})$ |

Both fail. In general the crude bound works only for $\alpha<\frac3{14}$ and the true size only for $\alpha<\frac12$. So the most natural example of the theorem is not covered by "a new version of `exists_approx`" with the same grid.

**Repair.** Never cut at a critical point. Cut $[0,1]$ at the ends of all zones, and at $q$ if $q$ is not a critical point. For small $\vartheta$ the median is then either a critical point or outside all zones. All cut points are now normal points of $f$, and every part has probability at most $\frac12$:

* a part outside the zones lies on one side of $q$,
* a zone is small.

Each part is transferred with a bounded factor by the local half of `iid_transfer`, which needs a complement of mean at least $n/2$. Only the defects at normal points pay $n^{1/8}$. In Lean, `HalfGrid` must be replaced by a grid with finitely many parts. The window probabilities are then no longer equal, but `window_clt` asks only for a probability between $c/K$ and $1/(cK)$.

`poisson_mean_lower` also cuts at the median and needs `PointDefect f` there. It has to use the same parts.

### E3. The core has no cut on its own side

4.3 bounds "the defect at the end of $D_j$" by the distance to the next cuts. `point_defect_at` needs a cut on **both** sides of the point. At the last shell there is none on the side of the core.

**Repair.** Treat both sides in one step. With $Z_j=D_j^L\cup Z_{j+1}\cup D_j^R$ write
$$m(Z_j)=m(D_j^L)+m(Z_{j+1})+m(D_j^R)+\Delta_j .$$
For the last shell take one cut $\kappa_1\in D^L$ and one cut $\kappa_2\in D^R$. Then $\Delta$ and the count of the core are together at most three envelopes of $[\kappa_1,\kappa_2]$, which has the length of the core. If $x_0$ is $0$ or $1$, one side is empty and the end of the interval takes the place of the cut.

### E4. `HasCutter F` cannot give cuts for $f$

There are three separate reasons.

1. `HasCutter` ends with `Splits F`. This speaks about optimal partitions for $F$, also outside $D_j'$. It says nothing on partitions for $f$ that leave the shell.
2. The event $G$ is hidden behind an existential. From $w\in G$ one learns only `cut` and `middle`, not that the path has the shape. So the step "a block with the shape" cannot be read off. One has to use `shape_prob` directly.
3. The block length $b$ is the wrong one. In `steep_cut` it is $b=4(2+2m)+4$, and $m$ comes from the constants for long bins. Here the long bins are those of $f$. So $b$ must be chosen from the constants of $f$, before the event is chosen.

Also missing in the text: a row must keep a distance of at least $\log^2n$ units from the ends of its shell. Else the near guards leave the shell, where the data of $F$ and $f$ differ in scale.

**Repair.** See S1. The route through $F$ is not needed for the cuts at all.

## The five questions

### 1. The scaling

*Exactness.* With $x'=kx+s$, $n'=n/k$, $F(x')=f(x)$: the fitted height is $N/(n|I|)=N/(n'|I'|)$, the cost is equal, and $nf\,dx=n'F\,dx'$. I checked the cost identity in exact arithmetic for 2000 random cases (quadratic $f$, random $k=1/q$, $n$, $N$). No failure.

*Is it allowed that the shells have different sample sizes?* Yes. `HasCutter F` is a statement "for all large $n$" with $b,p$ fixed. It is used at each $n_j=q_jn\ge n$ separately, and one threshold $n_0(F)$ serves all $j$. The theorem for $F$ at size $n_j$ is used only for a function of the data in $D_j$. The results are combined by the triangle inequality in $L^2$. This needs no joint law.

What must be said: there is **no** Poisson sample of $F$ that contains all shells at once. Only the law of the data in one shell is transported. So the lemma is for functions measurable for `countField` of the shell.

*Conditions.* One needs $k\le1$ on $Z(\vartheta_0)$, so that $1/k_j$ can be an integer within a factor 2. This holds for small $\vartheta_0$, since $k\to0$. A shell needs at least $b$ units for `defect_variance`.

*Most of it exists.* The law is `move_law` with $r=n$, $q=n_j$. For the counts, `winCounts_eq` writes the problem on $[a,b)$ as a problem on $[0,1]$ with `unitTarget` and `unitSample`. Both are the same for $(f,n,[a,b))$ and $(F,n',[a',b'))$, because $n(b-a)=n'(b'-a')$. With `oracleCounts_congr` this is a short proof. I guess 100 to 150 lines for both parts, with the step from events to moments.

### 2. Rows of blocks

See E4 for what fails and S1 for the way around. The parts that are right:

* the shape event is local and has the same probability for $f$ and for $F$ in a shell,
* far guards fail with probability $e^{-c\log^2n}$ or less, by `guard_tail` with $B=0$ and $q=\log^2n$,
* `run_prob` gives $Ce^{-c\sqrt K}$ for $K$ blocks, so $K=\log^4n$ gives $e^{-c\log^2n}$.

`run_prob` uses only the fields `event` and `likely` of `Cutter`. So its hypothesis can be weakened without any change in the proof.

*Long bins.* The argument in 4.3 is right. Here are the constants. Let the bin have length $H$, and let $R$ be the distance from $x_0$ to its farthest point. Then $H\le2R$. The part of the bin at distance between $R/2$ and $R$ on that side has length at least $H/4$. Its slopes are at least $k(R/2)/\Lambda\ge k(R)/\Lambda^2$. All slopes in the bin are at most $\Lambda k(R)$. So
$$\text{bias}\ge\frac{k(R)^2H^3}{768\,\Lambda^4},\qquad\text{bias of }J\text{ equal parts}\le\frac{\Lambda^2k(R)^2H^3}{J^2},$$
and $J^2\ge1536\,\Lambda^6$ is enough, for all shells. The factor $k(R)^2$ only helps against the noise, since $k(R)\ge k(y)/\Lambda$ at a block near $y$. This uses that $k$ is increasing.

This covers bins inside $Z$. For the shell ends inside $Z$ that is all one needs, if the problem is $m(Z)$. `Splits` quantifies over all $0\le a$, $b\le1$, so a version for $a,b\in Z$ is needed. Bins that leave $Z$ matter only at the two ends of $Z$. There $\vartheta$ is fixed, and a bin across a block near $\pm\vartheta$ contains a steep part of a fraction $\kappa_\vartheta$. Constants that depend on $\vartheta$ are allowed there.

### 3. The variance of the zone

* *Shells.* `defect_variance` for $F$ at $n_j$ gives $C\,k_j|D_j|\,n_j=C|D_j|n$. Correct.
* *Sum.* $\bigl(\sum_{j\ge0}\sqrt{C2^{-j}\vartheta n}\bigr)^2=C\vartheta n\,(1-2^{-1/2})^{-2}<12\,C\vartheta n$, and a factor 4 for the two sides. No independence is used. Correct, with $C=C(F)$ after E1.
* *Defects.* On the good event the defect is at most two envelopes of an interval of $\log^4n$ units. With the envelope of $f$ this is $n^{1/3}k_j^{-2/3}$ up to logarithms. Correct. $k_j$ need not decrease by a fixed factor, so the sum over $j$ is not always geometric. But there are $O(\log n)$ shells, so the sum is at most $\log n$ times the last term. On the bad event use the envelope of $Z$ and Cauchy-Schwarz. Fine.
* *Core.* No slope and no local unit is needed. The envelope holds for every positive Lipschitz density. Correct after E3.

### 4. Where $\frac32$ comes from

With $\log^4n$ units in the last shell, $y_c=n^{-1/(3+2\alpha)}$ up to logarithms. The crude envelope of the core is $n^{2/3}y_c=n^{(3+4\alpha)/(3(3+2\alpha))}$. This is $o(\sqrt n)$ if and only if $8\alpha+6<6\alpha+9$, so $\alpha<\frac32$. The defect of the last shell, $n^{1/3}k_c^{-2/3}$, has the same exponent. So both uses of the crude envelope give the same bound.

The true size is $n^{(1+\alpha)/(3+2\alpha)}$, which is below $\sqrt n$ for every $\alpha$. So $\frac32$ belongs to the method and not to the theorem.

*A cleaner way to stop.* Stop at $y_*\approx n^{-1/6}/\log n$ and not at a number of units. The core then has at most $\sqrt n/\log n$ bins, for every $f$. The last shell still has $n^{(3-2\alpha)/18}$ units up to logarithms. This is a positive power if and only if $\alpha<\frac32$. The defects are at most $n^{1/3+\alpha/9}$ up to logarithms, again below $\sqrt n$ if and only if $\alpha<\frac32$. For $\alpha=1$ this is $n^{4/9}$. No equation for $y_c$ has to be solved.

*The class must say it.* The text allows "any $\alpha>0$" and a general $k$. For the 1600-line version the condition is: there are $c>0$ and $\alpha<\frac32$ with $k(y)\ge cy^\alpha$ for small $y$. The sentence on all analytic densities is not covered by that version. For analytic $f$ the exponent $\alpha$ is an integer, so only $f''(x_0)\ne0$ is left. An inflection $x^3$ is $\alpha=2$. Section 6 says this correctly.

*All $\alpha$ is cheaper than stated.* 4.3 asks for a second density that contains all scaled cores. This is not needed. `envelope_at` has explicit constants that depend only on `Bounds f lo hi Λ`. Scale the core, or two neighbouring shells, and fill up to a density. The slopes are at most a constant, so the bounds are the same for all $n$ and $j$. The defect is then $n^{1/3}k_j^{-1/3}$ up to logarithms, and it is $o(\sqrt n)$ for every $\alpha$. In this version stop at $\log^4n$ units again.

### 5. The number of lines

| Part | Note | My guess |
|---|---|---|
| Scaling: counts, law, moments | 200 | 100 to 150 |
| Filling lemma, $F$, $G_\vartheta$ | 200 | 350 to 450 |
| Long bins, `Splits` on a part | 200 | 150 to 200 |
| Cuts in every shell | 250 | 200 to 250 |
| Variance of the zone | 300 | 350 to 450 |
| Lower bound | 200 | 250 to 350 |
| Grid with parts, transfer, approximation | 250 | 400 to 500 |
| Class, final theorem, example with $f''\ne0$ | not listed | 200 to 300 |
| **Sum** | 1600 | **2000 to 2650** |

These are guesses. The largest differences are E2, the second density, and the last line.

## Shorter routes

**S1. Uniform versions of Lemma 3 and Lemma 5 in place of rows carried from $F$.** For shell $j$ let $f_j$ be the density on $[0,1]$ that contains the image of the whole zone $Z$ under $x'=k_j(x-x_0)+\frac12$. Its length is at most $2k_j\vartheta$, so it fits. Fill the rest to mass 1, with values between fixed numbers $lo$ and $hi$. By the scaling lemma, the problem $(f,n)$ on any part of $Z$ is the problem $(f_j,n_j)$. In shell $j$ the slopes of $f_j$ are of size 1. Then:

* `Guard`, `noise`, `Ready` and `Shape` stay as they are, with the unit $n_j^{-1/3}$. No version with a second scale is needed.
* `shape_prob` depends on the law only through `Steady μ lo hi`. The constants $q,N$ in `point_prob` and `curve_prob` are built from $m,M,K,b,\delta$ alone. So only the order of the quantifiers changes.
* `run_prob` depends on $f$ only through the constant in `noise_tails`, which is twice an upper bound of $f$. Again only the order of the quantifiers changes.
* Near and far guards need not be separated. Both are guards of $f_j$.

This removes the second risk of 4.5. $f_j$ is not uniformly Lipschitz and not uniformly kinked, but these three steps do not ask for that. $F$ is then used only for $\operatorname{Var}m(D_j)$.

**S2. Define $F$ by a change of variable, not by gluing.** Put $\kappa=k_j$ on $D_j$ and $\psi(x)=\int_{x_0}^x\kappa$. Let $F=f\circ\psi^{-1}$ near the image of $x_0$. If the class is stated as
$$\frac1\Lambda\int_x^y\kappa\le|f(y)-f(x)|\le\Lambda\int_x^y\kappa\qquad\text{on each side of }x_0,$$
then `SteepOn Λ F` on each side is this statement word for word. $\psi$ is affine on each shell. So the infinite sequence of pieces never appears, and `kinked_of_pieces` with finitely many pieces is enough.

**S3. Only powers.** For $c|x-x_0|^\alpha\le|f'|\le C|x-x_0|^\alpha$ one can take $k_j=2^{-\lceil\alpha j\rceil-i}$ with a fixed $i$. Then $1/k_j$ is an integer without rounding, and doubling and growth of $k$ are trivial. For a first version with $f''(x_0)\ne0$ take $\alpha=1$.

**S4. One lemma for all defects.** `point_defect` lets the rows run through the whole interval, so also through $Z$. For $f$ this is not possible. A cheaper lemma is enough for the shell ends and for the ends of $Z$: a row of $\log^4n$ blocks on each side has a cut up to probability $e^{-c\log^2n}$. Hence
$$\mathbb ED^4\le C\,\mathbb E(\text{envelope of both rows})^4+e^{-c'\log^2n}n^C .$$
At a normal point this is $n^{4/3}$ up to logarithms, and with the loss in `defect_transfer` it gives $n^{11/6}$ up to logarithms, below $n^2$. The sharp fourth moment is not needed.

**S5. The lower bound on one part.** Let $A$ be a part outside $Z(\vartheta_0)$. Under the Poisson law
$$m=m(A)+m(A^c)+D,\qquad\operatorname{Var}D=o(n),$$
and $m(A)-\beta N_A$ is independent of $m(A^c)-\beta N_{A^c}$. So for all $\beta$
$$\sqrt{\operatorname{Var}(m-\beta N)}\ge\sqrt{\operatorname{Var}(m(A)-\beta N_A)}-o(\sqrt n),$$
where the error does not depend on $\beta$. Here $m(A)$ is the count for the kinked density $G_{\vartheta_0}$. So the waves are needed only for a kinked density, on an interval $A$ in place of $[0,1]$. That is a change of `wave_outer` and `wave_sum` from $[0,1]$ to $[u,v]$. The mean on $A$: `h1_count_order` gives $c_0n^{2/3}$ for $f$ without cuts, the envelope gives at most $C\vartheta_0n^{2/3}$ on $Z(\vartheta_0)$ with $C$ from $f$ alone, and the rest is shared by finitely many parts. The part $A$ may depend on $n$, which does no harm.

As written, 4.4 would need `SideCuts f` and `PointDefect f`, and these are false or unproved for blocks near $x_0$.

## Statements for Lean that must change

1. `shape_prob`, `curve_prob`, `point_prob`: `∃ q N, 0 < q ∧ ∀ μ, Steady μ lo hi → ...`. A threshold $N$ that does not depend on $\mu$.
2. `run_prob_two`, `run_prob`: the hypothesis `Cutter` becomes only `event` and `likely`. Constants depend on $b,p,D$ and an upper bound of $f$.
3. `Long`: the global fields `lip` and `low` become a condition for each bin across the block: there is $S_{lr}\ge S_0$ such that $f$ has Lipschitz constant $S_{lr}$ on $[l,r]$ and $\operatorname{bias}\ge\beta S_{lr}^2(r-l)^3$. In `no_long` $J$ comes from $\beta$ and $m$ from $\beta S_0^2$. `exists_knot` and `Ready.splits` use `Long` only through `no_long`.
4. `Splits`: a version for $u\le a$, $b\le v$. The old one is $u=0$, $v=1$.
5. New: `win f n a b w = win F n' a' b' w'` under $x'=kx+s$, and equality of the laws for functions measurable for `countField` of the interval.
6. New: the filling lemma. A positive Lipschitz function on a short interval extends to a density on $[0,1]$ with given bounds, and with steep pieces outside. It serves $F$, $f_j$, $G_\vartheta$ and the core.
7. New: the lemma of S4, with a form for two cuts around a core (E3).
8. `HalfGrid`, `near_iid`, `exists_grid_approx`: finitely many parts, each of probability at most $\frac12$, with ends at normal points. Windows inside a zone get $Y=0$ but stay in the partition, since `window_clt` needs regions that cover the line.
9. `wave_outer`, `wave_sum`, `variance_lower_of`: on $[u,v]$. `poisson_mean_lower`: with the parts of item 8 in place of the median.
10. The variance bound: `∃ C, ∀ J, ∀ᶠ n, Var[win f n Z_J] ≤ C * 2^(-J) * n`. The order of $C$ and $J$ is the content of E1.
11. The class: add $k(y)\ge cy^\alpha$ with $\alpha<\frac32$, or do the version for all $\alpha$. `count_normal_of` cannot be used, since it asks for `HasCutter f`. The final step is `normal_limit` itself.

## Smaller remarks

* 4.4, "$f=F$ up to a shift" outside $Z$ is true only for the $F$ built from the same $\vartheta$. See E1.
* 4.3, "Stops, Levels, Defect and DefectVar are used for $F$ and stay as they are" is right. They are also used for $G_\vartheta$.
* An inflection point, with the same sign of the slope on both sides, needs no separate case. $F$ is then steep through the image of $x_0$.
* Several critical points: one filling with several images, or one $F$ for each point. The second is simpler.
* The statement in 4.3 that the envelope alone gives $C\vartheta^2n^{4/3}$ and does not suffice is correct.

## What I did not check

* I read the proofs in Lean only where a statement is used above. "Only the order of the quantifiers changes" is from reading `point_prob`, `curve_prob`, `shape_prob`, `noise_tails` and `run_prob_two`, not from a build. I did not read `right_band` and `left_band`.
* I did not check section 5 of the note, on part (c).
* All line numbers are guesses.
