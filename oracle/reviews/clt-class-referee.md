# Referee report on section 4 of clt-class-lean.md (a smooth maximum)

Subject: the design (b) in [clt-class-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/clt-class-lean.md), sections 4.1 to 4.5. I compared it with the Lean files in `lean/CountClt`. I ran no Lean build. Names in code font are existing Lean names unless I say "new".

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

---

# Second reading

Subject: section 4 of [clt-class-lean.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/clt-class-lean.md) as committed in `a96394a`, read as a full proof. For Lemma 5 I checked only the statement, as asked. I ran no Lean build.

## Verdict

**The proof is correct.** E1 to E4 are closed. I found no gap that needs a new idea. One pair of Lean statements must change before the work starts (N1). One step that the note calls a sketch needs a small trick, or it does not fit the existing `covariance_bound` (N2). The rest are small points.

| Part | Verdict |
|---|---|
| 4.1, family $g_j$, $n_j=M_jn$ | Correct. The direction is right, the constants are uniform |
| Lemma 1, 2, 4 | Correct |
| Lemma 3, fraction $\frac1{30}$ | Correct, with room to spare |
| Lemma 5, statement | It is what Lemma 6 uses |
| Lemma 6 | Correct |
| Lemma 7, $j_*$ and core | Correct, for every $\alpha>0$ |
| Lemma 8 (i), (ii), (iv) | Correct |
| Lemma 8 (iii) | Correct. The missing steps are written below |
| Lemma 9, two cuts $q_1,q_2$ | Correct. The fraction $\frac\varepsilon{10}$ is slightly too large if it is meant for each part (N3) |
| Table 4.8 | The order is right. Two entries are missing (N4) |
| Lean statements 4.9 | Sufficient, except N1. Some auxiliary statements are missing (N5) |

## What must change

### N1. The order $\alpha$ must be a parameter

`exists_shell_density` and `exists_shells` both say "there is $\alpha$". Nothing in the statements says that it is the same number. The proof of `zone_variance` uses both with one $\alpha$: $j_*$ is defined by the units of $g_j$, and `defect_variance` for $F$ needs at least $b_F$ units in the shell $j\le j_*$. If the second $\alpha$ were larger than the first, the image of $D_j$ in $F$ could be too short. The order is unique as a mathematical fact, but Lean would ask for a proof.

**Repair.** Make $\alpha$ an argument: `CritAt f x₀ α`, with `∃ α, 0 < α ∧ CritAt f x₀ α` in `Bumpy`. Both lemmas are then stated for the given $\alpha$. Nothing else changes.

### N2. `covariance_bound` has the full sample size, not $N_A$

`variance_lower_part` claims $\operatorname{Var}(m(A)-\beta N_A)\ge cn$. `covariance_bound` bounds $\operatorname{Var}(m-\beta N)$ with $N$ the size of the whole sample. For $m=m(A)$ this variance is
$$\operatorname{Var}(m(A)-\beta N_A)+\beta^2\operatorname{Var}(N_{A^c}),$$
which is the larger one. So the bound goes the wrong way.

**Repair, without a change in `covariance_bound`.** Apply it to the statistic $m'=m(A)+\beta N_{A^c}$ with the same $\beta$. Then $m'-\beta N=m(A)-\beta N_A$. The waves do not change the law of the data outside $A$, so $\mathbb E_aN_{A^c}=\mathbb EN_{A^c}$, and the left side of the bound is the one for $m(A)$. In Lean: $m'$ is `fun w => win G n u v w + β*(countIn (Ico u v)ᶜ w)`, and the means agree by `waveLaw_same`.

### N3. The error budget in Lemma 9

`local_var` gives $\operatorname{sd}_n(E_i)\le\sqrt3\operatorname{sd}_{\mathrm{Poi}}(E_i)$. If each of the two main items is at most $\frac\varepsilon{10}\sqrt n$ in each of the three parts, the sum is $3\sqrt3\cdot\frac2{10}\varepsilon\sqrt n\approx1.04\,\varepsilon\sqrt n$. Take $\frac\varepsilon{20}$.

### N4. The table 4.8

The order is right, and there is no circle. $C$ of Lemma 7 is fixed in step 4, before $J$. The lower bound $c$ is fixed in step 5, before $\varepsilon$. Two entries are missing:

* Step 5: the waves have their own $R$ and then their own number of cells $L_w$. This is not the $L$ of step 9. They depend on $c_1$ and $G_{\vartheta_1}$.
* Step 7: $\vartheta_J$ must also be below the threshold of Lemma 2. This is automatic if $\vartheta_0$ in step 2 is below the thresholds of Lemma 2, 3 and 4 for all critical points at once. The zones must also be disjoint. So say in step 2 that one $\vartheta_0$ is used for all $x_0\in Z$. `zone_variance` allows this, since it holds for every $\vartheta_0\le\vartheta_1$.

### N5. Auxiliary statements that are missing in 4.9

* `wave_sum` and `mean_windows` on $[u,v]$. `mean_windows` has `z 0 = 0` as a hypothesis.
* The windows by mass on $[u,v]$. `exists_windows` is for $[0,1]$, but `mass_grid` is already for $[u,v]$.
* The moment of $\Delta_j$ under $(f,n)$ from the one under $(g_j,n_j)$. `Zoomed.var` is for one count only. `Zoomed.law` with $\Phi=\Delta_j$ and `Zoomed.win_eq` for the three counts give it.
* The sum over the shells. I would state one step and use it by induction from $j_*$ down to $J$: $\operatorname{sd}m(Z_j)\le\operatorname{sd}m(Z_{j+1})+\operatorname{sd}m(D_j^L)+\operatorname{sd}m(D_j^R)+\|\Delta_j\|_2$.

## The points that were asked

### The scaling and the family $g_j$

$n_js_j=M_jn\cdot f(x_0)/M_j=nf(x_0)$ for every $M_j$, so `Zoomed.eq` holds with no rounding error. The factor $M_j$ grows with $j$. So $n_j\ge n$, the image of $x\mapsto t+s_jx$ is shorter by $M_j$, and the slope is larger by $M_j$. This is the right direction, and one threshold $n\ge n_0$ serves all $j$.

*Uniform constants.* The slope of $g_j$ at distance $r$ has the size $r^\alpha M_j/f(x_0)^2$, up to $\Lambda$. From $2^{\alpha j}\le M_j\le2\cdot2^{\alpha j}$:

* for $r\le\vartheta_j$ it is at most $2\Lambda\vartheta_0^\alpha/f(x_0)^2$,
* for $r\ge\vartheta_{j+3}$ it is at least $8^{-\alpha}\vartheta_0^\alpha/(\Lambda f(x_0)^2)$.

Neither depends on $j$. They depend on $\vartheta_0$ and $\alpha$, which are fixed. The filling has $h=\frac14$ and lengths in $[\frac14,1]$, so its slopes are in $[\frac14,6]$, and the values are in $[\frac14,\frac74]$ for small $\vartheta_0$. So $lo,hi,S,\kappa,\Lambda$ are uniform.

### Lemma 3, the fraction $\frac1{30}$

Correct. The side of the bin towards $x_0$ has length $h\ge\frac H2$.

* If $h\le\frac\rho2$, it is all steep, because $p$ has distance at least $\rho$.
* If $h>\frac\rho2$, only points at distance below $\frac\rho2$ from $x_0$ are not steep. This set has length at most $\rho$. The first part has length at least $\frac\rho2$. So the steep length is at least $\frac h3$.

The steep set has at most 5 parts: before $x_0$, after $x_0$, and three thirds. So one has length at least $\frac h{15}\ge\frac H{30}$. The text takes the first part of length $\min(\frac H2,\frac\rho2)$. It should be $\min(h,\frac\rho2)$, with $h$ the length of the side.

*Numerical check.* 400000 random bins for $x_0=\frac12$ and as many for $x_0=0$, with $\rho$ between $10^{-6}$ and $0.03$: the smallest fraction found is $0.12$ and $0.29$. For Lemma 1: 200000 random cases, all five claims hold.

### Lemma 6

The three intervals are empty or at least $\min(1,\frac b4)/T$ long. The case $\kappa=x$, $\kappa'=z$ is the reason for the hypothesis $T(z-x)\ge1$. The bad event costs $(\mathbb EY'^8)^{1/2}\Pr^{1/2}\le CT^8e^{-c'\log^2n/2}$. All correct.

For Lean: `outer_split` wants rows that start at $x$ and end at $z$. Take full rows by `exists_row` and use only the last or first $k$ blocks, with $2bk\le\ell$. These blocks lie in $U$. `left_cut_likely` and `right_cut_likely` ask for the row estimate for all rows. Here it holds only for rows inside $U$, so they need a version for the one row that is used. That is a few lines.

### Lemma 7, $j_*$ and the core

* $N_j=T_js_j\vartheta_{j+1}$ is $n^{1/3}M_j^{-2/3}2^{-j}$ up to a constant. It decreases in $j$, so "the last $j$ with $N_j\ge\log^5n$" is well defined and $N_{j_*+1}<\log^5n$. The text should say that it decreases.
* $2^{j_*}\le Cn^{1/(3+2\alpha)}$, so $n_{j_*}\le Cn^{1+\alpha/(3+2\alpha)}\le Cn^{3/2}\le n^2$. Correct for all $\alpha$.
* Rows: $D_{j+1}$ has $\frac12N_j$ units in the scale of $g_j$, and $\log^4n_j\le\frac12\log^5n$. So the row in $D_{j+1}$ stays at distance at least $\vartheta_{j+2}$, inside $U_j$. Correct.
* Core: $Z_{j_*+1}$ has $2N_{j_*}$ units, and $N_{j_*}\le CN_{j_*+1}$. Correct.
* $T_{j_*}\le Cn^{(1+\alpha)/(3+2\alpha)}$, and the exponent is $\frac12-\frac1{2(3+2\alpha)}$. Correct.
* $C'$ depends on $F$ and $f(x_0)$ only. The defects and the core are $o(\sqrt n)$ for fixed $J$. So E1 is closed.

### The two cuts in place of the median

This is better than my proposal. $P[0,q_1]\in(\frac14,\frac12)$ and $P[0,q_2]\in(\frac12,\frac34)$ give three parts below $\frac12$, so `iid_transfer`, `local_mean` and `local_var` apply unchanged. The points exist because $Z$ is finite. The defects at $q_1,q_2$ give $n^{1/4}\ell^2T^2=\ell^2n^{11/12}=o(n)$. The defects at the ends of the zones are inside one part and are transferred with the factor 3. In Lemma 8 (i) the loss is $n^{1/8}\ell T=\ell n^{11/24}=o(n^{2/3})$. All correct.

### Lemma 9, order of $J,L,n$

Correct. The constants of $G_{\vartheta_J}$ depend on $J$, and $L$ comes after $J$. $L$ must also be at least the $b$ of `defect_variance` for $G_{\vartheta_J}$, so that its windows are long enough. The windows in the zones have $Y_a=0$ and stay in the partition. `Windows` allows this.

## Lemma 8 (iii), the missing steps

Let $G=G_{\vartheta_1}$, $A=[u,v]$, $P_A=\int_AG$, and let $m$ be the count for $(G,n)$. Assume $\mathbb Em[u,v]\ge c_1T^2$. $G$ is kinked, so `SideCuts G b` and `PointDefect G b' C` hold.

**1. Windows.** For integers $L\ge1$ and $K=\lceil TP_A/(2L)\rceil$ cut $[u,v]$ by `mass_grid` into $2LK$ half cells of mass $\mu=P_A/(2LK)$. Then $T\mu\le1$. For large $n$ we have $TP_A/(2L)\ge1$, so $K\le TP_A/L\le T/L$ and $T\mu\ge\frac12$. Window $a$ is $[z_a,z_{a+1}]$ with $2L$ half cells. Its length is at least $L/(hi\,T)$. So $L\ge hi\max(b,b')$ makes all windows, and all distances from a window to $u$ or $v$ that are not zero, long enough.

**2. One wave.** Let $\mathbb E_a$ be the mean for the density $G(1+h_a)$, with wave height $S/T$, $S=R^{16}$. `wave_outer` on $[u,v]$ gives
$$\mathbb E_am[u,v]\le\mathbb Em[u,z_a]+\mathbb Em[z_{a+1},v]+\Bigl(C\frac LR+E_R\Bigr)T .$$
Its proof does not change. I went through it with $0$ replaced by $u$ and $1$ by $v$:

* The rows come from `exists_row` on $[u,z_a]$ and $[z_{a+1},v]$.
* `outer_split` is already for rows that start and end anywhere in $[0,1]$.
* The envelopes of `wave_few` are for all $0\le x\le q_0$ and $q_{2L}\le z\le1$.
* The empty event at the last level uses the ends of the rows, now $u$ and $v$.
* The drift is at most $S$ in the units of the note, since $T\mu\le1$.

**3. Splitting the mean.** `mean_split` at $z_a$ and $z_{a+1}$ gives, with $C'=1+|C|$ of `PointDefect`,
$$\mathbb Em[u,v]\ge\mathbb Em[u,z_a]+\mathbb Em[z_a,z_{a+1}]+\mathbb Em[z_{a+1},v]-2C'T .$$
So $\mathbb E_am[u,v]-\mathbb Em[u,v]\le-\mathbb Em[z_a,z_{a+1}]+\bigl(C\frac LR+E_R+2C'\bigr)T$.

**4. The sum.** By `mean_windows` from $u$ to $v$, $\sum_a\mathbb Em[z_a,z_{a+1}]\ge c_1T^2-KC'T$. With $KT\le T^2/L$
$$\sum_a\bigl(\mathbb E_am[u,v]-\mathbb Em[u,v]\bigr)\le-\Bigl(c_1-\frac CR-\frac{E_R+3C'}L\Bigr)T^2 .$$
Choose $R\ge4C/c_1$, then $L\ge4(E_R+3C')/c_1$ and $L\ge hi\max(b,b')$. The right side is at most $-\frac{c_1}2T^2$. $C$ and $C'$ do not depend on $R,L$, and $E_R$ does not depend on $L$.

**5. The variance.** Apply `covariance_bound` for `densLaw G` to $m'=m[u,v]+\beta N_{A^c}$ as in N2. The waves have disjoint supports in $A$, integral zero, and $S/T\le1$ for large $n$. The energy of one wave is $n\frac{S^2}{T^2}\,2L\mu=2LS^2\,T\mu\le2LS^2$. So
$$\Bigl(\frac{c_1}2T^2\Bigr)^2\le\operatorname{Var}(m(A)-\beta N_A)\cdot Ke^{2LS^2},\qquad K\le\frac TL,$$
$$\operatorname{Var}(m(A)-\beta N_A)\ge\frac{c_1^2L}{4e^{2LS^2}}\,n\qquad\text{for all }\beta.\qquad\square$$

The threshold for $n$ and the constant depend on $A$. There are finitely many $A$, so the smallest constant and the largest threshold serve all. This is why $A$ may depend on $n$ and on the choice of least or greatest count.

## The Lean statements in 4.9, one by one

* `exists_local_cuts`, `outer_defect`: right. The constants come before $f$ and $U$, and `∀ᶠ n` comes before `∀ f U`. This order is what Lemma 7 needs.
* `exists_fill`, `exists_outer`, `exists_quarters`, `exists_grid_through`: right.
* `exists_shell_density`: right after N1. The bounds come before `∀ j`, and $g$, $t$ come before `∀ n`.
* `exists_shells`: right after N1. The two conditions `zl < zl` and `zr < zr` handle $x_0\in\{0,1\}$.
* `zone_variance`: right. `∃ C, ∀ J, ∀ᶠ n` is E1.
* `wave_outer_part`: right. $u\le q_0$ follows from the hypothesis, as $b>0$.
* `variance_lower_part`: right. The mean is a hypothesis inside of `∀ᶠ n`, so $A$ may depend on $n$.
* `Bumpy`, `count_normal_bumpy`: right. All conditions use $f$ on $[0,1]$ only, so the continuous extension is harmless. The uniform density is excluded, since `KinkedAt` fails for it on `off Z ϑ` with small $\vartheta$. This is needed for `h1_count_order`.
* `count_normal_cos`: the density $1-\frac12\cos2\pi x$ is positive, has mass 1, and has the critical points $0,\frac12,1$ with $f''\ne0$. The median is $\frac12$. A good test.

## Small remarks

* Lemma 3: write $\min(h,\frac\rho2)$, see above.
* Lemma 8 (ii): the zones have length $2\vartheta$, so a factor 2 is missing or hidden in $C_f$. Harmless.
* 4.5 says $m_f(D_j^L)$ "has the law of the count for $(F,n_j)$ on an interval". This is the right wording, and it answers my remark on joint laws.
* My "all $\alpha$ is cheap" in the first report asked for extra scaled cores. The family $g_j$ does this with no extra work. The condition $\alpha<\frac32$ is not needed any more.

## What I did not check

* The proof of Lemma 5, and the claim that it is built in Lean. I saw the statement only.
* That the statements in 4.9 elaborate.
* The line estimate. It looks plausible to me. N2 and N5 add little.
* Section 5 of the note.
