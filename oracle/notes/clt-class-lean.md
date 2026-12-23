# A larger class of densities for the normal limit of the bin count

**Status.** Part (a) is proved in Lean, without `sorry` and with the standard axioms: `count_normal_kinked` in `CountClt/PiecesNormal`. Part (b), a smooth interior maximum, is a design at paper level. It has no referee yet. Part (c) is a list of what is missing.
Sources: [clt-lean.md](clt-lean.md) = [N], [variance-all.md](variance-all.md) = [A].

Marks: **[L]** in Lean, with name. **[P]** proved here, in short form. **[G]** guess.

## 1. The result

**Class.** A density $f$ on $[0,1]$ is *kinked* (`Kinked`) if it is positive and Lipschitz on $[0,1]$ and there are $\kappa,\Lambda>0$ such that every interval $[l,r]\subset[0,1]$ contains an interval $[p,q]$ with $q-p\ge\kappa(r-l)$ on which $f$ is *steep*: $f$ or $-f$ has all slopes in $[1/\Lambda,\Lambda]$.

> **Theorem (`count_normal_kinked`) [L].** Let $f$ be kinked, and let $m$ be the least or the greatest optimal count for $n$ independent observations. There are $c,C>0$ with $cn\le\operatorname{Var}m\le Cn$ for large $n$, and $(m-\mathbb Em)/\operatorname{sd}(m)\Rightarrow N(0,1)$.

Members of the class:

* every sloped density [L: `Sloped.kinked`],
* every positive density with finitely many steep pieces [L: `kinked_of_pieces`], for example the tent $f(x)=\frac32-2|x-\frac12|$ [L: `kinked_tent`, `count_normal_tent`],
* also some densities with infinitely many kinks, if the kinks are not too dense at any scale [P, from the definition].

Not in the class: a density with $f'(x_0)=0$, since short intervals around $x_0$ have no steep part. The uniform density is also not in the class.

## 2. Which lemmas need a slope

| Lemma | Hypothesis on $f$ | Slope needed |
|---|---|---|
| `envelope`, `wave_few`, `mean_windows` | continuous or $H^1$, positive, Lipschitz | no |
| `run_prob` | $H^1$ density, and a cutter | no |
| Stops, Levels, Defect, DefectVar, `point_defect` | `Regular f`, `HasCutter f` | no |
| `wave_outer` | `Regular f`, `SideCuts f b` | no (it said `Sloped f`, now changed) |
| `poisson_mean_lower`, `wave_sum`, `variance_lower_of` | `Regular f`, cuts, and $f\ne1$ somewhere | no (changed). The slope was used only to show that $f$ is not uniform |
| `variance_lower_reg` | `Regular f`, `HasCutter f`, $f\ne1$ somewhere | no (new) |
| `count_normal_of`, `variance_upper_of` | `Regular f`, `HasCutter f`, `VarianceLow f` | no |
| `block_cut` | see section 3 | **yes, but only here** |

So the slope enters the whole proof through `HasCutter` alone.

## 3. The proof of (a)

**`HasCutter` does not have to be weakened.** It holds in full. Three steps.

**1. The forced knot is local.** `forced_knot` uses the slopes only between two knots at distance $O(1)$ from the mark, in units of $n^{-1/3}$. So it is enough that $f$ is steep in the block.

**2. No long bin, without a slope.** The old proof splits a long bin at one point of the block. For a tent this can fail, as the two halves can have the same mean. The new proof cuts the bin into $J$ equal parts. Let $H$ be the length of the bin in units of $n^{-1/3}$. By the guards the path moves by at most $C(1+H)$ on the bin.

* The bias of the bin is at least $\beta H^3$. This holds as the bin has a steep part of length $\kappa H$ [L: `Kinked.bias_low`].
* The biases of the $J$ parts have a sum of at most $S^2H^3/J^2$, with the Lipschitz constant $S$ [L: `bias_high`].
* The noise of the $J$ parts is at most $J\cdot(4CH)^2/(H/J)=16C^2J^2H$.

Take $J$ with $S^2/J^2\le\beta/2$. Then for large $H$ the parts are better [L: `Ready.no_long`]. This gives cuts in all steep blocks [L: `steep_cut`].

**3. From steep blocks to all blocks.** The middle half of a block of length $2b_1/\kappa$ contains a steep block of length $b_1$, chosen by its position only. Between the two blocks the path stays in cones of height $B_1$ with probability at least $\frac12$, and this event does not depend on the data in the inner block. With it, guards of height $B$ outside the long block give guards of height $B+B_1$ outside the inner block [L: `Guard.inner`]. So a cut of the inner block is a cut of the long block [L: `Kinked.hasCutter`]. $B_1$ does not depend on $b_1$, so there is no circle.

| File | Lines | Change |
|---|---|---|
| `PiecesClass` | 334 | new: the class, the bias from below and above, pieces, tent |
| `PiecesCutter` | 203 | new: step 3 |
| `PiecesNormal` | 74 | new: the theorems |
| `BlockCut` | 664 | was 496: no slope in `Ready`, new `no_long`, `steep_cut` |
| `WaveOuter`, `LowerMean`, `VarianceSum`, `VarianceLower` | 906 | hypotheses `Regular f` in place of `Sloped f` |

`local_slope`, `local_bias` and `split_gain` in `BlockCost` are not used any more.

## 4. Design for (b): a smooth maximum

**The class.** $f>0$ is Lipschitz. There are finitely many critical points. Outside a neighbourhood of them $f$ is kinked. Near a critical point $x_0$ the slope has one sign on each side, and it has the size $k(|x-x_0|)$ up to a factor $\Lambda$, with $k$ increasing and $k(2y)\le\Lambda k(y)$. So $f'\approx|x-x_0|^\alpha$ with any $\alpha>0$ is allowed. All positive analytic densities except the uniform one are in this class.

### 4.1 The scaling

Let $f$ have slopes of size $k$ on an interval $D$. Map $D$ by $x'=kx$ to an interval of length $k|D|$, and put $F(x')=f(x)$ and $n'=n/k$. Then $F$ has slopes of size 1, $nf\,dx=n'F\,dx'$, and
$$n\int\Bigl(f-\frac{N}{n\,|I|}\Bigr)^2dx=n'\int\Bigl(F-\frac{N}{n'|I'|}\Bigr)^2dx'$$
for every bin $I$ with $N$ observations. So the problem $(f,n)$ on $D$ is exactly the problem $(F,n')$ on $D'$ [P]. The unit of length $n'^{-1/3}$ for $F$ is $(nk^2)^{-1/3}$ for $f$. If $1/k$ is an integer, $n'$ is an integer.

### 4.2 One density for all scales

The constants in Lean depend on the density. So one cannot apply the theorems to each scale with its own density without new uniform versions. This is avoided as follows. Let $D_j=\{2^{-j-1}\vartheta<x_0-x\le2^{-j}\vartheta\}$, and take $1/k_j$ an integer with $k_j\approx k(2^{-j}\vartheta)$. Map every $D_j$ by its own factor $k_j$, and put the images $D_j'$ side by side. At the common end point of two shells the values of $F$ agree. So $F$ is continuous, and it increases with slopes in $[1/\Lambda',\Lambda']$. The other side of $x_0$ gives a decreasing piece. **So $F$ is a tent, and it is kinked by part (a).** The total length $\sum_jk_j|D_j|$ is finite, and the rest of $[0,1]$ is filled with steep pieces such that the mass is 1.

All theorems hold for this one $F$. At shell $j$ they are used with the sample size $n/k_j\ge n$, so one bound $n\ge n_0$ serves all shells.

### 4.3 The variance of the zone

Write $Z=[x_0-\vartheta,x_0+\vartheta]$. Claim: $\operatorname{Var}m(Z)\le C\vartheta n$ for $n\ge n_0(\vartheta)$, with $C$ independent of $\vartheta$ [P, up to the inputs in the table].

* *Shells.* `defect_variance` for $F$ on $D_j'$ gives $\operatorname{Var}m(D_j)\le C\,k_j|D_j|\cdot n/k_j=C|D_j|n$. The standard deviations are at most $\sqrt{C2^{-j}\vartheta n}$. Their sum over $j$ is geometric. No independence of the shells is needed.
* *Core.* Stop at the last shell with $\log^4n$ units of length. For $k(y)\approx y^\alpha$ the core has length $n^{-1/(3+2\alpha)}$ up to logarithms. The envelope of $f$ bounds its count by $n^{2/3-1/(3+2\alpha)}$ up to logarithms. This is $o(\sqrt n)$ if and only if $\alpha<\frac32$. So the usual quadratic maximum ($\alpha=1$) needs nothing else. For larger $\alpha$ use the envelope in the units of the core. This gives $n^{(1+\alpha)/(3+2\alpha)}=o(\sqrt n)$ for every $\alpha$, but it needs a second density that contains all scaled cores.
* *Defects at the ends of the shells.* Here a cut for $f$ itself is needed, with intervals that reach over many shells. `run_prob` for $F$ gives a block in $D_j'$ with the shape and with near guards, up to a probability of $\exp(-c\log^2n)$. The guards outside the shell are those of $f$. They hold up to a probability $\exp(-c\log^4n)$, by `guard_tail` in the units of the shell. The long bins are excluded as in section 3. In place of the Lipschitz constant one uses this: a bin $[l,r]$ across a block has a steep part of a fixed fraction of its length, and its slope has the size of the largest slope in the bin. This is the place where $k(2y)\le\Lambda k(y)$ is used. So the defect at the end of $D_j$ is at most the count of $\log^4n$ units of length. By the crude envelope this is $n^{1/3}k_j^{-2/3}$ up to logarithms, and the sum over $j$ is $o(\sqrt n)$ for $\alpha<\frac32$.

**A small set needs this.** The envelope alone gives $\operatorname{Var}m(Z)\le C\vartheta^2n^{4/3}$, which is not $o(n)$. So cuts at the scale of each shell cannot be avoided, but they are needed only in the form above. Stops, Levels, Defect and DefectVar are used for $F$ and stay as they are.

### 4.4 The rest

* *Outside of $Z$* one takes $k=1$, so $f=F$ up to a shift there. The windows and their defects are those of $F$. The two defects at the ends of $Z$ are bounded as above.
* *Lower bound.* The mean count of $f$ is at least $c_0n^{2/3}$, and the mean count in $Z$ is at most $C\vartheta n^{2/3}$. So for one fixed small $\vartheta_0$ the waves in the windows outside of $Z(\vartheta_0)$ are enough. The constant $c$ then does not depend on the later $\vartheta\to0$.
* *Normal limit.* In the sum over the windows, put 0 for the windows in $Z$. This costs $C\sqrt{\vartheta n}$ in $L^2$. `normal_limit` allows such errors, since it asks for an approximation for every $\varepsilon$.

### 4.5 Table for (b)

| Lemma | New or changed | Lines [G] |
|---|---|---|
| Scaling: optimal counts and the Poisson law under $x'=kx$ (`aff` in Interval helps) | new | 200 |
| The density $F$: definition, kinked, shells and their images | new | 200 |
| Cuts for $f$ in the units of a shell: `Long` for bins in a part of $[0,1]$ and without a Lipschitz constant | change in `BlockCut`, and new | 200 |
| A cut in every shell with high probability | new | 250 |
| Variance of the zone: shells, defects, core | new | 300 |
| Lower bound with waves outside of a fixed zone | change in `VarianceSum`, `LowerMean`, and new | 200 |
| Normal limit with windows outside of the zone | new version of `exists_approx` | 250 |
| **Sum**, for $\alpha<\frac32$ (this includes every quadratic maximum) | | **about 1600** |
| All $\alpha$: envelope in the units of the core, second density | new | 150 to 250 more |

Risk: the scaling lemma has to move the law of a random finite set, and the rows of blocks have to be carried over between $f$ and $F$. These are the two places where the estimate is least certain.

## 5. Part (c): Theorem 1′ of [A]

For $f>0$ Lipschitz, piecewise monotone, with almost monotone $|f'|$ and no condition $k(2y)\le\Lambda k(y)$, let $D_j$ be the level sets $\{2^{-j-1}<|f'|\le2^{-j}\}$ in place of the dyadic shells. Then $F$ is again piecewise steep, so 4.1 and 4.2 hold without change [P]. Two steps fail.

1. *The sum over the shells.* The lengths $|D_j|$ need not be geometric. The sum of the standard deviations is small only if $\sum_j\sqrt{|D_j|}<\infty$. This fails for $f'\approx e^{-1/y}$, where $|D_j|\approx j^{-2}$. Then one needs that the covariances of the shells decay, as in [A, Lemma 5].
2. *Long bins.* A bin can have almost all its variation at one end. Equal parts then do not lower the bias. One needs the two candidates of [A, Lemma 2], and the bookkeeping of irregular cells in [A, section 6].

Estimate: 1500 to 2500 lines after (b) [G]. Zeros of $f$ and poles of $f'$ are not included in this.

## 6. Recommendation

(b) for $\alpha<\frac32$ is the next step with a good ratio. It covers every positive $C^2$ density with finitely many critical points and $f''\ne0$ there. (c) adds only densities with critical points of infinite order or without regular growth of $f'$. I would not do it.
