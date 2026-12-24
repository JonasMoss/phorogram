# A larger class of densities for the normal limit of the bin count

**Status.** Part (a) is proved in Lean, without `sorry` and with the standard axioms: `count_normal_kinked` in `CountClt/PiecesNormal`. Part (b), critical points of finite order such as a smooth maximum, is also proved in Lean: `count_normal_bumpy` in `CountClt/PiecesApprox`. Section 4 has the proof on paper. The [referee](../reviews/clt-class-referee.md) confirmed its second version, and the changes since then are named at the start of section 4. Part (c) is a list of what is missing.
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

`local_slope` and `local_bias` in `BlockCost` were removed. `split_gain` is not used any more but is kept.

## 4. Part (b): critical points of finite order

Third version. The [referee](../reviews/clt-class-referee.md) = [Ref] has read the second version and confirms the proof. The points N1 to N5 of the second reading are now in the text. The four gaps are closed: E1 in 4.2, E4 in 4.3, E3 in 4.4 and 4.5, E2 in 4.7. The shortcuts S1, S2 and S5 are used. The proof is now for every order $\alpha>0$.

The theorem and all lemmas of this section are proved in Lean ([L] in 4.9). So is the claim on analytic densities (`bumpy_iff_of_analytic`, `peak_of_analytic`, `count_clt_analytic` in [AnalyticLimit](../lean/CountClt/AnalyticLimit.lean)). Two things are simpler than in the version that [Ref] confirmed. Lemma 4 is now a bound for the variance with constants that serve all densities with the same bounds, and the one density $F$ for all shells is not needed. In Lemma 7 the last shell is given by $2^{j_*}\le n^{1/(4+2\alpha)}<2^{j_*+1}$.

**The class (`Bumpy`).** $f>0$ is Lipschitz on $[0,1]$ and $\int f=1$. There is a finite set $Z\subset[0,1]$ of *critical points* with two properties.

1. For $x_0\in Z$ there is an order $\alpha>0$, and there are $R,\Lambda>0$, such that on each side of $x_0$, up to the distance $R$, $f$ is monotone and
$$\frac1\Lambda\int_x^y|t-x_0|^\alpha dt\le|f(y)-f(x)|\le\Lambda\int_x^y|t-x_0|^\alpha dt .$$
2. For every $\vartheta>0$ there are $\kappa,\Lambda>0$ such that every interval $[l,r]\subset[0,1]$ that contains a point of distance at least $\vartheta$ from $Z$ has a steep part of length at least $\kappa(r-l)$.

The two sides of $x_0$ may have the same sign (an inflection), and $x_0$ may be $0$ or $1$. With $Z=\varnothing$ this is the class of part (a). The class contains

* every positive density with two derivatives and $f''\ne0$ at all zeros of $f'$ ($\alpha=1$). $f''$ need not be continuous,
* every positive analytic density except the uniform one.

For the first point let $f'(x_0)=0$ and $f''(x_0)\ne0$. Then the zeros of $f'$ are isolated, so $Z$ is finite, and near $x_0$ the size of $f'(t)$ lies between $\frac12|f''(x_0)||t-x_0|$ and $2|f''(x_0)||t-x_0|$. At distance at least $\frac\vartheta2$ from $Z$ the size of $f'$ is bounded below, so a part of the interval around the given point is steep.

Different orders on the two sides of one point are not in the class. The order $\alpha$ belongs to $x_0$ (`CritAt f x₀ α`). The sizes $M_j$ and the last shell $j_*$ depend on it.

> **Theorem.** Let $f$ be in this class. Then the theorem of section 1 holds for $f$.

**Notation.** $T=n^{1/3}$ and $\ell=\log^4n$. $m_f[u,v]$ is the least or the greatest optimal count for the data in $[u,v)$, in the Poisson model with mean size $n$. For $x_0\in Z$ and a fixed $\vartheta_0$ let $\vartheta_j=2^{-j}\vartheta_0$, $Z_j=[x_0-\vartheta_j,x_0+\vartheta_j]\cap[0,1]$, and let $D_j^L,D_j^R$ be the two parts of $Z_j\setminus Z_{j+1}$. For $x_0=0$ or $1$ one of them is empty. $M_j=\lceil2^{\alpha j}\rceil$, $s_j=f(x_0)/M_j$, $n_j=M_jn$, $T_j=n_j^{1/3}$.

### 4.1 The scaling

Let $g(t+s_jx)=f(x)/f(x_0)$ for $x\in Z_j$. Then $nf(x)=n_js_j\,g(t+s_jx)$, since $n_js_j=nf(x_0)$. So the problem $(f,n)$ on $Z_j$ is exactly the problem $(g,n_j)$ on the image of $Z_j$: the same counts, and the same law of the data. In Lean this is `Zoomed f g n n_j t s_j`, with `Zoomed.win_eq`, `Zoomed.law` and `Zoomed.var` in `LimitZoom`.

$n_j$ is an integer for every $n$, and no power of 2 is needed. The value of $g$ at the critical point is 1, for every $f(x_0)$. Different shells have different sizes $n_j$. Only the law of the data in one interval is transported. The shells are combined by the triangle inequality in $L^2$, which needs no joint law of the scaled samples.

### 4.2 The densities

**Lemma 1 (filling).** Let $u<v$, $h>0$, $|a-\mu|\le\frac h4$, $|b-\mu|\le\frac h4$. There is a continuous $\varphi$ on $[u,v]$ that is linear on each third, with $\varphi(u)=a$, $\varphi(v)=b$, mean $\mu$, $|\varphi-\mu|\le2h$, and all slopes of a size between $\frac h{v-u}$ and $\frac{6h}{v-u}$.

*Proof.* Take the values $B=\nu+h$, $C=\nu-h$ at the two inner nodes. The mean is $\frac13(\frac a2+B+C+\frac b2)$, so $\nu=\mu+\frac14(2\mu-a-b)$, and $|\nu-\mu|\le\frac h8$. The three differences have a size in $[\frac58h,\frac{11}8h]$, $\{2h\}$, $[\frac58h,\frac{11}8h]$. Divide by $\frac{v-u}3$. $\square$

**Lemma 2 ($G_\vartheta$).** For small $\vartheta$ there is a kinked continuous $G_\vartheta$ with $G_\vartheta=f$ at distance at least $\vartheta$ from $Z$.

*Proof.* In each zone replace $f$ by a filling with the same end values and the same mass. The oscillation of $f$ in the zone is at most $2S\vartheta$, so $h=8S\vartheta$ is allowed, and $G_\vartheta>0$ if $16S\vartheta<\min f$. Let $[l,r]$ be a bin. The zones, their thirds and the gaps between them cut it into at most $4|Z|+1$ parts. The longest part is in a third, where $G_\vartheta$ is steep, or in a gap. There property 2 of the class, applied to this part, gives a steep part of $f$ inside the gap. $\square$

**Lemma 3 ($g_j$).** For small $\vartheta_0$ there are $lo,hi,S,\kappa,\Lambda$, and for every $j$ a density $g_j$ on $[0,1]$, such that

* $g_j$ has values in $[lo,hi]$ and the Lipschitz constant $S$,
* $g_j(t+s_jx)=f(x)/f(x_0)$ for $x\in Z_j$,
* every bin in $[0,1]$ that meets the image of $U_j=\{\vartheta_{j+2}\le|x-x_0|\le\vartheta_j\}$ has a steep part, with slopes in $[\frac1\Lambda,\Lambda]$, of a fraction $\kappa$ of its length.

*Proof.* Put the image of $x_0$ at $\frac12$, also if $x_0\in\{0,1\}$. The image of $Z_j$ has a length of at most $\frac14$, for $\vartheta_0f(x_0)\le\frac18$. Fill the rest of $[0,1]$ by Lemma 1 with $h=\frac14$, on two intervals of length between $\frac14$ and 1. Both have the same mean $\mu$, chosen such that $\int g_j=1$. For small $\vartheta_0$ the values on the image of $Z_j$ are in $[\frac{31}{32},\frac{33}{32}]$, so $|\mu-1|\le\frac1{32}$. The values of $g_j$ are in $[\frac14,\frac74]$, and the slopes in the filling have a size between $\frac14$ and 6.

On $Z_j$ the slope of $g_j$ has the size $|x-x_0|^\alpha/(f(x_0)s_j)=|x-x_0|^\alpha M_j/f(x_0)^2$, up to $\Lambda$. Since $2^{\alpha j}\le M_j\le2\cdot2^{\alpha j}$, it is at most $2\Lambda\vartheta_0^\alpha/f(x_0)^2$ on $Z_j$, and it is at least a constant times this at distance at least $\vartheta_{j+3}$. Both bounds do not depend on $j$.

Let a bin of length $H$ contain a point at distance at least $\rho=s_j\vartheta_{j+2}$ from $\frac12$. Take the hole $(\frac12-\frac\rho2,\frac12+\frac\rho2)$ out of the bin. If the bin lies on one side of the hole, nothing is lost. Otherwise one of the two rests has length at least $\frac\rho2$, so the longer one has length at least $\frac H4$. The hole has length $\rho$. The at most 6 marks (the ends of the image of $Z_j$ and the thirds of the fillings) cut this rest into at most 7 parts, and $g_j$ is steep on each of them. So one part has length at least $\frac H{28}$. (In Lean: $\frac H{4\cdot2^7}$.) $\square$

*The two sides.* The same construction with the image of $D_j^L$ alone, or of $D_j^R$ alone, gives densities $g_j^L,g_j^R$. They have the same bounds, and there every bin in $[0,1]$ has a steep part, since no hole is needed.

**Lemma 4 (uniform variance).** For given $lo,hi,S,\kappa,\Lambda$ there are $b,C$ and $n_0$ such that $\operatorname{Var}m_g[u,v]\le C(v-u)n$ for all $n\ge n_0$, all $[u,v]\subset[0,1]$ with $T(v-u)\ge b$, and all continuous densities $g$ with these bounds for which every bin has a steep part of a fraction $\kappa$.

*Proof.* This is `defect_variance`. Its proof uses two estimates only, the cuts and the envelope of a row (`Tools`). Lemma 5 with $U=[0,1]$ and `envelope_at` give both with constants that depend on $lo,hi,S,\kappa,\Lambda$ only. $\square$

*E1.* The bounds of $g_j,g_j^L,g_j^R$ depend on $f$ and $\vartheta_0$ only. The zones of the proof are $Z_J$ with $J\to\infty$. So the constants of Lemma 4 to 6 serve all $j$ and all $J$. Outside of $Z_J$ the density $G_\vartheta$ with $\vartheta=\vartheta_J$ is used. Its constants may depend on $J$.

### 4.3 Cuts with uniform constants

**Lemma 5 [L].** For given $lo,hi,S,\kappa,\Lambda$ there are $b,C,c>0$ and $n_0$ such that the following holds for all $n\ge n_0$, all densities $f$ with values in $[lo,hi]$ and the Lipschitz constant $S$, and all sets $U$, such that every bin that meets $U$ has a steep part of a fraction $\kappa$: a row of $k$ blocks of length between $b/T$ and $2b/T$, all inside of $U$, has no cut with probability at most $Ce^{-c\sqrt k}$.

This is the step that decides whether the route works, so it was proved in Lean first (`exists_local_cuts` in PiecesLocal). The proof is the old one. What changes in each statement:

| Statement | Change | Proof |
|---|---|---|
| `right_band`, `left_band` | none, they speak of the uniform law | |
| `point_prob`, `curve_prob`, `shape_prob` | $q$ and $n_0$ before the law $\mu$, for all $\mu$ with `Steady μ lo hi` | **order of the quantifiers only** |
| `noise_tails`, `exists_cones` | constant before $f$, for all $f\le hi$ | **order of the quantifiers only** |
| `run_core`, `run_prob_two` | constants before $f$ and the event. `Cutter` is replaced by its field `event`, no other field is used | order of the quantifiers, weaker hypothesis |
| `Long`, `Ready.no_long` and what follows | the lower bound $\beta H^3$ for the bias only for bins that meet the block | one line |
| `steep_cut` | $b,p$ and $n_0$ before $f$ | order of the quantifiers |
| `Kinked.steep_block`, `Kinked.hasCutter` | for blocks inside of $U$ | new version, 120 lines |

The old statements are special cases of the new ones ($U=[0,1]$, one $f$) and stay under their names.

*E4.* The cuts for $f$ in the shell $j$ are cuts for $g_j$ at the size $n_j$. The long bins are those of $g_j$, and $b$ is chosen for the whole family. The bins of $g_j$ may be anywhere in $[0,1]$, since the filling is steep. So `Splits` keeps its form, and no version for a part of $[0,1]$ is needed.

### 4.4 One lemma on defects

**Lemma 6.** In the setting of Lemma 5 there is $C$ such that for all $n\ge n_0$, all such $f,U$, and all $0\le x\le y_1\le y_2\le z\le1$ with $T(z-x)\ge1$: if

* $x=y_1$, or $[y_1-\ell/T,y_1]\subset U\cap[x,y_1]$, and
* $y_2=z$, or $[y_2,y_2+\ell/T]\subset U\cap[y_2,z]$,

then $\Delta=m[x,z]-m[x,y_1]-m[y_2,z]$ satisfies $\mathbb E\Delta^4\le C\bigl(T^2(y_2-y_1)+\ell T\bigr)^4$. Here $m[x,x]=0$.

*Proof.* Take $K\asymp\ell/b$ blocks on each side. By Lemma 5 there are cuts $\kappa\le y_1$ and $\kappa'\ge y_2$ in these blocks, or $\kappa=x$, or $\kappa'=z$, up to a probability $2Ce^{-c\sqrt K}\le e^{-c'\log^2n}$. Only the last or the first $K$ blocks of a row are used. They lie in $U$, so the estimate is needed for this one row only, not for all rows as in `left_cut_likely`. If they exist, then `outer_split` gives
$$\Delta=m[\kappa,\kappa']-m[\kappa,y_1]-m[y_2,\kappa'] .$$
Each of the three intervals is empty or has at least the length $\min(1,\frac b4)/T$. So all three terms are at most the envelope $Y$ of $[y_1-\ell/T,y_2+\ell/T]\cap[x,z]$. By `envelope_at` $\mathbb EY^4\le C(T^2(y_2-y_1)+2\ell T)^4$, with $C$ depending on $lo,hi,S$ only. On the bad event $|\Delta|\le2Y'$ with the envelope $Y'$ of $[0,1]$, and Cauchy and Schwarz give at most $Ce^{-c'\log^2n/2}T^8\le1$ for large $n$. $\square$

For $y_1=y_2$ this is the defect at one point. For $y_1<y_2$ the count of the middle interval is included in $\Delta$. This is the two-sided step for the core (E3).

### 4.5 The variance of the zone

**Lemma 7.** There is $C$ such that for every $J$ and all $n\ge n_0(J)$: $\operatorname{Var}m_f(Z_J)\le C\vartheta_Jn$.

*Proof.* Take $\vartheta_0\le x_0$ if $x_0>0$, and $\vartheta_0\le1-x_0$ if $x_0<1$. So each side $D_j^L$, $D_j^R$ is empty for all $j$ or has length $\vartheta_{j+1}$ for all $j$. Let $\gamma=\frac1{4+2\alpha}$ and $e=\frac1{12+6\alpha}$, and let $j_*$ be given by $2^{j_*}\le n^\gamma<2^{j_*+1}$. For $n\ge n_0(J)$ we have $j_*\ge J$. Let $q_j=s_j\vartheta_j$ be the length of the zone in the scale of $g_j$. For $j\le j_*$ (`shell_units`):

* $n\le n_j\le n^2$, so $\log^4n_j\le16\log^4n$,
* $T_j\le2n^{1/2-e}$,
* $T_jq_j\ge c\,n^e$. So for large $n$ the length $q_j$ is at least $4\log^4n_j$ units,
* $T_j^2q_j\le C\,n^{1/2-e}$ for $j=j_*$.

They follow from $2^{\alpha j}\le M_j\le2\cdot2^{\alpha j}$. For example $T_jq_j=f(x_0)\vartheta_0n^{1/3}M_j^{-2/3}2^{-j}\ge c\,n^{1/3-\gamma(1+2\alpha/3)}$, and the exponent is $e$.

*Shells.* By 4.1 $m_f(D_j^L)$ has the law of the count for $(g_j^L,n_j)$ on an interval of length $s_j\vartheta_{j+1}$. Lemma 4 gives
$$\operatorname{Var}m_f(D_j^L)\le C\,s_j\vartheta_{j+1}\,n_j=Cf(x_0)\,\vartheta_{j+1}\,n ,$$
and the same for $D_j^R$.

*Defects.* For $J\le j<j_*$ write
$$m(Z_j)=m(D_j^L)+m(Z_{j+1})+m(D_j^R)+\Delta_j .$$
$\Delta_j$ is a sum of two defects at one point, the inner ends of $D_j^L$ and of $D_j^R$. The defect at the end of an empty side is zero. The rows on the two sides of such a point have the length $\log^4n_j$ in units of $g_j$. This is at most $\frac14q_j$, so they lie in $U_j$. Lemma 6 for $(g_j,n_j)$ gives $\operatorname{sd}\Delta_j\le C\log^4n_j\,T_j\le C\log^4n\;n^{1/2-e}$.

*Core.* For $j=j_*$ use Lemma 6 for $(g_{j_*},n_{j_*})$ with $y_1,y_2$ the ends of $Z_{j_*+1}$. So $m(Z_{j_*})-m(D_{j_*}^L)-m(D_{j_*}^R)$ has a standard deviation of at most $C(T_{j_*}^2q_{j_*}+\log^4n_{j_*}T_{j_*})\le C\log^4n\;n^{1/2-e}$. If a side is empty, its row is replaced by $x=y_1$ or $y_2=z$.

*Sum.* There are at most $2\log n$ steps. By the triangle inequality
$$\operatorname{sd}m_f(Z_J)\le2\sum_{j\ge J}\sqrt{Cf(x_0)\vartheta_{j+1}n}+C\log^5n\;n^{1/2-e}\le C'\sqrt{\vartheta_Jn}+o(\sqrt n) .$$
$C'$ does not depend on $J$. $\square$

*All $\alpha$.* The bound $\alpha<\frac32$ of the first version came from the envelope at the scale $n^{-1/3}$, which is too large near $x_0$. The family $g_j$ is needed for the cuts anyway, and its envelope is right in each shell. So the case of general $\alpha$ costs nothing extra. Only $M_j=2^j$ would be a little simpler than $\lceil2^{\alpha j}\rceil$.

*A small zone needs this lemma.* The envelope alone gives $\operatorname{Var}m(Z(\vartheta))\le C\vartheta^2n^{4/3}$, which is not $O(n)$.

### 4.6 The lower bound

**Lemma 8.** In the Poisson model there is $c>0$ with $\operatorname{Var}(m_f[0,1]-\beta N)\ge cn$ for all $\beta$ and all large $n$.

*Proof.* (i) *The mean.* $\mathbb Em_f[0,1]\ge c_0T^2$. For fixed $n$ this is `h1_count_order`. Take $q_1<q_2$ outside of $Z$ such that $[0,q_1),[q_1,q_2),[q_2,1)$ have probability at most $\frac12$. The mean count of each part for fixed $n$ is at most $C$ times the mean count in the Poisson model (`local_mean`). The defects at $q_1,q_2$ have a fourth moment of at most $C(\ell T)^4$ by Lemma 6 for $f$ itself, with $U$ the points of distance at least some $\vartheta$ from $Z$. By `defect_transfer` their mean for fixed $n$ is at most $Cn^{1/8}\ell T=o(T^2)$.

(ii) *A part $A$.* By the envelope of $f$ the mean count of the zones $Z(\vartheta)$ is at most $2C_f|Z|\vartheta T^2$, for each $\vartheta$ and $n\ge n_0(\vartheta)$. Fix $\vartheta=\vartheta_1$ such that this is at most $\frac{c_0}4T^2$. The defects at the ends of the zones are $O(\ell T)$. So one of the finitely many intervals $A$ between the zones has a mean count of at least $c_1T^2$. It may depend on $n$.

(iii) *Waves on $A=[u,v]$.* On $A$ we have $f=G_{\vartheta_1}$, and $G_{\vartheta_1}$ is kinked. The proof of [N, section 7] for $G_{\vartheta_1}$ works on $[u,v]$ in place of $[0,1]$: rows go from the wave to $u$ and to $v$, the windows of the waves fill $[u,v]$, and the input is the mean count $c_1T^2$ of $A$. The waves do not change the mass of a window, so the mean of $N_A$ does not change. The five steps with the constants are in [Ref], second reading. `covariance_bound` bounds $\operatorname{Var}(m-\beta N)$ with the size $N$ of the whole sample. So it is applied to $m'=m(A)+\beta N_{A^c}$ with the same $\beta$. Then $m'-\beta N=m(A)-\beta N_A$, and the waves do not change the law of the data outside of $A$, so $\mathbb EN_{A^c}$ stays the same. This gives $\operatorname{Var}(m(A)-\beta N_A)\ge c_2n$ for all $\beta$.

(iv) *Independence.* $m_f[0,1]-\beta N=(m(A)-\beta N_A)+R_\beta+D$. Here $R_\beta$ depends on the data outside of $A$ only, and $D$ is the sum of two defects at the ends of $A$, with $\mathbb ED^2\le C(\ell T)^2$, and $D$ does not depend on $\beta$. So $\operatorname{sd}(m_f[0,1]-\beta N)\ge\sqrt{c_2n}-C\ell T$. $\square$

$\vartheta_1$ and $c_2$ are fixed here. They do not depend on the later choice of $J$.

### 4.7 Fixed sample size

The Lean proof for part (a) cuts at the median and passes the defect there to fixed $n$ by `defect_transfer`. Its standard deviation loses a factor $n^{1/8}$. For a symmetric bump the median is the critical point, and there the defect is too large [Ref, E2].

**Cut points.** I use the two points $q_1,q_2$ of Lemma 8 (i) in place of the median. They exist, since $Z$ is finite: take $P[0,q_1]\in(\frac14,\frac12)$ and $P[0,q_2]\in(\frac12,\frac34)$. All three parts have probability less than $\frac12$. So `iid_transfer`, `local_mean` and `local_var` apply as they are.

*Why not only the ends of the zones.* If the only critical point is $x_0=\frac1{10}$, then the part to the right of the zone may have a probability above $\frac12$, so another cut is needed anyway. With $q_1,q_2$ the ends of the zones lie inside of a part. Their defects pay the factor 3 of `local_var`, not $n^{1/8}$.

**Lemma 9.** For each $\varepsilon>0$ there is an approximation of $m_f[0,1]$ by a sum over windows in the sense of `Approx`, with error $\varepsilon$, a bounded variance of the normal law, and the lower bound of Lemma 8 up to $\varepsilon$.

*Proof.* Let $\vartheta=\vartheta_J$ be small, such that $q_1,q_2$ are outside of the zones. Take a grid through $0$, $1$, $q_1$, $q_2$ and all ends of the zones, with windows of length between $L/T$ and $2L/T$ (`exists_row` for each gap). Each window $a$ is a region with probability between $\frac cK$ and $\frac1{cK}$, where $K$ is the number of windows. Let $Y_a$ be the centred count of the window if it is outside of the zones, and $Y_a=0$ in the zones. These are `Windows` for $f$: the fourth moments come from `envelope`, which holds for every Lipschitz density. So `Windows.clt` gives the normal limit of $S=\sum_aY_a$ and the bounds for its variance.

*The rest.* Up to a constant
$$m_f[0,1]-S=D_q+E_1+E_2+E_3 ,$$
where $D_q$ is the sum of the defects at $q_1,q_2$, and $E_i$ depends on the data in the $i$-th part only.

* $D_q$: the fourth moment in the Poisson model is at most $C(\ell T)^4$ by Lemma 6. For fixed $n$ `defect_transfer` gives $\mathbb ED_q^2\le C\,n^{1/4}\ell^2T^2=C\ell^2n^{11/12}=o(n)$.
* $E_i$: by `local_var` the variance for fixed $n$ is at most 3 times the Poisson variance. In the Poisson model $E_i$ is a sum of
  * the counts of the zones, with $\operatorname{sd}\le\sum_{x_0}\sqrt{C\vartheta_Jn}$ by Lemma 7,
  * the defects at the ends of the zones, with $\operatorname{sd}\le C_J\ell T=o(\sqrt n)$ by Lemma 6 for $f$ itself,
  * the defects of the grid in the gaps. There $f=G_\vartheta$, and `defect_variance` for $G_\vartheta$ gives $\operatorname{Var}\le C_JKT^2\le C_J'n/L$.

First choose $J$ such that the first item is at most $\frac\varepsilon{20}\sqrt n$, then $L$ such that the third item is at most $\frac\varepsilon{20}\sqrt n$, then $n$. With three parts and the factor $\sqrt3$ of `local_var` the two items sum to at most $3\sqrt3\cdot\frac\varepsilon{10}\sqrt n<0.52\,\varepsilon\sqrt n$. $L$ is also at least the $b$ of `defect_variance` for $G_{\vartheta_J}$. The same estimate without the transfer holds in the Poisson model, so $\operatorname{sd}(S-\beta N)\ge\operatorname{sd}(m_f[0,1]-\beta N)-\varepsilon\sqrt n$ for all $\beta$. This gives the lower bound. $\square$

**Proof of the theorem.** Lemma 8 and Lemma 9 are the hypotheses of `normal_limit`. The bounds for the variance come from `var_order`. A density that is continuous on $[0,1]$ only is extended as in `Kinked.exists_cont`. $\square$

### 4.8 The order of the constants

| Step | Chosen | Depends on |
|---|---|---|
| 1 | $Z$, $\alpha$, $R$, $\Lambda$, $lo,hi,S$ of $f$, and $q_1,q_2$ | $f$ |
| 2 | one $\vartheta_0$ for all $x_0\in Z$: below the thresholds of Lemma 2, 3 and 7, and with disjoint zones | $f$ |
| 3 | bounds of all $g_j,g_j^L,g_j^R$, then $b,C,c,n_0$ of Lemma 4, 5 and 6 for all of them | $f,\vartheta_0$, not $j$ |
| 4 | $C$ of Lemma 7 | step 3, not $J$ |
| 5 | $c_0$, then $\vartheta_1\le\vartheta_0$, $G_{\vartheta_1}$, $c_1$, then $R$ and the number of cells $L_w$ of the waves, then $c_2$: the lower bound $c$ | $f$, not $\varepsilon$. $L_w$ is not the $L$ of step 9 |
| 6 | $\varepsilon$ | |
| 7 | $J$ with $C\vartheta_J\ll\varepsilon^2$, and $\vartheta_J$ smaller than the distance of $q_1,q_2$ to $Z$ | steps 4, 6 |
| 8 | $G_{\vartheta_J}$, its constants, and the constants of Lemma 6 for $f$ off $Z(\vartheta_J/2)$ | $J$ |
| 9 | $L$, at least the $b$ of $G_{\vartheta_J}$ | $J,\varepsilon$ |
| 10 | $n$ | all |

Inside of Lemma 7 $j$ runs up to $j_*\asymp\log n$. This is allowed, since the constants and $n_0$ of step 3 do not depend on $j$ and $n_j\ge n$.

### 4.9 Table and Lean statements

The parts marked [L] are proved and in the repository.

| Part | Statements | State | Lines [G] |
|---|---|---|---|
| Lemma 5 | `exists_local_cuts` and the uniform versions of 4.3 | [L] | done |
| Scaling | `Zoomed` in `LimitZoom` | [L] | 0 |
| Lemma 1, 2 | `exists_fill`, `exists_outer` (PiecesFill) | [L] | done |
| Lemma 3 | `exists_shell_density` (PiecesShell) | [L] | done |
| Lemma 4 | `tools_at` (Stops), `window_variance_unif` (PiecesUniform) | [L] | done |
| Lemma 6 | `outer_defect` (PiecesDefect) | [L] | done |
| Lemma 7 | `zone_variance` (PiecesZone) | [L] | done |
| Lemma 8 | `wave_outer_part`, `mean_windows` and `wave_sum` on $[u,v]$, `variance_lower_part`, `Bumpy.mean_lower`, `Bumpy.variance_low` (PiecesLower) | [L] | done |
| Lemma 9 | `exists_quarters` (LowerMean), `sd_cuts` (NormalWindows), `exists_grid_through` (PiecesGrid), `Bumpy.exists_approx` (PiecesApprox) | [L] | done |
| Class | `Kinked.bumpy`, `bumpy_of_deriv`, `bumpy_cos` (PiecesCrit) | [L] | done |
| Theorem, example | `count_normal_bumpy`, `count_normal_bumpy_cdf` (PiecesApprox), `count_normal_cos` (PiecesExample) | [L] | done |

Changes in old files: `OnePoint`, `ShapeProb`, `RunProb`, `BlockCut`, `PiecesCutter` (Lemma 5), and `WaveOuter`, `VarianceSum`, `VarianceLower` (from $[0,1]$ to $[u,v]$), and `Stops` (`exists_tools` in two steps). The old statements stay as special cases.

**Lemma 5**, proved:

```lean
/-- Every bin that meets U has a steep part of a fixed fraction of its length. -/
def KinkedAt (f : ℝ → ℝ) (κ Λ : ℝ) (U : Set ℝ) : Prop := ∀ l r, 0 ≤ l → l < r → r ≤ 1 →
  (∃ p ∈ U, l ≤ p ∧ p ≤ r) → ∃ p q, l ≤ p ∧ q ≤ r ∧ κ*(r-l) ≤ q - p ∧ SteepOn Λ f p q

theorem exists_local_cuts {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) : ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (f : ℝ → ℝ) (U : Set ℝ), Bounds f lo hi S → Continuous f → H1Density f →
        KinkedAt f κ Λ U → [IsProbabilityMeasure (densLaw f)] →
      ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
        (∀ j < k, Icc (y j) (y (j+1)) ⊆ U) →
        (poissonSample (densLaw f) n).real {w | ∀ j < k, ∀ κ, ¬ CutIn f n (y j) (y (j+1)) κ w} ≤
          C * Real.exp (-(c*√k))
```

**The other statements**:

```lean
/-- f increases on [c,d], and its slope at t has the size |t - x₀|^α. -/
def PowerUp (Λ α x₀ : ℝ) (f : ℝ → ℝ) (c d : ℝ) : Prop := ∀ x y, c ≤ x → x ≤ y → y ≤ d →
  (∫ t in x..y, |t-x₀|^α)/Λ ≤ f y - f x ∧ f y - f x ≤ Λ * ∫ t in x..y, |t-x₀|^α

def PowerOn (Λ α x₀ : ℝ) (f : ℝ → ℝ) (c d : ℝ) : Prop :=
  PowerUp Λ α x₀ f c d ∨ PowerUp Λ α x₀ (fun x => -f x) c d

/-- x₀ is a critical point of order α. -/
def CritAt (f : ℝ → ℝ) (x₀ α : ℝ) : Prop := x₀ ∈ Icc (0:ℝ) 1 ∧ 0 < α ∧ ∃ R Λ : ℝ, 0 < R ∧ 0 < Λ ∧
  PowerOn Λ α x₀ f (max 0 (x₀-R)) x₀ ∧ PowerOn Λ α x₀ f x₀ (min 1 (x₀+R))

/-- The points of distance at least ϑ from Z. -/
def off (Z : Finset ℝ) (ϑ : ℝ) : Set ℝ := {x | ∀ z ∈ Z, ϑ ≤ |x - z|}

structure Bumpy (f : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  lip : ∃ S : ℝ, 0 < S ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ S*(y - x)
  mass : (∫ x in (0:ℝ)..1, f x) = 1
  crit : ∃ Z : Finset ℝ, (∀ z ∈ Z, ∃ α, CritAt f z α) ∧
    ∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ)

theorem Kinked.bumpy (h : Kinked f) : Bumpy f

theorem bumpy_of_deriv {f' f'' : ℝ → ℝ} (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hmass : (∫ x in (0:ℝ)..1, f x) = 1)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' x) (Icc 0 1) x)
    (h2 : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f' (f'' x) (Icc 0 1) x)
    (hne : ∀ x ∈ Icc (0:ℝ) 1, f' x = 0 → f'' x ≠ 0) :
    Bumpy f

/-- |f y - f x| ≤ S (y-x) on [c,d]. -/
def LipOn (S : ℝ) (f : ℝ → ℝ) (c d : ℝ) : Prop :=
  ∀ x y, c ≤ x → x ≤ y → y ≤ d → |f y - f x| ≤ S*(y-x)

theorem exists_fill {u v a b μ h : ℝ} (huv : u < v) (hh : 0 < h) (ha : |a-μ| ≤ h/4)
    (hb : |b-μ| ≤ h/4) : ∃ φ : ℝ → ℝ, Continuous φ ∧ φ u = a ∧ φ v = b ∧
      (∫ x in u..v, φ x) = μ*(v-u) ∧ (∀ x ∈ Icc u v, |φ x - μ| ≤ 2*h) ∧
      ∀ Λ, 6*h/(v-u) ≤ Λ → (v-u)/h ≤ Λ → LipOn Λ φ u v ∧ ∀ p q, u ≤ p → p < q → q ≤ v →
        u + (v-u)/3 ∉ Ioo p q → u + 2*((v-u)/3) ∉ Ioo p q → SteepOn Λ φ p q

theorem exists_outer (hr : Regular f) {Z : Finset ℝ} (hZ : ∀ z ∈ Z, z ∈ Icc (0:ℝ) 1)
    (hK : ∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ)) :
    ∃ ϑ₀ : ℝ, 0 < ϑ₀ ∧ ∀ ϑ, 0 < ϑ → ϑ ≤ ϑ₀ → ∃ G : ℝ → ℝ, Kinked G ∧ Continuous G ∧
      ∀ x ∈ Icc (0:ℝ) 1, x ∈ off Z ϑ → G x = f x

/-- The zone around x₀. -/
def zl (x₀ ϑ : ℝ) : ℝ := max 0 (x₀-ϑ)
def zr (x₀ ϑ : ℝ) : ℝ := min 1 (x₀+ϑ)

/-- The factor of the sample size in shell j. -/
def shellM (α : ℝ) (j : ℕ) : ℕ := ⌈(2:ℝ)^(α*j)⌉₊

/-- A density with fixed bounds. -/
structure Tame (g : ℝ → ℝ) (S : ℝ) : Prop where
  bounds : Bounds g (1/4) (7/4) S
  cont : Continuous g
  h1 : H1Density g

theorem exists_shell_density (hr : Regular f) (hx : CritAt f x₀ α) :
    ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ ∀ ϑ₀, 0 < ϑ₀ → ϑ₀ ≤ ϑ₁ → ∃ S κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ ∀ j : ℕ,
      let s := f x₀/shellM α j
      let t := 1/2 - s*x₀
      (∃ g, Tame g S ∧ KinkedAt g κ Λ {y | s*(ϑ₀/2^(j+2)) ≤ |y - 1/2|} ∧ ∀ n : ℕ, 0 < n →
        Zoomed f g n (shellM α j*n) t s (zl x₀ (ϑ₀/2^j)) (zr x₀ (ϑ₀/2^j))) ∧
      (zl x₀ (ϑ₀/2^j) < zl x₀ (ϑ₀/2^(j+1)) → ∃ g, Tame g S ∧ KinkedAt g κ Λ univ ∧
        ∀ n : ℕ, 0 < n →
          Zoomed f g n (shellM α j*n) t s (zl x₀ (ϑ₀/2^j)) (zl x₀ (ϑ₀/2^(j+1)))) ∧
      (zr x₀ (ϑ₀/2^(j+1)) < zr x₀ (ϑ₀/2^j) → ∃ g, Tame g S ∧ KinkedAt g κ Λ univ ∧
        ∀ n : ℕ, 0 < n →
          Zoomed f g n (shellM α j*n) t s (zr x₀ (ϑ₀/2^(j+1))) (zr x₀ (ϑ₀/2^j)))

theorem window_variance_unif {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ)
    (hΛ : 1 ≤ Λ) : ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ f : ℝ → ℝ, Bounds f lo hi S → Continuous f → H1Density f → KinkedAt f κ Λ univ →
        ∀ u v, 0 ≤ u → v ≤ 1 → b ≤ (n:ℝ)^(1/3:ℝ)*(v - u) → ∀ win, IsWin win →
          Var[win f n u v; poissonSample (densLaw f) n] ≤ C*(v-u)*n

theorem outer_defect {lo hi S κ Λ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hκ : 0 < κ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (U : Set ℝ), Bounds f lo hi S → Continuous f →
      H1Density f → KinkedAt f κ Λ U → ∀ x y₁ y₂ z ℓ T : ℝ, T = (n:ℝ)^(1/3:ℝ) →
      ℓ = Real.log n ^ 4 → 0 ≤ x → y₁ ≤ y₂ → z ≤ 1 → 1 ≤ T*(z-x) →
      (x = y₁ ∨ x ≤ y₁ - ℓ/T ∧ Icc (y₁ - ℓ/T) y₁ ⊆ U) →
      (y₂ = z ∨ y₂ + ℓ/T ≤ z ∧ Icc y₂ (y₂ + ℓ/T) ⊆ U) → ∀ win, IsWin win →
      Integrable (fun w => (seg win f n x z w - seg win f n x y₁ w - seg win f n y₂ z w)^4)
        (poissonSample (densLaw f) n) ∧
      ∫ w, (seg win f n x z w - seg win f n x y₁ w - seg win f n y₂ z w)^4
        ∂poissonSample (densLaw f) n ≤ C*(T^2*(y₂-y₁) + ℓ*T)^4

theorem zone_variance (hr : Regular f) {x₀ α : ℝ} (hx : CritAt f x₀ α) :
    ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ ∀ ϑ₀, 0 < ϑ₀ → ϑ₀ ≤ ϑ₁ → ∃ C : ℝ, ∀ J : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ win, IsWin win → Var[win f n (zl x₀ (ϑ₀/2^J)) (zr x₀ (ϑ₀/2^J));
        poissonSample (densLaw f) n] ≤ C*(ϑ₀/2^J)*n

theorem wave_outer_part (hr : Regular G) {b : ℝ} (hb : 0 < b) (hS : SideCuts G b) :
    ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∃ E : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (L : ℕ) (q : ℕ → ℝ) (m u v : ℝ),
      0 < L → HalfCells G q L m → 1/2 ≤ (n:ℝ)^(1/3:ℝ)*m → (n:ℝ)^(1/3:ℝ)*m ≤ 1 →
      0 ≤ u → v ≤ 1 → (u = q 0 ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(q 0 - u)) →
      (q (2*L) = v ∨ b ≤ (n:ℝ)^(1/3:ℝ)*(v - q (2*L))) → ∀ win, IsWin win →
      ∫ w, seg win G n u v w ∂poissonSample
          (waveLaw (densLaw G) (wave q L ((R:ℝ)^16/(n:ℝ)^(1/3:ℝ)))) n ≤
        (∫ w, seg win G n u (q 0) w ∂poissonSample (densLaw G) n) +
          (∫ w, seg win G n (q (2*L)) v w ∂poissonSample (densLaw G) n) +
          (C*(L/R) + E)*(n:ℝ)^(1/3:ℝ)

theorem variance_lower_part (hG : Kinked G) (hc : Continuous G) {u v c₀ : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) (hc₀ : 0 < c₀) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ win, IsWin win → c₀*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win G n u v → ∀ β : ℝ,
        c*n ≤ Var[fun w => win G n u v w - β*(cnt w u v : ℝ); poissonSample (densLaw G) n]

theorem Bumpy.mean_lower (h : Bumpy f) (hf : Continuous f) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win → c*((n:ℝ)^(1/3:ℝ))^2 ≤ segMean win f n 0 1

theorem Bumpy.variance_low (h : Bumpy f) (hf : Continuous f) : VarianceLow f

theorem exists_quarters (hr : Regular f) (Z : Finset ℝ) : ∃ q₁ q₂ : ℝ, 0 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧
    q₁ ∉ Z ∧ q₂ ∉ Z ∧ (∫ x in (0:ℝ)..q₁, f x) ≤ 1/2 ∧ (∫ x in q₁..q₂, f x) ≤ 1/2 ∧
    (∫ x in q₂..1, f x) ≤ 1/2

/-- One grid through finitely many given points. The windows have a length between L/T and 2L/T. -/
theorem exists_grid_through (A : Finset ℝ) (hA : ∀ a ∈ A, a ∈ Icc (0:ℝ) 1) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∃ (K : ℕ) (p : ℕ → ℝ), p 0 = 0 ∧ p K = 1 ∧
      (∀ j < K, IsBlock n L (p j) (p (j+1))) ∧ ∀ a ∈ A, ∃ j ≤ K, p j = a

theorem Bumpy.exists_approx (h : Bumpy f) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    {win} (hw : IsWin win) {ε : ℝ} (hε : 0 < ε) {X : ∀ n, (Fin n → ℝ) → ℝ}
    (hX : ∀ n, 0 < n → X n = fun x => win f n 0 1 (draw n x)) :
    ∃ (S : ∀ n, (Fin n → ℝ) → ℝ) (w : ℕ → ℝ), Approx (fun n => iidLaw (densLaw f) n) X S w ε ∧
      (∃ D, ∀ᶠ n in atTop, w n ≤ D) ∧
      ∀ c : ℝ, 0 ≤ c → (∀ᶠ n : ℕ in atTop, ∀ β : ℝ,
        c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n]) →
        ∀ᶠ n in atTop, √c - ε ≤ √(w n)

theorem count_normal_bumpy [Fact (Bumpy f)] (hc : IsExtreme count) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1)

/-- A density with three critical points: 0, 1/2 and 1. The median is one of them. -/
theorem count_normal_cos (hc : IsExtreme count) (x : ℝ) :
    let f : ℝ → ℝ := fun x => 1 - Real.cos (2*Real.pi*x)/2
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x)))
```

## 5. Part (c): Theorem 1′ of [A]

For $f>0$ Lipschitz, piecewise monotone, with almost monotone $|f'|$ and no power law near the critical points, let $D_j$ be the level sets $\{2^{-j-1}<|f'|\le2^{-j}\}$ in place of the dyadic shells. Then the scaled density is again piecewise steep, so 4.1 and 4.2 hold with small changes [P]. Two steps fail.

1. *The sum over the shells.* The lengths $|D_j|$ need not be geometric. The sum of the standard deviations is small only if $\sum_j\sqrt{|D_j|}<\infty$. This fails for $f'\approx e^{-1/y}$, where $|D_j|\approx j^{-2}$. Then one needs that the covariances of the shells decay, as in [A, Lemma 5].
2. *Long bins.* A bin can have almost all its variation at one end. Equal parts then do not lower the bias. One needs the two candidates of [A, Lemma 2], and the bookkeeping of irregular cells in [A, section 6].

Estimate: 1500 to 2500 lines after (b) [G]. Zeros of $f$ and poles of $f'$ are not included in this.

## 6. Recommendation

(b) is done, for all $\alpha>0$. It contains the case that matters, the positive densities with two derivatives and $f''\ne0$ at the critical points (`bumpy_of_deriv`). (c) adds only densities with critical points of infinite order or without regular growth of $f'$. I would not do it.
