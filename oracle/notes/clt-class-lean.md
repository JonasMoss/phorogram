# A larger class of densities for the normal limit of the bin count

**Status.** Part (a) is proved in Lean, without `sorry` and with the standard axioms: `count_normal_kinked` in `CountClt/PiecesNormal`. Part (b), critical points of finite order such as a smooth maximum, has a complete proof on paper in section 4 and a plan for Lean. This is its second version, after the [referee report](../reviews/clt-class-referee.md). The referee has not read this version yet. Part (c) is a list of what is missing.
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

## 4. Part (b): critical points of finite order

Third version. The [referee](../reviews/clt-class-referee.md) = [Ref] has read the second version and confirms the proof. The points N1 to N5 of the second reading are now in the text. The four gaps are closed: E1 in 4.2, E4 in 4.3, E3 in 4.4 and 4.5, E2 in 4.7. The shortcuts S1, S2 and S5 are used. The proof is now for every order $\alpha>0$.

Lemma 5 and the class are proved in Lean ([L] in 4.9).

**The class (`Bumpy`).** $f>0$ is Lipschitz on $[0,1]$ and $\int f=1$. There is a finite set $Z\subset[0,1]$ of *critical points* with two properties.

1. For $x_0\in Z$ there is an order $\alpha>0$, and there are $R,\Lambda>0$, such that on each side of $x_0$, up to the distance $R$, $f$ is monotone and
$$\frac1\Lambda\int_x^y|t-x_0|^\alpha dt\le|f(y)-f(x)|\le\Lambda\int_x^y|t-x_0|^\alpha dt .$$
2. For every $\vartheta>0$ there are $\kappa,\Lambda>0$ such that every interval $[l,r]\subset[0,1]$ that contains a point of distance at least $\vartheta$ from $Z$ has a steep part of length at least $\kappa(r-l)$.

The two sides of $x_0$ may have the same sign (an inflection), and $x_0$ may be $0$ or $1$. With $Z=\varnothing$ this is the class of part (a). The class contains

* every positive density with two derivatives and $f''\ne0$ at all zeros of $f'$ ($\alpha=1$). $f''$ need not be continuous,
* every positive analytic density except the uniform one.

For the first point let $f'(x_0)=0$ and $f''(x_0)\ne0$. Then the zeros of $f'$ are isolated, so $Z$ is finite, and near $x_0$ the size of $f'(t)$ lies between $\frac12|f''(x_0)||t-x_0|$ and $2|f''(x_0)||t-x_0|$. At distance at least $\frac\vartheta2$ from $Z$ the size of $f'$ is bounded below, so a part of the interval around the given point is steep.

Different orders on the two sides of one point are not in the class. The order $\alpha$ belongs to $x_0$ (`CritAt f x₀ α`). Lemma 3 and Lemma 4 must use the same $\alpha$, since $j_*$ comes from $g_j$ and the lengths in $F$ are compared with it.

> **Theorem.** Let $f$ be in this class. Then the theorem of section 1 holds for $f$.

**Notation.** $T=n^{1/3}$ and $\ell=\log^4n$. $m_f[u,v]$ is the least or the greatest optimal count for the data in $[u,v)$, in the Poisson model with mean size $n$. For $x_0\in Z$ and a fixed $\vartheta_0$ let $\vartheta_j=2^{-j}\vartheta_0$, $Z_j=[x_0-\vartheta_j,x_0+\vartheta_j]\cap[0,1]$, and let $D_j^L,D_j^R$ be the two parts of $Z_j\setminus Z_{j+1}$. For $x_0=0$ or $1$ one of them is empty. $M_j=\lceil2^{\alpha j}\rceil$, $s_j=f(x_0)/M_j$, $n_j=M_jn$, $T_j=n_j^{1/3}$.

### 4.1 The scaling

Let $g(t+s_jx)=f(x)/f(x_0)$ for $x\in Z_j$. Then $nf(x)=n_js_j\,g(t+s_jx)$, since $n_js_j=nf(x_0)$. So the problem $(f,n)$ on $Z_j$ is exactly the problem $(g,n_j)$ on the image of $Z_j$: the same counts, and the same law of the data. In Lean this is `Zoomed f g n n_j t s_j`, with `Zoomed.win_eq`, `Zoomed.law` and `Zoomed.var` in `LimitZoom`.

$n_j$ is an integer for every $n$, and no power of 2 is needed. The value of $g$ at the critical point is 1, for every $f(x_0)$. Different shells have different sizes $n_j$. Only the law of the data in one interval is transported. The shells are combined by the triangle inequality in $L^2$, which needs no joint law of the scaled samples.

### 4.2 Four densities from one lemma

**Lemma 1 (filling).** Let $u<v$, $h>0$, $|a-\mu|\le\frac h4$, $|b-\mu|\le\frac h4$. There is a continuous $\varphi$ on $[u,v]$ that is linear on each third, with $\varphi(u)=a$, $\varphi(v)=b$, mean $\mu$, $|\varphi-\mu|\le2h$, and all slopes of a size between $\frac h{v-u}$ and $\frac{6h}{v-u}$.

*Proof.* Take the values $B=\nu+h$, $C=\nu-h$ at the two inner nodes. The mean is $\frac13(\frac a2+B+C+\frac b2)$, so $\nu=\mu+\frac14(2\mu-a-b)$, and $|\nu-\mu|\le\frac h8$. The three differences have a size in $[\frac58h,\frac{11}8h]$, $\{2h\}$, $[\frac58h,\frac{11}8h]$. Divide by $\frac{v-u}3$. $\square$

**Lemma 2 ($G_\vartheta$).** For small $\vartheta$ there is a kinked continuous $G_\vartheta$ with $G_\vartheta=f$ at distance at least $\vartheta$ from $Z$.

*Proof.* In each zone replace $f$ by a filling with the same end values and the same mass. The oscillation of $f$ in the zone is at most $2S\vartheta$, so $h=8S\vartheta$ is allowed, and $G_\vartheta>0$ if $16S\vartheta<\min f$. Let $[l,r]$ be a bin. The zones, their thirds and the gaps between them cut it into at most $4|Z|+1$ parts. The longest part is in a third, where $G_\vartheta$ is steep, or in a gap. There property 2 of the class, applied to this part, gives a steep part of $f$ inside the gap. $\square$

**Lemma 3 ($g_j$).** For small $\vartheta_0$ there are $lo,hi,S,\kappa,\Lambda$, and for every $j$ a density $g_j$ on $[0,1]$, such that

* $g_j$ has values in $[lo,hi]$ and the Lipschitz constant $S$,
* $g_j(t+s_jx)=f(x)/f(x_0)$ for $x\in Z_j$,
* every bin in $[0,1]$ that meets the image of $U_j=\{\vartheta_{j+2}\le|x-x_0|\le\vartheta_j\}$ has a steep part, with slopes in $[\frac1\Lambda,\Lambda]$, of a fraction $\kappa$ of its length.

*Proof.* Put the image of $x_0$ at $\frac12$, or at the end $x_0$ if $x_0\in\{0,1\}$. The image of $Z_j$ has a length of at most $2\vartheta_0f(x_0)$. Fill the rest of $[0,1]$ by Lemma 1 with $h=\frac14$, on intervals of length between $\frac14$ and 1. The means are close to 1 and are chosen such that $\int g_j=1$. So the values are in $[\frac14,\frac74]$, and the slopes in the filling have a size between $\frac14$ and 6.

On $Z_j$ the slope of $g_j$ has the size $|x-x_0|^\alpha/(f(x_0)s_j)=|x-x_0|^\alpha M_j/f(x_0)^2$, up to $\Lambda$. Since $2^{\alpha j}\le M_j\le2\cdot2^{\alpha j}$, it is at most $2\Lambda\vartheta_0^\alpha/f(x_0)^2$ on $Z_j$, and it is at least a constant times this at distance at least $\vartheta_{j+3}$. Both bounds do not depend on $j$.

Let a bin of length $H$ contain $p\in U_j$, and let $\rho=\vartheta_{j+2}$, all in the scale of $g_j$. One half of the bin lies on one side of $p$, in length at least $\frac H2$. If this side leads away from $x_0$, it consists of at most 4 steep parts, and one of them has length at least $\frac H8$. If it leads towards $x_0$, let $h\ge\frac H2$ be its length. Its first part of length $\min(h,\frac\rho2)$ is steep. If $h>\frac\rho2$, the part that is not steep has length at most $\rho$, which is at most twice the first part. So at least $\frac13$ of the side is steep, in at most 5 parts, and one of them has length at least $\frac H{30}$. $\square$

**Lemma 4 ($F$).** For small $\vartheta_0$ there is one kinked continuous density $F$, and for each $j$ there are $t,t'$, such that $F(t+s_jx)=f(x)/f(x_0)$ on $D_j^L$ and $F(t'+s_jx)=f(x)/f(x_0)$ on $D_j^R$.

*Proof.* Let $\psi$ be continuous with $\psi(x_0)=0$ and slope $s_j$ on $D_j^L\cup D_j^R$. Up to constants $s_j\asymp|x-x_0|^\alpha$, so by property 1 of the class $f\circ\psi^{-1}/f(x_0)$ has slopes of one sign between two positive constants on each side of $0$. So the image of $Z_0$ consists of two steep pieces. Shift it into $[0,1]$ and fill the rest by Lemma 1. $F$ has at most 8 steep pieces, and `kinked_of_pieces` applies. $\square$

*E1.* $F$ is built once, from $\vartheta_0$. The zones of the proof are $Z_J$ with $J\to\infty$. So the constants of $F$ serve all $J$. Outside of $Z_J$ the density $G_\vartheta$ with $\vartheta=\vartheta_J$ is used. Its constants may depend on $J$.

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

*E4.* The cuts for $f$ in the shell $j$ are cuts for $g_j$ at the size $n_j$. The long bins are those of $g_j$, and $b$ is chosen for the whole family. `HasCutter F` is not used for this. The bins of $g_j$ may be anywhere in $[0,1]$, since the filling is steep. So `Splits` keeps its form, and no version for a part of $[0,1]$ is needed.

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

*Proof.* Let $N_j=T_js_j\vartheta_{j+1}$, the length of $D_j^L$ in units of the shell $j$. Up to constants $N_j\asymp n^{1/3}2^{-j(1+2\alpha/3)}$. $N_j$ decreases in $j$. Let $j_*$ be the last $j$ with $N_j\ge\log^5n$. For $n\ge n_0(J)$ we have $j_*>J$. Moreover $2^{j_*}\le Cn^{1/(3+2\alpha)}$. So $n_j\le n^2$ for $j\le j_*$ and large $n$, and $\log^4n_j\le16\log^4n\le\frac12\log^5n$.

*Shells.* By 4.1 $m_f(D_j^L)$ has the law of the count for $(F,n_j)$ on an interval of length $s_j\vartheta_{j+1}$, which has $N_j$ units. `defect_variance` for $F$ gives
$$\operatorname{Var}m_f(D_j^L)\le C_F\,s_j\vartheta_{j+1}\,n_j=C_Ff(x_0)\,\vartheta_{j+1}\,n ,$$
and the same for $D_j^R$.

*Defects.* For $J\le j<j_*$ write
$$m(Z_j)=m(D_j^L)+m(Z_{j+1})+m(D_j^R)+\Delta_j .$$
$\Delta_j$ is a sum of two defects at one point, the inner ends of $D_j^L$ and of $D_j^R$. The rows on the two sides of such a point lie in $D_j$ and in $D_{j+1}$, so in $U_j$, and they have the length $\log^4n_j$ in units of $g_j$, since $\frac12N_j\ge\log^4n_j$. Lemma 6 for $(g_j,n_j)$ gives $\mathbb E\Delta_j^2\le C(\log^5n\;T_j)^2$.

*Core.* For $j=j_*$ use Lemma 6 for $(g_{j_*},n_{j_*})$ with $y_1,y_2$ the ends of $Z_{j_*+1}$. The rows lie in $D_{j_*}^L$ and $D_{j_*}^R$. The interval $[y_1,y_2]$ has at most $C\log^5n$ units, since $N_{j_*+1}<\log^5n$. So $m(Z_{j_*})-m(D_{j_*}^L)-m(D_{j_*}^R)$ has a second moment of at most $C(\log^5n\;T_{j_*})^2$. If $x_0\in\{0,1\}$, one row is replaced by $x=y_1$ or $y_2=z$.

*Sum.* $T_j$ increases with $j$, and
$$T_{j_*}\le C\bigl(n\,2^{\alpha j_*}\bigr)^{1/3}\le C\,n^{\frac13\left(1+\frac\alpha{3+2\alpha}\right)}=C\,n^{\frac{1+\alpha}{3+2\alpha}},\qquad\frac{1+\alpha}{3+2\alpha}=\frac12-\frac1{2(3+2\alpha)} .$$
There are $O(\log n)$ defects. By the triangle inequality
$$\operatorname{sd}m_f(Z_J)\le2\sum_{j\ge J}\sqrt{C_Ff(x_0)\vartheta_{j+1}n}+C\log^6n\;n^{\frac{1+\alpha}{3+2\alpha}}\le C'\sqrt{\vartheta_Jn}+o(\sqrt n) .$$
$C'$ depends on $F$ only. $\square$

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
| 2 | one $\vartheta_0$ for all $x_0\in Z$: below the thresholds of Lemma 2, 3 and 4, and with disjoint zones | $f$ |
| 3 | $F$, its constant $C_F$. Bounds of all $g_j$, then $b,C,c,n_0$ of Lemma 5 and 6 for all $g_j$ | $f,\vartheta_0$, not $j$ |
| 4 | $C$ of Lemma 7 | step 3, not $J$ |
| 5 | $c_0$, then $\vartheta_1\le\vartheta_0$, $G_{\vartheta_1}$, $c_1$, then $R$ and the number of cells $L_w$ of the waves, then $c_2$: the lower bound $c$ | $f$, not $\varepsilon$. $L_w$ is not the $L$ of step 9 |
| 6 | $\varepsilon$ | |
| 7 | $J$ with $C\vartheta_J\ll\varepsilon^2$, and $\vartheta_J$ smaller than the distance of $q_1,q_2$ to $Z$ | steps 4, 6 |
| 8 | $G_{\vartheta_J}$, its constants, and the constants of Lemma 6 for $f$ off $Z(\vartheta_J/2)$ | $J$ |
| 9 | $L$, at least the $b$ of $G_{\vartheta_J}$ | $J,\varepsilon$ |
| 10 | $n$ | all |

Inside of Lemma 7 $j$ runs up to $j_*\asymp\log n$. This is allowed, since the constants and $n_0$ of step 3 do not depend on $j$ and $n_j\ge n$.

### 4.9 Table and Lean statements

The statements below were elaborated by Lean, with `sorry` for the proofs that are not done. The parts marked [L] are in the repository.

| Part | Statements | State | Lines [G] |
|---|---|---|---|
| Lemma 5 | `exists_local_cuts` and the uniform versions of 4.3 | [L] | done |
| Scaling | `Zoomed` in `LimitZoom` | [L] | 0 |
| Lemma 1 to 4 | `exists_fill`, `exists_outer`, `exists_shell_density`, `exists_shells`, all for a given $\alpha$ | new | 500 to 600 |
| Lemma 6 | `outer_defect` | new, the parts exist | 150 to 200 |
| Lemma 7 | `zone_variance`, with `Zoomed.moment` and `zone_step` | new | 250 to 350 |
| Lemma 8 | `wave_outer_part`, `mean_windows` and `wave_sum` on $[u,v]$, `variance_lower_part`, `Bumpy.mean_lower`, `Bumpy.variance_low` | half of it is $[0,1]\to[u,v]$ | 300 to 400 |
| Lemma 9 | `exists_quarters`, `exists_grid_through`, `Bumpy.exists_approx` | new version of `exists_grid_approx` | 300 to 350 |
| Class | `Kinked.bumpy`, `bumpy_of_deriv`, `bumpy_cos` (PiecesCrit) | [L] | done |
| Theorem, example | `count_normal_bumpy`, `count_normal_cos` | new | 100 |
| **Sum** | | | **1600 to 2000** |

The first version said 1600. [Ref] said 2000 to 2650. Changes in old files: `OnePoint`, `ShapeProb`, `RunProb`, `BlockCut`, `PiecesCutter` (Lemma 5), and `WaveOuter`, `VarianceSum`, `VarianceLower` (from $[0,1]$ to $[u,v]$). The old statements stay as special cases.

*Order of the work.* `exists_fill` and `exists_shell_density` first, since Lemma 7 depends on them. Then `outer_defect` and `zone_variance`. The parts for Lemma 8 and Lemma 9 are close to existing proofs.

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

theorem exists_fill {u v a b μ h : ℝ} (huv : u < v) (hh : 0 < h) (ha : |a-μ| ≤ h/4)
    (hb : |b-μ| ≤ h/4) : ∃ φ : ℝ → ℝ, Continuous φ ∧ φ u = a ∧ φ v = b ∧
      (∫ x in u..v, φ x) = μ*(v-u) ∧ (∀ x ∈ Icc u v, |φ x - μ| ≤ 2*h) ∧
      ∀ Λ, 6*h/(v-u) ≤ Λ → (v-u)/h ≤ Λ → ∀ i ∈ ({0, 1, 2} : Set ℝ),
        SteepOn Λ φ (u + i*((v-u)/3)) (u + (i+1)*((v-u)/3))

theorem exists_outer (hr : Regular f) {Z : Finset ℝ} (hZ : ∀ z ∈ Z, z ∈ Icc (0:ℝ) 1)
    (hK : ∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ)) :
    ∃ ϑ₀ : ℝ, 0 < ϑ₀ ∧ ∀ ϑ, 0 < ϑ → ϑ ≤ ϑ₀ → ∃ G : ℝ → ℝ, Kinked G ∧ Continuous G ∧
      ∀ x ∈ Icc (0:ℝ) 1, x ∈ off Z ϑ → G x = f x

/-- The zone around x₀. -/
def zl (x₀ ϑ : ℝ) : ℝ := max 0 (x₀-ϑ)
def zr (x₀ ϑ : ℝ) : ℝ := min 1 (x₀+ϑ)

theorem exists_shell_density (hr : Regular f) {x₀ α : ℝ} (hx : CritAt f x₀ α) :
    ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ ∀ ϑ₀, 0 < ϑ₀ → ϑ₀ ≤ ϑ₁ → ∃ lo hi S κ Λ : ℝ,
      0 < lo ∧ 0 < hi ∧ 0 < κ ∧ 1 ≤ Λ ∧
      ∀ j : ℕ, ∃ (g : ℝ → ℝ) (t : ℝ), Bounds g lo hi S ∧ Continuous g ∧ H1Density g ∧
        KinkedAt g κ Λ ((fun x => t + f x₀/⌈(2:ℝ)^(α*j)⌉₊*x) ''
          {x ∈ Icc (0:ℝ) 1 | ϑ₀/2^(j+2) ≤ |x-x₀| ∧ |x-x₀| ≤ ϑ₀/2^j}) ∧
        ∀ n : ℕ, 0 < n → Zoomed f g n (⌈(2:ℝ)^(α*j)⌉₊*n) t (f x₀/⌈(2:ℝ)^(α*j)⌉₊)
          (zl x₀ (ϑ₀/2^j)) (zr x₀ (ϑ₀/2^j))

theorem exists_shells (hr : Regular f) {x₀ α : ℝ} (hx : CritAt f x₀ α) :
    ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ ∀ ϑ₀, 0 < ϑ₀ → ϑ₀ ≤ ϑ₁ → ∃ F : ℝ → ℝ,
      Kinked F ∧ Continuous F ∧ ∀ j : ℕ, ∃ t t' : ℝ, ∀ n : ℕ, 0 < n →
        (zl x₀ (ϑ₀/2^j) < zl x₀ (ϑ₀/2^(j+1)) → Zoomed f F n (⌈(2:ℝ)^(α*j)⌉₊*n) t
          (f x₀/⌈(2:ℝ)^(α*j)⌉₊) (zl x₀ (ϑ₀/2^j)) (zl x₀ (ϑ₀/2^(j+1)))) ∧
        (zr x₀ (ϑ₀/2^(j+1)) < zr x₀ (ϑ₀/2^j) → Zoomed f F n (⌈(2:ℝ)^(α*j)⌉₊*n) t'
          (f x₀/⌈(2:ℝ)^(α*j)⌉₊) (zr x₀ (ϑ₀/2^(j+1))) (zr x₀ (ϑ₀/2^j)))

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

/-- A moment of a statistic of the data in a zoomed part, for example of the defect. -/
theorem Zoomed.moment (h : Zoomed f φ n n' t s c d) (hf : H1Density f) (hφ : H1Density φ)
    {Φ : Batch → ℝ} (hΦ : Measurable[countField (Ico (t+s*c) (t+s*d))] Φ) {g : ℝ → ℝ}
    (hg : Measurable g) : ∫ w, g (Φ (zoom t s w)) ∂poissonSample (densLaw f) n =
      ∫ w, g (Φ w) ∂poissonSample (densLaw φ) n'

/-- One step of the sum over the shells: A is the zone, B the next zone, L and R the two parts. -/
theorem zone_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B L R : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hL : MemLp L 2 P) (hR : MemLp R 2 P) :
    √(Var[A; P]) ≤ √(Var[B; P]) + √(Var[L; P]) + √(Var[R; P]) +
      √(∫ w, (A w - L w - B w - R w)^2 ∂P)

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

theorem count_normal_bumpy [Fact (Bumpy f)] [∀ n, IsProbabilityMeasure (sampleLaw f n)]
    (hc : IsExtreme count) :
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

For $f>0$ Lipschitz, piecewise monotone, with almost monotone $|f'|$ and no power law near the critical points, let $D_j$ be the level sets $\{2^{-j-1}<|f'|\le2^{-j}\}$ in place of the dyadic shells. Then $F$ is again piecewise steep, so 4.1 and Lemma 4 hold with small changes [P]. Two steps fail.

1. *The sum over the shells.* The lengths $|D_j|$ need not be geometric. The sum of the standard deviations is small only if $\sum_j\sqrt{|D_j|}<\infty$. This fails for $f'\approx e^{-1/y}$, where $|D_j|\approx j^{-2}$. Then one needs that the covariances of the shells decay, as in [A, Lemma 5].
2. *Long bins.* A bin can have almost all its variation at one end. Equal parts then do not lower the bias. One needs the two candidates of [A, Lemma 2], and the bookkeeping of irregular cells in [A, section 6].

Estimate: 1500 to 2500 lines after (b) [G]. Zeros of $f$ and poles of $f'$ are not included in this.

## 6. Recommendation

(b) for all $\alpha>0$ is the next step with a good ratio. The case that matters, positive $C^2$ densities with $f''\ne0$ at the critical points, is not cheaper than the general one. Lemma 5 was the part with the largest risk, and it is proved in Lean. (c) adds only densities with critical points of infinite order or without regular growth of $f'$. I would not do it.
