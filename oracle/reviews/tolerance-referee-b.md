# Referee report B: Theorem 3 of tolerance.md (uniform grids)

Scope: section 5 of [tolerance.md](../notes/tolerance.md), Lemmas 2 and 3 and (J) of section 3, and the split and merge identities of section 2.
Notation as there: $T=n^{1/3}$, $b=(T/G)^{2/5}$, $J=Tb^{-1/2}=n^{4/15}G^{1/5}$.

## 1. Verdicts

| Claim | Verdict |
|---|---|
| $m_G^\pm\asymp n^{4/15}G^{1/5}$ for $n^{1/3}\le G\le Cn^{3/4}$ | **Correct.** Small additions needed, all below |
| $m_G^-\le Cn^{4/15}G^{1/5}$ for $n^{3/4}\le G\le n^2$ | **Correct** |
| $m_G^-\ge cn^{5/12}/\log n$ for $n^{3/4}\le G\le n^2$ | **Correct**. The same proof gives $\log(2+Gn^{-3/4})$ in place of $\log n$ (section 4) |
| $m_G^-=o(n^{2/3})$ if $G=o(n^2)$ | **Correct**, from the upper bound |
| Lemma 2, Lemma 3(a), 3(b), (J) | **Correct** |
| Grid table in section 8 | **Misdescribed.** The counts are neither $m_G^-$ nor $m_G^+$ (issue 1) |

No fatal error and no gap in the stated theorem. The order between $n^{3/4}$ and $n^2$ remains open, as the note says.

## 2. Issues

| # | Where | Severity | Issue and repair |
|---|---|---|---|
| 1 | Section 8, grid table | minor (numerics) | Minimizers tie often: $m_G^-<m_G^+$ in 62% of my 9160 minimizations. The csv files keep one minimizer chosen by floating-point order. At $n=256$, $G=1024$: csv $19.03$, exact $m^-=16.95$, $m^+=19.35$. The csv value sits near $m^+$. Repair: recompute with explicit ties, or say so. The conclusion survives: $m_G^-/J$ is flat too, at $0.92$ to $0.97$ |
| 2 | Upper bound, last line | minor | "In expectation" is not argued. Repair: run the first moment on $\{2^i\le K<2^{i+1}\}$ with $\Lambda=C'2^i$. The failure terms are at most $n\cdot nG\sqrt n\,e^{-2^iJ}$, so $\mathbb E m_G^-\le CJ\,\mathbb EK+o(1)$ |
| 3 | Upper bound, product of weights | minor | The sum over dyadic classes of the long bins is not mentioned. Class sequences with $\sum\log_+y_i\le S$ and $N'$ long bins number at most $2^{C(S+N')}$. Since $S,N'\le C(c)KJ$, this is absorbed. A logarithm would appear only without (J) at all scales. The positions of short among long bins cost $2^N$, also absorbed |
| 4 | "For $G\le CT$ the claim is $m_G\asymp T$" | minor | No proof given. Upper: $m\le G$. Lower: $nL_G=O(T)$ for $G\ge T$, and $\sum w_i^3\le12L_G$ with $\sum w_i=1$ gives at least $cT$ bins. Heights increase, so after merging at most one bin is empty |
| 5 | Lower bound, constants | minor | The order of choice should be stated: $C$, then $M\ge M(C)$ (step 2 needs $w^2T\ge5$), then $\eta$ with $\eta\sqrt M$ and $\eta\log(K/\eta)\sqrt M$ small, then $D\ge D(M)$ so that $w\le a_0^2$. For $T\le G\le DT$ use issue 4 |
| 6 | Lower bound, step 1 | minor | The draft states its blocks for $G\ge Dn^2$. They hold for $G\ge DT$ with $D$ large, since only the last step of the draft (points within $\kappa/n^2$) needs $n^2$. The mesh in $t$ must be below a fixed fraction of $\rho$. This should be said |
| 7 | Lower bound, step 1 | minor | "$\operatorname{osc}u\le a$ on $[t-w,t+w]$" needs a reason. On a good block $e(u)\le Cd^3$, so $\operatorname{osc}u\le\sqrt{2w\,Cd^3}\le a$ for small $d$ |
| 8 | Lower bound, step 3 | minor | Split first: at least half the active time lies in left windows or at least half in right windows. Treat the two events separately, then add. Reversal and forward reading are not used at the same time |
| 9 | Lemma 3(a) proof | cosmetic | The tube radius is $2^{k+1}a+\sqrt2a\le4\cdot2^ka$, not $3\cdot2^ka$ |
| 10 | Theorem 3, $m_G^+$ above $n^{3/4}$ | remark | The note only has $Kn^{2/3}$, and says so. Numerically $m_G^+/J$ stays between $0.98$ and $1.11$ for $n^{3/4}\le G\le n^2/4$ |

## 3. What I rederived

**Merging, (2).** $H_{i+1}-H_i=zw/(ab)$ and optimality gives $0\le z\le ab$, so $0\le k'q-kq'\le\frac n{G^2}qq'(q+q')$. After merging equal heights the left inequality is strict. Merging does not change $H$, so
the result is still an exact minimizer on the grid, and $m_G^-$ is at most its count. So the comparison is with a real minimizer. Exactness is used only for "no profitable merger" (upper bound) and "no profitable split" (lower bound).

**Lattice count.** $r$ is a positive multiple of $g$, so no "+1" is lost:
$\frac{R}{g}\bigl(1+\frac{Qg}q\bigr)$ with $R=C\frac n{G^2}qQ(q+Q)$ is at most $C\frac n{G^2}Q(q+Q)^2$. By brute force on 200000 random cases the ratio to $\frac n{G^2}Q(q+Q)^2$ never exceeded $2.4$.
Multiplying by the mode $C(nQ/G)^{-1/2}$ gives $C\sqrt y(y+y_{\rm old})^2$ exactly, because $q_b^{5/2}=n^{-1/2}G^{3/2}$. The mode bound is trivial, but true, when $nQ/G<1$.

**Long bins.** At most one bin of length at least $w$ starts in each $w$-cell, so (J) gives $\#\{y\ge Y\}\le CKJY^{-1/2}$ for $T^{-2}\le Yb\le1$. For $Yb>1$ the bound $T/(Yb)$ is smaller. Hence $\sum\log_+y_i\le CKJ$ with **no logarithm**.
The constant $K$ is random, but on $K\le K_0$ this is a deterministic restriction on chains, so the union bound is legitimate.

**Fixed $n$.** Counts on the bins of a fixed chain are independent Poisson. Conditioning on $N(T)=n$ multiplies probabilities by at most $C\sqrt n$, against $e^{-cJ}$ with $J\ge n^{1/3}$. $K$ and the energy bound have all moments under both laws.

**Ties.** For $r=0$ there are at most $Q$ continuations, of weight $C\sqrt y(G/n^{3/4})^{4/5}$. So $m_G^+$ is covered for $G\le Cn^{3/4}$, with a constant depending on $C$.

**Lemma 2.** $I_t$ is known at time $t$, $\xi_t$ is independent of the past, and on $s+w\mathbb Z$ the windows are disjoint, so both exponentials are supermartingales. Jensen over $s$ is correct. The entropy enters as $w\times$ list entropy, uniformly in $w$. Lists are
those of the draft's cell bound, used within its range $\varepsilon\le a\le1$.

**Lemma 3.** (a) The sum over $k$ converges, and $a^2\cdot a^{-2/3}\ell_a\le Ca$. (b) The chain of the draft, stopped at level $j$ with the ramp $g_j$, gives $M(g_j,v_j)\le\int\mathbf 1_{Z_->0}dZ+s$. The ramp is an allowed $g_j$.
The conversion from $dt+\varepsilon^2dN$ to $dt$ costs $\varepsilon Ra^{1/6}(\cdot)\ll a$. The use for grid minimizers is legitimate, since only the smallness of $u$ is needed.

**(J).** Rescaling a leaf of length $\beta$ gives $a=\sqrt{w/\beta}\ge\varepsilon=1/(T\sqrt\beta)$ exactly when $w\ge T^{-2}$. The Hölder sum gives $2^{-j/4}T(1+\mathcal E/T)w^{-1/2}$ at depth $j$.

**Step 2, windows.** At a grid point with $-0.4w^2<X<0$ in a left window, $0<z\le0.4w^2/T^2$ while $ab\ge\frac w{3T}\cdot\frac{8w}{3T}$. So the split is profitable. The mean number is of order $w^{5/2}G/T=M^{5/2}$.
Pairs at distance $r$ contribute $w^2/\sqrt r$, which sums to the mean squared. This needs $w^2T\ge C$ (lattice of $Z$) and $T/G\ge CT^{-2}$ (mesh above the spacing of observations). Both hold for $G\le Cn^{3/4}$.
Simulated success probabilities at $G=n^{0.4},n^{0.5},n^{0.75}$, $n=10^4,10^6$ were $0.30$ to $0.55$ for $M=2$ and $0.50$ to $0.70$ for $M=4$. The boundary $n^{3/4}$ is harmless.

**Step 3, independence.** For a fixed chain $u$ is deterministic, and if the chain fits, $X$ inside a bin depends only on increments inside that bin. So the bins factor. In a bin, the left windows are functions of the first half. The second half still gives
$\Pr\{N=k_i\mid\text{first half}\}\le C(1+nq_i/G)^{-1/2}$. The lattice $s+w\mathbb Z$ can be taken globally, since an eligible window lies in one half of one bin. This step is right.

**Step 4 and the regime above $n^{3/4}$.** At $w=MT^{-1/2}$ there are $cM^{-1/2}n^{5/12}$ independent windows. A subgrid of mesh about $n^{-3/4}$ exists and suffices for the second moment. At most $(nG)^N$ chains have $N$ bins, so $N\le cn^{5/12}/\log n$ is excluded.

## 4. Remark: the gap above $n^{3/4}$

**Smaller logarithm (proved by the note's own argument).** Keep the weights $C\sqrt y(y+y_{\rm old})^2$ instead of the crude $(nG)^N$. The lattice count holds for every $G$. With $b_0=T^{-1/2}$, $J_0=n^{5/12}$ and $N$ bins of lengths $h_i$,
$$
\sum_i\log_+\frac{h_i}b\le N\log\frac{b_0}b+\sum_i\log_+\frac{h_i}{b_0}\le\tfrac25N\log\frac G{n^{3/4}}+CN\log\frac{KJ_0}N .
$$
For $N\le\eta J_0/\log(2+Gn^{-3/4})$ this is at most $C\eta\log(1/\eta)J_0$, which loses against $e^{-cM^{-1/2}J_0}$. Hence
$$
m_G^-\ge\frac{c\,n^{5/12}}{\log(2+Gn^{-3/4})}\qquad(n^{3/4}\le G\le n^2),
$$
which joins the first regime without a jump.

**Simple check of $m_G^-=o(n^{2/3})$ for $G=o(n)$.** In (2) $r\ge1$, so two adjacent bins have joint length at least $(4/(nG))^{1/3}$, and $m_G^-\le2(nG/4)^{1/3}+1$. No probability is needed. In the simulations this held throughout, and it was nearly attained.

**The claimed order (heuristic).** I see no sign that $n^{4/15}G^{1/5}$ is wrong. The obstacle is as the note describes it. At scale $w\ll T^{-1/2}$ a window fails only if the count per cell $k/q$ is close to a fraction $p/r$ with $r\le C/(Tw^2)$. In simulation, at $n=10^6$, $G=n^{5/4}$, $M=4$, the success probability is
$0.47$ for generic slopes and $0.004$ for such slopes. A useful fact: heights increase by at most $(q+q')/G$ per step. So from one bin at such a fraction to the next bin at a *different* one (both included) the $t$-length is at least $cGw^4$.
For $w=Vb$ this is $cV^4(n^2/G)^{1/5}b$. By (J) at that length there are at most $CKV^{-2}(G/n^2)^{1/10}J$ changes of fraction, which is $o(J)$ for $G=o(n^2)$. What is missing is control of long runs of bins near **one** fraction, and of slopes that are only nearly bad.

## 5. Simulation

Exact dynamic program over all grid knots, long double, minimal and maximal counts over all ties, one thread. Tolerance for ties $10^{-11}$ in $nL$. On 100 samples at $n=256$, results are identical for tolerances from $10^{-14}$ to $10^{-7}$. Standard errors of the ratios are at most $0.02$.

$m_G^-/J$ and $m_G^+/J$:

| $n$ (samples) | $G/n^{3/4}\approx$ 0.25 | 0.5 | 1 | 2 | 4 | 8 | 16 | 32 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| 256 (300) | .80 / .88 | .86 / .96 | .91 / 1.04 | .93 / 1.10 | .94 / 1.11 | .96 / 1.10 | .97 / 1.10 | .97 / 1.10 |
| 1024 (200) | .86 / .89 | .87 / .92 | .91 / .98 | .93 / 1.02 | .92 / 1.06 | .93 / 1.09 | .93 / 1.09 | .94 / 1.07 |
| 4096 (100) | .88 / .94 | .91 / .96 | .92 / .99 | .93 / 1.01 | .93 / 1.04 | .92 / 1.04 | .92 / 1.03 | |
| 32768 (40) | .93 / .96 | .93 / .96 | .95 / 1.00 | .94 / .99 | .94 / 1.01 | | | |

At $n=64$ (400 samples, $G$ to $n^2$) $m_G^-/J$ is $0.92$ to $0.96$ up to $G=n^2/4$, then $0.90$ and $0.84$ at $n^2/2$ and $n^2$.

* No minimizer with merged equal heights violated (2).
* $\sup_Y\#\{y\ge Y\}\sqrt Y/J$ averages $0.67$ to $0.90$ over all $(n,G)$ and never exceeded $1.7$. This is the deterministic input to the upper bound.
* The loss agrees with [compact-fine-summary.csv](../sim/compact-fine-summary.csv) within sampling error ($n=256$: $0.1618$ against $0.1588$ at $G=256$, $0.1387$ against $0.1369$ at $G=4096$, independent samples). The csv counts lie between my $m^-$ and $m^+$, near $m^+$ (issue 1).
* These sizes cannot distinguish the claimed order from a logarithmic correction.

## 6. Verified and taken on trust

*Rederived here:* section 5 completely, Lemmas 2 and 3, (J), the split and merge identities, the exponents, the passage to fixed $n$.
*Trusted:* the tube lemma, the cell bound (its equation for $k$), the crossing event and the frequency of good blocks in count-growth.tex (audited). I read them and checked only that they are used within their hypotheses.
*Not used by Theorem 3:* mean-constant.md. It enters only the remark on the constant for $G/n^2\to\infty$.
*Not refereed:* Theorems 1, 2 and 4.

# Second pass

Read: the repaired section 5, the convention in Lemma 3(a), and the two grid tables in section 8 of [tolerance.md](../notes/tolerance.md).

| Item | Verdict |
|---|---|
| Lower bound $cn^{5/12}/\log(2+Gn^{-3/4})$ | **Correct** |
| Upper bound in expectation | **Correct** |
| $T\le G\le DT$, and at most one empty bin | **Correct** |
| $m_G^-\le2(nG/4)^{1/3}+1$ | **Correct** |
| Order of constants, blocks at $G\ge DT$, oscillation, two events in step 3 | **Correct** |
| Radius $3\cdot2^ka$ in Lemma 3(a) | **The author is right. I withdraw issue 9** |
| Table of $m_G^-$ and $m_G^+$ | **Correct**, all entries agree with section 5 above |
| Label of the second table (one arbitrary minimizer) | Right in substance, **one sentence is wrong**, see below |

**Lower bound.** With $\ell=\log(2+Gn^{-3/4})$ and $N\le\eta J_0/\ell$, the first term is at most $\frac25\eta J_0$. The second is increasing in $N$ and at most
$C\eta J_0\,(\log(CK/\eta)+\log\ell)/\ell\le C'\eta\log(K/\eta)J_0$, because $\ell\ge\log2$. The factor $C^N$ is harmless. The excluded time $CNMb_0$ is at most $C\eta\sqrt M\,Ta$. The lattice condition is $w^2T=M^2\ge C$. The bound joins the first regime at $G=n^{3/4}$.

**Expectation.** On $2^i\le K<2^{i+1}$ the first moment is at most $nG\,e^{2C(c)2^iJ}(C\sqrt c)^{C'2^iJ}$. With $c$ and $C'$ fixed first this is below $nG\,e^{-2^iJ}$. Since $J\ge n^{1/3}$ and $m\le n$, the failures sum to $o(1)$, also after the factor $\sqrt n$. The main part is at most $CJ\,\mathbb EK$.
The case $cb<T^{-2}$ has $m\le KT^2$ with $\mathbb EK$ bounded.

**Radius.** With $k\ge0$ the least integer such that $O_t\le2^ka$, $|X_t|\le2^ka+\sqrt2a\le(1+\sqrt2)2^ka\le3\cdot2^ka$. For $k\ge1$ still $O_t>2^{k-1}a$, so the probability bound $Ce^{-c2^k}$ holds after changing $c$. My $4\cdot2^ka$ came from reading $O_t\approx2^ka$ as $2^ka\le O_t<2^{k+1}a$.

**The sentence to correct.** Section 8 says that the counts of the second table "lie nearer to $m_G^+$". That holds for the companion file compact-fine (checked again on its own samples), not for this table. My issue 1 did not separate the two files, which caused the error.
compact-resolution.cpp prefers fewer bins when two floating-point costs are exactly equal, so it lies nearer to $m_G^-$. I recomputed its own 160 samples per size with explicit ties. The losses agree with its csv:

| $n$, $G$ | 512, 512 | 512, 4096 | 4096, 1024 | 4096, 4096 | 4096, 8192 | 32768, 4096 | 32768, 16384 |
|---|--:|--:|--:|--:|--:|--:|--:|
| $m_G^-$ | 17.00 | 26.93 | 34.28 | 45.84 | 53.07 | 80.37 | 104.88 |
| csv | 17.61 | 27.71 | 34.84 | 47.44 | 54.55 | 81.18 | 106.76 |
| $m_G^+$ | 19.96 | 30.54 | 37.42 | 52.14 | 58.99 | 85.20 | 115.20 |

Suggested wording: "They exceed $m_G^-$ by at most $4\%$ in the sizes recomputed." This makes the second table more useful, since it is close to $m_G^-$.

Nothing else is open in section 5 apart from the order of $m_G^-$ between $n^{3/4}$ and $n^2$, and of $m_G^+$ above $n^{3/4}$. I did not reread sections 4 and 6.
