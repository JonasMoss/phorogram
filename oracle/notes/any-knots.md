# Any fine set of knots, also one chosen from the sample

The oracle may use every partition. In practice the knots come from a grid, and the grid has an origin, a spacing and a range that somebody computes from the data. This note shows that none of this matters to first order. The only condition is that the allowed knots leave no long gap.

Status. Sections 1 and 2 are verified in Lean (section 2: Theorem 3 and its corollary for an estimated location and scale that stay bounded, in `oracle/lean/LineRisk`; that the median and the interquartile range stay bounded is not formalized). The remark on the sample range was proved by the referee and read by the first author. Section 3 is open. No human has read any of it.

Notation: $h=n^{-1/3}$, $P_n$ the empirical measure, $L(B)=\lVert H_B-f\rVert^2$, $L_*=\inf_BL(B)$ over all partitions, $L_S=\inf L(B)$ over partitions with knots in $S$.

## 1. The unit interval

Call $S\subset\mathbb R$ **$d$-fine** if $0,1\in S$ and $S$ meets $[z-d,z]$ for every $z\in[d,1]$.

**Theorem 1.** Let $f\in H^1[0,1]$ be a density and $d_n=o(n^{-1/3})$. There are $R_n\ge0$, functions of the sample, with $n^{2/3}\,\mathbb ER_n\to0$, such that for almost every sample
$$L_S\le L_*+R_n\qquad\text{for every }d_n\text{-fine set }S .$$

**Theorem 2.** Let also $g_n$ be a pilot with $\mathbb E\lVert g_n-f\rVert^2=o(n^{-2/3})$ and $\tau_n=o(n^{-2/3})$. There are such $R_n$ with
$$L(B)\le L_*+R_n$$
for every $d_n$-fine $S$ and every partition $B$ with knots in $S$ that fits $g_n$ within $\tau_n$ of the best one in $S$.

The set $S$ stands inside the event, so it may depend on the sample in any way. No measurability is needed. Every measurable rule of this kind has the sharp risk $C\int(f\lvert f'\rvert)^{2/3}$. The cross-validated linear spline is one pilot that works for all $f$. Examples of fine sets: a grid with any origin and any spacing at most $d_n$, both computed from the sample, together with 0 and 1, and the same grid with the observations as additional knots. With $S=\mathbb R$ Theorem 2 contains the unrestricted fits.

Lean: `knots_uniform`, `any_knots`, `any_knots_sharp`, `any_knots_data`, `fine_lattice` in `SharpRisk/KnotRisk.lean` and `SharpRisk/KnotPilot.lean`.

*Proof.* Take a fixed mesh as in [sharp-risk-lean.md](sharp-risk-lean.md): $N\approx n^{1/3}/q$ blocks with $q^2$ cells. The best mesh partition has risk close to the limit for large $q$. Move every mesh node $z$ down to a point of $S$ in $[z-d,z]$. For a bin of length at least $\Delta=1/(Nq^2)$ and $d\le\varepsilon\Delta$ the loss grows at most by the factor $1+3\varepsilon$, plus $d\cdot(\text{length})\int f'^2$, plus $4/(\varepsilon\Delta)$ times the squared count errors at the two ends. The error at $z$ is at most
$$W_z=\sup_{z-d\le s\le z}\bigl\lvert(P_n-P)[s,z)\bigr\rvert^2,\qquad \mathbb EW_z\le\frac An\Bigl(Qd+\frac1n\Bigr),\quad Q=2+\int f'^2,$$
and this supremum does not depend on $S$. So one variable $U_n$ bounds $L_S$ for all $S$. For fixed $q$ the added terms are $O_q(dn^{1/3}+n^{-1/3})$ relative to the risk. Then $q\to\infty$ slowly. Since $L_*\le U_n$ and both have the same limit after scaling, $R_n=U_n-L_*$ works. Theorem 2 follows from $\lVert H_B-f\rVert\le\sqrt{L_S}+2\lVert g_n-f\rVert+\sqrt{\tau_n}$. $\square$

## 2. The line

Let $f\in H^1(\mathbb R)$ be a density. Partitions are locally finite with bounded bins, and $n^{2/3}\,\mathbb EL_*\to C\int(f\lvert f'\rvert)^{2/3}$ by the theorem in the paper.

Let $A>0$, $d_n=o(n^{-1/3})$ and $K_n\to\infty$. Call $S\subset\mathbb R$ **fine at level $n$** if it meets every closed interval of length $d_n$ in $[-K_n,K_n]$ and every closed interval of length $An^{-1/3}$ in $\mathbb R$. So the spacing must be small in the middle, and only bounded by a multiple of $n^{-1/3}$ in the tails.

**Theorem 3.** There are $R_n\ge0$, depending on the sample, on $f$ and on $(A,d_n,K_n)$, with $n^{2/3}\,\mathbb ER_n\to0$, such that almost surely $L_S\le L_*+R_n$ for every $S$ that is fine at level $n$. The same holds for all fits to a pilot as in Theorem 2, now with $g_n$ measurable and $\mathbb E\lVert g_n-f\rVert^2=o(n^{-2/3})$ in $L^2(\mathbb R)$.

**Corollary (estimated location and scale).** Let $a_n$ and $s_n>0$ be statistics such that $a_n$, $s_n$ and $1/s_n$ are bounded in probability. Use the knots $a_n+s_n\epsilon_n\mathbb Z$ in $[a_n-s_nM_n,a_n+s_nM_n]$ and the knots $a_n\pm s_n(M_n+jn^{-1/3})$, $j\ge0$, outside, where $\epsilon_n=o(n^{-1/3})$ and $M_n\to\infty$ are fixed sequences. Then the loss is $L_*+o(n^{-2/3})$ in probability, for the oracle on this set and for fits to an accurate pilot. The sample median and interquartile range satisfy the condition for every density in $H^1(\mathbb R)$, the Cauchy density included.

*Proof of the corollary.* On the event $\lvert a_n\rvert\le\Lambda$, $\Lambda^{-1}\le s_n\le\Lambda$ the set is fine for $A=2\Lambda$, $d_n=2\Lambda\epsilon_n$ and $K_n=M_n/\Lambda-\Lambda-1$, for large $n$. The probability of the event tends to one uniformly in $n$ as $\Lambda\to\infty$. For the median and the interquartile range: both are bounded in probability for every distribution. The density is bounded by some $b$, so an interval that holds a fixed share $c$ of a large sample has length at least $c/(2b)$ with probability tending to one, by the uniform law of large numbers for intervals. $\square$

**Lemma.** Let $W$ be an interval with $p=P(W)\le\frac12$. Then
$$\mathbb E\sup_{I\subset W}\bigl\lvert(P_n-P)(I)\bigr\rvert^2\le\frac{32\,p}n,$$
with the supremum over all subintervals.

*Proof.* Let $N_t$ be the number of observations in $W\cap(-\infty,t]$ and $F_t=P(W\cap(-\infty,t])$. Then $M_t=(N_t-nF_t)/(1-F_t)$ is a martingale. Doob's inequality gives $\mathbb E\sup M_t^2\le4np(1-p)/(1-p)^2\le8np$, and $\lvert N_t-nF_t\rvert\le\lvert M_t\rvert$. The count error of a subinterval is a difference of two values or left limits, so its square is at most $4\sup_t(N_t-nF_t)^2$. $\square$

There is no additional term $1/n$ in the bound. This matters for infinitely many windows with small mass.

*Proof of Theorem 3.* Fix $K\ge1$ and let $n$ be so large that $K_n>K+1$.

*The middle.* Let $I_K=[-K,K]$. The argument for Theorem 1 is local. It uses $f\in H^1$ near the interval, cell probabilities and the limit law of finitely many cell counts, not that the mass is 1. Use the lemma for the count errors, with $P[z-d,z]\le d\sup f$. The nodes $\pm K$ are moved like the others, to $s_-$ and $s_+$. This gives a bound $U_{n,K}$ for the smallest loss on $[s_-,s_+]$, valid for all fine $S$, with
$$\limsup_n n^{2/3}\,\mathbb EU_{n,K}\le C\int_{-K}^K(f\lvert f'\rvert)^{2/3}+\frac1K,$$
where the mesh parameter $q$ is chosen depending on $K$. Here $C$ is defined by Gaussian grids of finite mesh, as in Lean. It equals the constant defined by Brownian motion: a grid partition is a partition, and for a fixed length the grid minimum converges to the infimum along every continuous path as the mesh tends to zero, dominated by the cost of one bin.

*The tails.* Let $w=An^{-1/3}$, and take $n$ so large that $d_n\le w\le1$ and every interval of length $4w$ has mass at most $\frac12$. On the right put $s_0=s_+\in[K-d_n,K]$ and choose $s_j\in S\cap[K+(2j-1)w,K+2jw]$ for $j\ge1$. The bins $[s_j,s_{j+1})$ have lengths between $w$ and $3w$, and lie in the windows $W_j=[K+(2j-1)w,K+(2j+2)w]$. Every point is in at most two of these windows, end points aside. On the left the nodes also move down, so the choice is not the mirror image. Take $s_{-j}\in S\cap[-K-(2j+1)w,-K-2jw]$ for $j\ge1$ and end the first bin at $s_-\in[-K-d_n,-K]$. The lengths are again between $w$ and $3w$, and the windows $[-K-(2j+3)w,-K-2jw]$, $j\ge0$, have the same overlap. By Poincaré the squared bias on a bin is at most $9w^2\int f'^2$ over the bin. Its variance part is $(P_n-P)[s_j,s_{j+1})^2/(s_{j+1}-s_j)$, which is at most $w^{-1}\sup_{I\subset W_j}(P_n-P)(I)^2$ whatever $S$ is. By the lemma the sum over all bins on both sides has mean at most
$$9w^2\int_{\lvert x\rvert>K-1}f'^2+\frac{64}{nw}P(\lvert X\rvert>K-1).$$
Multiplied by $n^{2/3}$ this is
$$9A^2\int_{\lvert x\rvert>K-1}f'^2+\frac{64}AP(\lvert X\rvert>K-1),$$
which tends to 0 as $K\to\infty$.

*Together.* So there are variables $U_n$, with $K=K(n)\to\infty$ slowly, that bound $L_S$ for all fine $S$, and $\limsup n^{2/3}\,\mathbb EU_n\le C\int(f\lvert f'\rvert)^{2/3}$. Also $L_*\le U_n$, and $n^{2/3}\,\mathbb EL_*$ has the same limit. So $R_n=U_n-L_*$ works. The statement for pilots follows from the triangle inequality as before. $\square$

**What this says about practice.** Origin and scale can be estimated without a loss to first order. The spacing should be well below $n^{-1/3}$ times the scale.

**Grids over the sample range.** Theorem 3 asks for knots on the whole line. If $f>0$ everywhere, knots between the sample minimum $m_1$ and maximum $m_2$ are enough: let $m_1,m_2\in S$, let the two conditions hold inside $[m_1,m_2]$ only, and let the histogram be zero outside, with the last bin closed. Then Theorem 3 holds as stated. *Changes in the proof.*
* For fixed $K$ the range contains $[-K-3w,K+3w]$ except with exponentially small probability. On the exception use the single bin $[m_1,m_2]$, with loss at most $2\lVert f\rVert^2+2/(m_2-m_1)$. Since $P(m_2-m_1\le r)\le n(r\sup f)^{n-1}$, this adds a negligible amount to the mean.
* Run each tail chain to its last knot inside the range and merge the last bin with its neighbour. Lengths are then at most $5w$, which changes only the constants.
* Outside the range the loss is $\int f^2\le\sup f\cdot\{P(X<m_1)+P(X>m_2)\}$, with mean at most $2\sup f/(n+1)$.

So $m$ equal cells between the sample minimum and maximum are enough if the range divided by $m$ is $o(n^{-1/3})$ in probability. For the normal density this means $m\gg n^{1/3}\sqrt{\log n}$. For the Cauchy density the range is of order $n$, so it takes $m\gg n^{4/3}$, and estimated scale with coarse tails is much better.

## 3. Open

1. **The remark on the sample range in Lean.** Theorem 3 is done: `line_sharp_risk`, `line_knots_uniform`, `line_any_knots`, `line_scale_knots`.
2. **Counts.** The theorems are about the loss. The number of bins does depend on the grid at the order of magnitude, see [grid-law.md](grid-law.md).

**Scope.** On the line the project is limited to densities in $H^1(\mathbb R)$. No condition on the support is needed for the risk. Densities with a jump, for example at an unknown edge of the support, are not in $H^1(\mathbb R)$ and are not treated here. For free knots see [bounded-variation.md](bounded-variation.md). There a knot would have to be within $o(n^{-2/3})$ of the jump.
