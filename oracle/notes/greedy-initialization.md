# Which equal starts produce the same greedy estimator?

**Paper argument.** At first order the estimator remembers the odd part of its initial bin count. This is a result for fits on the **same observations**. The question of whether their scalar risks coincide is separate.

Take $f(x)=1/2+x$ on $[0,1]$, $T=n^{1/3}$. Let $H_{n,j}$ start from $j$ equal bins, then perform unrestricted greedy splitting separately in each bin, using global empirical masses, both limiting allocations at a cut, and strict improvement against the target line. Use $f$ or $g(x)=1+\widehat b(x-1/2)$ with $\widehat b=12(\bar X-1/2)$ clipped to $[1/4,7/4]$ or $[0,2]$. The two fits may use different choices from this list.

## Statement

For fixed positive integers $j,k$, write
$$
 j=d\,2^a p,\qquad k=d\,2^b q
$$
with $p,q$ odd and coprime, $d$ the greatest common divisor of the odd parts. Set $D_n=n^{2/3}\|H_{n,j}-H_{n,k}\|_2^2$.

* **Same odd part.** If $j/k\in 2^{\mathbb Z}$ then $D_n\to0$ in $L^2$ and hence also in probability and mean. In particular changing the target from the true line to its fitted version is negligible at this scale.
* **Different odd parts.** Otherwise for some $c_{j,k}>0$,
$$
 \Pr(D_n\ge c_{j,k})\longrightarrow 1.
$$
The lower bound holds even integrating over any fixed subinterval of positive length, with its own constant. It requires no assumption about a phase limit. In fact, a positive fraction of locations have $T|H_{n,j}-H_{n,k}|$ bounded away from zero with high probability.

Thus $o_P(n^{-1/3})$ equivalence in spatial $L^2$, or $o(n^{-2/3})$ expected squared distance, holds **if and only if** the start counts differ by a power of two. For example 3 and 12 agree to first order, whereas 3 and 9 do not. This concerns the fitted functions, without claiming equality of knot lists.

The upper bound uses the [finite block coupling](greedy-entrance-audit.md) and [empirical transfer](greedy-transfer-audit.md). In fact they give more. There is a continuous nonnegative one-periodic function $Q_{p,q}$ such that for continuous $h$,
$$
 T^2\int_0^1 h(x)(H_{n,j}(x)-H_{n,k}(x))^2\,dx
 =
 \int_0^1 h(x) f(x)^{2/3}
 Q_{p,q}\big(\log_2(T/d)-\log_8 f(x)\big)\,dx
 + o_{L^2}(1). \tag{1}
$$
It is identically zero for $p=q=1$ and has strictly positive minimum otherwise. This does not require the individual risk profile $P$ to be constant.

## 1. A signed mark and the common grid

Use a uniform location $U$ independent of the sample and tie choices. For a target line of slope $c$, write
$$
 Z_c(t)=c^{-1}\big\{(N[0,t/T)-nF(t/T))/T+
                     T^2(F-F_c)(t/T)\big\}.
$$
Here $F_c$ integrates that line. Temporarily clamp $c$ from below at $1/4$. This only changes the wider clipping convention on an exponentially rare event. For the bin $[u,w]$ in $t$ coordinates containing $t=TU$, define
$$
 A=\frac{Z_c(w)-Z_c(u)}{w-u}+\frac{u+w}{2}-t.
$$
Use endpoint counts with the chosen allocations. Then $T(H_{n,j}(U)-g(U))=cA$ exactly, with $g=f$ if $c=1$. This is the **signed** error. Squared bin averages alone would not suffice to compare the two estimates. The extra term $T(g(U)-f(U))$ tends to zero in every fixed moment by the slope concentration bound.

The marked-variable bounds and continuity in [the transfer proof](greedy-transfer-audit.md#from-the-environments-to-final-marked-outputs) apply to $A$:
* Its square is bounded by six times the bin-averaged cost $Y=(w-u)^2/12+(\Delta Z_c/(w-u))^2$, so all fixed moments are uniformly bounded. Starting in a fixed number of equal cells only changes the initial root length to $T/j$. The deterministic windows in the moment proof can be intersected with that root. Removing the auxiliary clamp is harmless for **integrated** losses and distances by the exponentially small exceptional probability. Indeed each pilot loss is bounded by the loss on the initial partition, bounded by a constant depending only on the fixed start count, and the targets are uniformly bounded.
* Positive cuts from a limiting high interval converge for any fixed number of generations. If the marked interval shrinks to a point the slope can change by at most half its remaining length and the midpoint displacement also vanishes. If the limit stops at positive length, both endpoint positions and heights converge by the collar argument in [the continuity audit](greedy-transfer-audit.md#continuity-audit-at-a-stopped-branch). Thus the terminal signed error converges in either case.

Here is the joint limit argument, where the relative offsets matter. Write $T/d=2^{m+s_n}$ with $0\le s_n<1$ and take a subsequence with $s_n\to s$. At fixed level $r$ use a common nominal lattice of width $2^{r+s_n}$ in $t$ coordinates anchored at zero. For the $j$ fit the nominal grid at generation $m-r-a$ divides every common interval into $p$ equal parts. For the $k$ fit the generation is $m-r-b$ and the number of parts is $q$. These identities hold exactly as soon as the generations are nonnegative. At each fixed largest $r$ the fraction of the common interval occupied to the left of $TU$ is uniform and asymptotically independent of $U$, by Riemann sums. The finer common lattices and all their $p$ and $q$ refinements follow by deterministic subdivision. In particular the two limiting grids must be coupled this way. Sampling their offsets independently would give the wrong comparison.

Recenter both inputs at the mark, subtracting their values there. Conditional on the limiting macroscopic mark, the local limit is **one and the same** two-sided Brownian path of rate $v=f(U)$ for both inputs, independent of the common nominal lattice. Indeed the centered count term is shared, $c\to1$, and the extra drift vanishes in increments on each fixed window. As in the transfer proof, condition first on deterministic mark locations tending to an interior point. The window count CLT and the empirical bridge conditional on that count give the path convergence, and the result holds along every such sequence. This justifies adjoining the fine lattice offsets to the joint convergence.

Extract the two marked branches jointly, including the path and grid. Each marginal has the high-index error bounds, eventual correct half choices and limiting sharp endpoints of [Sections 4–5 of the linear risk draft](greedy-risk.md). The $p$ and $q$ refinements each separately have a uniform offset and fair successive half choices since they are nested uniform lattices of doubling widths. The index shift for a refined lattice is fixed after normalizing its phase, or one can keep the lengths $2^{r+s}/p$ and $2^{r+s}/q$ directly. By [entrance uniqueness](greedy-entrance-audit.md#5-consequences), given its path and its own grid each signed output has a point-mass conditional distribution. Indeed two conditionally independent copies agree at arbitrarily high levels, and the lower branch is then determined by Brownian uniqueness and the signed continuity just established. Consequently the joint law is fixed by the common environment. In the dyadic case the two grids are identical and the outputs agree almost surely. Uniform integrability gives $E D_n^2\to0$ also directly by Jensen applied to the conditional mean of the squared difference at a uniform mark.

## 2. The paired profile

For a standard Brownian path on $[0,R]$, start from $p$ or $q$ equal cells on the same path, and use the same independent uniform mark $t$ in both. The bin cost is $l^3/12+(\Delta Z)^2/l$, with the signed output defined as above from that bin, or by its branch limit. Define
$$
 Q_{p,q}(s)=\lim_{m\to\infty} E(A_p-A_q)^2,\qquad R=2^{m+s}.
$$
Exactly the common-grid argument in Section 1 gives this limit along every sequence of lengths tending to infinity with phase tending to $s$. Brownian increments at the mark already have the required common law on fixed windows away from the outer boundaries. Uniform moment bounds apply as before. Periodicity follows by reindexing. Continuity follows by choosing, for any $s_i\to s$, sufficiently large $m_i\to\infty$ approximating the value at $s_i$ to within $1/i$ and applying the same sequence assertion. Under variance rate $v$ the substitution $t=v^{1/3}z$ changes the path to $v^{2/3}$ times a standard Brownian motion in $z$, in distribution. It multiplies both signed errors by $v^{1/3}$ and shifts the common phase by $-\log_8 v$.

For the sample, use two independent uniform marks in addition to the shared data. Conditional on the macroscopic marks, almost surely distinct, their two local environments converge to independent ones. The count covariance for disjoint windows is $O(T^{-1})$ after scaling, and the two conditional location samples are independent given the counts, as in [the two-mark transfer](greedy-transfer-audit.md#scaling-and-local-convergence). The common grids at the two marks are independent by independence of the marks. Each environment now yields the **pair** of signed errors from Section 1. The pair at one mark is therefore independent of the pair at the other in the joint limit including the macroscopic marks. The conditional mean given the data and tie choices of
$$
 h(U)\big[T(H_{n,j}(U)-H_{n,k}(U))\big]^2
$$
is the left side of (1). The joint convergence, slope correction and uniform moments give convergence of its mean to the right-hand integral at the limiting phase. Its second moment is the expectation of the product at the two marks, hence tends to the square of the same integral. This proves (1) along the subsequence and thus along the full sequence by compactness. This argument uses clamped targets for the marked moments and removes the clamp only after integration.

## 3. A separating path for every non-dyadic pair

Here begins an independent proof of the lower bound. No entrance or profile theorem is used. Exchange the two labels if necessary so $p>q$. In particular $p\ge3$. Work first on the common interval $[0,1]$ with $p$ and $q$ equal initial cells. The key arithmetic observation is that the first $p$-cell midpoint
$$
 m_*=\frac1{2p}
$$
is **never** a boundary on the $q$ dyadic lattice. For $h\ge1$ and $w=(q2^h)^{-1}$, the distance from $m_*$ to $w\mathbb Z$ is at least $w/p$ since $q2^{h-1}$ is not divisible by $p$. Choose $h$ so $w\le1/(1000p^3)$ and put
$$
 r=\frac{w}{4p},\qquad A_0=\frac{r}{6p},\qquad
 E_* = 4p A_0^2=\frac{w^2}{144p^3}.
$$
Draw a trapezoid centered at $m_*$, of height $A_0$ out to radius $r$, declining linearly to zero at radius $2r$ and zero beyond. Its support is strictly inside both the first $p$ cell and a single $q$ cell of depth $h$.

For an interval of length $l$ the split gain at offset $u$ is
$$
 \frac{lu(l-u)}4-\frac{lR(u)^2}{u(l-u)},
$$
where $R$ is the residual from the endpoint chord. The second term subtracted is the increase of the mass energy $\sum(\Delta Z)^2/l$, which cannot decrease under subdivision.

* **The $p$ tree must pay.** In the first $p$ cell a cut at the midpoint spends $E_*$ in mass energy. Outside the plateau even the bias gain is lower than its midpoint value by at least $r^2/(4p)>E_*$. The midpoint gain is positive. Every best cut is on the plateau and incurs at least $E_*$ in mass energy. Therefore every continuation costs at least $E_*$ on this one cell.
* **The $q$ forest can avoid the cost.** All midpoint generations through depth $h$ are exact, since the path vanishes at every such endpoint and midpoint. Charge the one depth-$h$ cell containing the support its unsplit cost $w^3/12\le0.012 E_*$. All other cells are flat, so a further fixed number of midpoint generations there makes their combined cost less than $0.02 E_*$. Actual greedy continuation can only lower the total.

For sufficiently small $\eta>0$ the bounds persist as $\ge0.9E_*$ and $\le0.1E_*$ respectively under perturbations by $\eta$ of every initial boundary and in uniform norm of the path, up to a vertical translation. Use a slightly extended window $[-1,2]$ with the template zero outside $[0,1]$. The two inputs need only be close to the same template. The $p$ exclusion is strict, and on the plateau the residual stays uniformly close to $A_0$. The finitely many required $q$ midpoints are strict unique maximizers with positive gains. Under the perturbations their maximizing cuts converge to those midpoints, by compactness and the bias bound near the endpoints. This also handles jumps with both allocated values, since both values are uniformly close to the continuous template.

On the interior $I_\eta=[2\eta,1-2\eta]$ both fits are inside their respective unions of actual starting cells. On any such cell the initial chord slope has magnitude at most 1 for sufficiently small $\eta$ since the template vanishes at all nominal boundaries. The descendant slope differs from the initial one by at most half the starting length, so the absolute signed errors everywhere are at most 4. Integrated squared signed error on a whole cell equals the final cost, by integration bin by bin (or dominated convergence through depth in the Brownian model). The $p$ fit loses at most $96\eta$ on the strips omitted from its actual union and the $q$ upper bound still applies. Shrink $\eta$ until $96\eta<0.1 E_*$. The reverse triangle inequality gives the uniform bound
$$
 \int_{I_\eta}(A_p(t)-A_q(t))^2\,dt
 \ \ge\ (\sqrt{0.8}-\sqrt{0.1})^2 E_* > E_*/4 . \tag{2}
$$
Here $A_p(t)$ denotes the signed error function, not a bin-averaged error. This step compares the fitted functions on the same physical interval even though their exterior boundaries need not match.

## 4. Putting the path into the same sample at positive density

Choose $L_0$ large and fixed, then $T=d\,2^m L$ with $L\in[L_0,2L_0)$. The common nominal blocks have length $L$ in $t$ coordinates. At generation $m-a$ of the $j$ forest, each common block corresponds to $p$ consecutive nominal words in spatial order, of lengths $L/p$. At generation $m-b$ of the $k$ forest it corresponds to $q$ words of lengths $L/q$. Either group may cross an initial root boundary. The argument below only needs each individual word to be reached. On a block with nominal left end $u$ map the input path to
$$
 z\longmapsto \{Z(u+Lz)-Z(u)\}/L^2,\quad -1\le z\le 2 .
$$
This divides lengths by $L$, signed errors by $L$, and costs by $L^3$.

Here are details of the probability argument extending [the one-versus-three construction](greedy-thirds-coupling.md#positive-density-for-both-signs). Use the **true** centered input $Z=Z_1$ first. In each block hide a single open interval in normalized coordinates
$$
 J=(m_*-3r,m_*+3r).
$$
This contains the trapezoid support. It misses the endpoints of all $p$ and $q$ starting cells by a fixed positive distance, since $3r<w/p$. Every nominal ancestor endpoint and midpoint of the prescribed words in the two global forests lies on one of the two grids of spacing $L/p,L/q$ anchored at zero. Thus none can lie in the hidden interval. Ignore the first and last two blocks.

Call a block successful if its normalized path is within $\eta/2$ of the template on $[-1,2]$, and if the following controls hold. For each strict ancestor of its $p+q$ words of nominal length $l$, enlarge the nominal interval by $H(l)=1000l^{-1/4}$ at either end, intersect with $[0,T]$, and delete this block's open hole. Require the oscillation of $Z$ on that remaining set to be at most $l^{3/4}/4$. Take $L_0$ large so $H(L/p)/L$ is below $\eta$ and below half the distance of the hole to the two grids in normalized units.

**Induction.** Even bounds of $l^{3/4}$ suffice for the ancestor input actually used. If both endpoint errors are at most $H(l)$, the two actual endpoints and the actual midpoint are exterior, and actual length $l'\ge l/2$. The midpoint has positive gain for large $L_0$. Comparing its mass penalty to lost bias gain shows every maximizing cut is within $4l^{3/4}/l'\le8l^{-1/4}$ of that midpoint. Since $H(l)+8l^{-1/4}\le H(l/2)$, induction from the initial roots ensures the whole list of words is reached with endpoint errors within the required tolerance. This is uniform over arbitrary fillings of the hole. For either fitted slope, $\sqrt n|c-1|=O_P(1)$ and $c\to1$. The extra drift before division by $c$ has oscillation $O_P(l/\sqrt T)$ with a **common** random bound on all enlarged intervals, hence $o_P(l^{3/4})$ uniformly since $l\le T$. On all successful fixed-size windows its normalized increments vanish uniformly, so on a single event of probability tending to one both inputs meet the template and ancestor requirements. The same argument allows one fit to know the slope and the other to estimate it.

**Many blocks.** For Brownian input of rate in $[1/2,3/2]$, the ancestor bounds with thresholds halved again, together with exterior normalized heights within $\eta/8$ of zero on the local window, hold with probability at least $1/2$ if $L_0$ is sufficiently large. Indeed on deterministic windows of length at most $2l$ with $l\ge1$ the oscillation has $s$th moment at most $C_s l^{s/2}$, and there are only a bounded number (depending on $p,q$) of ancestors per dyadic scale. The failure bounds sum to $O_{p,q,s}((L_0/p)^{-s/4})$ plus the local height failure tending to zero. Given this exterior, the normalized path on the hole consists of its chord plus a Brownian bridge of fixed duration multiplied by $\sqrt v L^{-3/2}$. The template vanishes at the hole endpoints. The probability of the centered bridge approximating it within $\eta/8$ is uniformly positive by full support and compactness of the scale range. Thus a common $\beta>0$ lower bounds the probability of meeting all the success conditions with thresholds halved. Crucially the small bridge probability is multiplied by the exterior probability, rather than diminished by subtracting an unconditional ancestor failure probability.

For the actual sample fix an integer $D$ and keep only the first $D$ levels of ancestor controls counting upwards from each word. Give each block a score between 0 and 1 depending on the maximum ratio to the success thresholds (including the full local template test), equal to 1 through ratio $1/2$, decreasing linearly to 0 at ratio 1, and 0 thereafter. Omit the $O(2^D)$ blocks near initial boundaries of either forest. The score now uses only true centered increments within distance $O_{p,q}(2^D L)$ of the block. Its expectation is at least $\beta/2$ uniformly over the retained blocks for all sufficiently large $n$, and scores from disjoint neighborhoods have covariance $o(1)$ uniformly.

For this last claim take any sequence of single neighborhoods or disjoint pairs. Extract a subsequence with converging $L$, macroscopic positions and fixed nominal ancestor configuration relative to each block (finitely many for fixed $D$). The local count CLT and conditional bridges used in Section 1 apply directly on such deterministic windows, with independence in the joint limit even if the two macroscopic positions have the same limit. Equivalently each disjoint window of physical mass $O(T^{-1})$ has count variance $O(T^2)$ and cross covariance $O(T)$ before dividing counts by $T$. Both versions at jumps converge to the same continuous paths. The score is continuous at those limits, including variation of the interval endpoints, because the enlarged endpoints remain away from the hole boundaries. The Brownian lower bound and joint independence therefore give the claims by subsequence selection. Only $O_{p,q}(2^D)$ neighborhoods overlap any given one, so the score average exceeds $\beta/4$ with probability tending to one.

For empirical input the same deterministic-window moment bound $C_s l^{s/2}$ holds for $l\ge1$ by symmetrization and the maximal inequality conditional on the binomial count of mean at most $3T^2 l$. Consequently the expected fraction failing an omitted control is at most $C_{p,q,s}(2^D L_0/p)^{-s/4}$. By Markov's inequality, taking first a limsup in $n$ and then $D\to\infty$, a fraction at least $\beta/8$ are successful with probability tending to one. The same argument works on blocks in any fixed macroscopic subinterval. These probability estimates used only finite-window convergence and oscillation bounds, independently of the entrance from infinity.

**Return to the functions.** On each successful block, in normalized block coordinates, replace $A_i$ by $c_i A_i+T(g_i-f)/L$ for the two targets. The difference from $A_i$ is uniformly $o_P(1)$ simultaneously by the bound of 4 and slope consistency at rate $n^{-1/2}$. These corrected errors equal $T(H_{n,i}-f)/L$ at the corresponding physical points. Thus the lower bound in (2) survives with $E_*/8$ on one common high-probability event. Returning to the original coordinates, each successful block contributes at least $L^3 E_*/(8T)$ to $D_n$. There are $T/L$ blocks. One may take $c_{j,k}=\beta L_0^2 E_*/64$. Since the corrected errors are bounded by 5 in the normalized coordinates, each such block also has at least a fraction $E_*/1600$ of its length where the absolute difference exceeds $\sqrt{E_*/16}$. This proves the assertion about locations.

For the Brownian definition of $Q_{p,q}$ use the same construction with $d=1,a=b=0$ and root length $R$. The marginal success probability lower bound already suffices after integrating over the uniform mark. Thus $\min Q_{p,q}>0$ for $p\ne q$.

## 5. A statistical consequence

For a non-dyadic pair the arithmetic mean $\overline H=(H_{n,j}+H_{n,k})/2$ satisfies, for all sufficiently large $n$,
$$
 E\|\overline H-f\|_2^2
 \le \tfrac12 E\big(\|H_{n,j}-f\|_2^2+\|H_{n,k}-f\|_2^2\big)
       -\tfrac18 c_{j,k}n^{-2/3}.
$$
This follows by the parallelogram identity and the lower bound. If the individual first-order risks coincide, averaging therefore improves on each at first order. The average is a nonnegative piecewise constant density but need not give empirical masses on its own partition. The [switching construction](greedy-thirds.md) retains that constraint for one versus three. The estimator separation proved here cannot alone distinguish equal from unequal AMISE coefficients.

## 6. More than two initializations

In fact, for a finite list of start counts with **distinct odd parts**, the matrix
$$
 G_n(i,j)=T^2\int_0^1(H_{n,i}-f)(H_{n,j}-f)
$$
has its smallest eigenvalue bounded away from zero with probability tending to one. Equivalently, the scaled errors are linearly independent with a nonvanishing lower bound uniform over unit vectors of coefficients. Repeated odd parts introduce exactly the duplicate columns at first order. Here is a proof.

For the list of odd parts $p_i$, take standard Brownian inputs on the same interval $[0,R]$ and a common uniform mark. Form $K(s)$ from the limits of $E(A_{p_i}A_{p_j})$ along $R=2^{m+s}$. Sections 1–2 apply with the full list and $d=1$, where the common interval at each level is divided into $p_i$ parts for fit $i$. Pair products replace squared differences and have the same moment and continuity bounds. In particular $K$ is continuous and periodic, and entrywise in probability
$$
 G_n=\int_0^1 f(x)^{2/3}K(\log_2 T-\log_8 f(x))\,dx+o_P(1).
$$

To see that $K(s)$ is positive definite, fix any nonzero coefficient vector $\lambda$ and let $p$ be the largest odd part with a nonzero coefficient. For all smaller active odd parts $q$, choose depth-$h_q$ lattice widths $w_q$ in $[w,2w)$, where $w>0$ can be arbitrarily small. The center $m_*=1/(2p)$ is at distance at least $w_q/p$ from that lattice because the odd integer $p$ cannot divide $q2^{h_q-1}$ even when $p,q$ share factors. In the construction of Section 3 use $r=w/(4p)$, so the support misses every such lattice. The expensive fit has cost at least $w^2/(144p^3)$ on the template. Every smaller active fit has upper bound $(2w)^3/12+w^3$ on the template by splitting flat pieces sufficiently far. Thus, after shrinking the tolerance for this fixed $w$, on the common interior the expensive signed error has norm at least $c_p w$ while each other active norm is at most $2w^{3/2}$. Choose $w$ small enough that the reverse triangle inequality gives a strictly positive lower bound on the norm of their $\lambda$-weighted sum. If there are no other active coefficients the same expensive template alone suffices, including for $p=1$.

In the Brownian part of Section 4 use one common block and the finitely many active grids. The hole still has strictly positive clearance from all their nominal boundaries. Hence its success probability is bounded below uniformly, giving $\lambda^\top K(s)\lambda>0$ at every phase. By continuity and compactness over the phase circle and unit coefficient sphere the minimum is positive. Integrating and using the finite-dimensional convergence proves the claim. For a list allowing repeated odd parts, the same argument for distinct representatives together with dyadic equivalence gives the limiting null directions precisely as the vectors whose coefficients sum to zero within every odd-part class.
