# A pilot at the second grid transition

**Paper argument, no Lean proof.** See the [AI referee report](../reviews/pilot-second.md) for the proof and its dependencies. The crossing inputs here are the paper results of [MC](mean-constant.md) and the one-cell estimate of [A](attainment.md), Lemma 8. I use the fixed-end return theorem and sampling argument of [GP](grid-phase.md), the order bounds of [RF](renewal-fifth.md), and for the shrinking range [RT](renewal-transfer.md).

## Results

Let $f(x)=1+s(x-1/2)$, $0<s<2$, on $[0,1]$. Fit empirical bin masses on the uniform grid of $G$ cells by minimizing $\int(H-g)^2$. Write $m_g^-$ for the least occupied count. The pilot may use the same observations. Put $T=n^{1/3}$ and let $\mathcal J$ divide $[0,1]$ into $\lceil T\rceil$ equal cells. Use absolutely continuous pilots with
$$
D_n=\sum_{J\in\mathcal J}|J|\,\mathop{\rm ess\,sup}_{J}|g'-s|^2=o_P(1). \tag{1}
$$
All grids below are deterministic. In particular (1) holds for the reflected Gaussian kernel with any measurable choice of bandwidth in a deterministic interval $[b_1,b_2]$ with $b_2\to0$, $nb_1^3\to\infty$. This includes $b\asymp n^{-1/5}$.

**Theorem 1.** Suppose $G/n^2\to d$ and
$$
d\ge\frac{(1+s/2)^3}{3s},
$$
allowing $d=\infty$. Then
$$
\frac{m_g^-}{T^2}\ \longrightarrow
\kappa\int_0^1(fs)^{1/3}q(ds/f^3)\,dx,\qquad
\frac{m_g^-}{m_f^-}\to1
$$
in probability. With $p=e^{-1}$ the factor is explicit by [return branch](return-branch.md),
$$
q(z)=\begin{cases}
1-\tfrac12p^2[1+(1-p)^2]-(1/2-z)p^3[(1-p)(5+p)-1],&1/3<z<1/2,\\
1-p^2(1-z)_+,&1/2<z<\infty,\\
1,&z=\infty.
\end{cases}
$$
The isolated thresholds have no effect on the integral. For $f=1/2+x$ this result starts at $d=9/8$. The normalized count converges also in $L^1$ if $\mathbb E D_n\to0$, including the stated bandwidth interval. There is no assertion of equal cuts or equal risks.

**Theorem 2.** At every fixed $0<d<\infty$, $G/n^2\to d$, write $z=ds/f^3$. In probability,
$$
\kappa\int(fs)^{1/3}q(z)\,dx-o_P(1)
\ \le\ m_g^-/T^2\ \le\
\kappa\int(fs)^{1/3}q_{\rm red}(z)\,dx+o_P(1).
$$
Here $q$ is the least primary count fraction of GP and $q_{\rm red}$ is the largest fraction among primary optimizers after merging all equal adjacent slopes (§4). At irrational arguments both are between absolute positive multiples of $\min(1,z^{1/5})$. Their values at rationals do not affect the integrals. In particular both fits have order $T^2$ even when Theorem 1 does not apply.

**Theorem 3.** For the reflected Gaussian pilot with $c n^{-1/5}\le b\le C n^{-1/5}$, along every $n^{199/100}\le G=o(n^2)$,
$$
m_g^-\ge c_f n^{4/15}G^{1/5}
$$
with probability tending to one. For deterministic bandwidths in this interval the matching upper bound in mean is [normal grid count](normal-grid-count.md), Corollary 3. This lower bound allows data-dependent bandwidths. It does not give ratio one in the shrinking range.

## 1. Slopes and counts in small sets

For the Gaussian reflection use the even periodic extension as in [grid pilots](grid-pilots.md), Corollary 3. Its mean derivative is the convolution with the extended slope, bounded by $s$ in absolute value and converging uniformly to $s$ on compact interior intervals, uniformly for $b\le b_2$. Taking cell suprema retains integrated squared bias $o(1)$ by first deleting fixed end strips. For centered noise the proof of that corollary bounds the expectation of the sum in (1), with the supremum over the whole bandwidth interval inside the cell supremum, by $C/(nb_1^3)$. Thus $\mathbb E D_n=o(1)$. No uniform consistency at the endpoints is assumed.

We will discard random families of $o_P(T)$ cells. They carry $o_P(T^2)$ occupied bins of the original fit, charging each bin at its first observation. Indeed the root estimate in the proof of A Lemma 8(b) gives
$$
m_J\le CT K_J(1+T\int_J|g'-s|^2)^{1/2},\qquad
\sup_{n,J}\mathbb E K_J^p\le C_p \quad (p<\infty). \tag{2}
$$
The deterministic derivatives of $f$ contribute a bounded term. Here the entire interval has positive bounded density, and the proof applies up to the boundary. To check the grid scope, the only competitor is the single bin between the first and last knots of $J$, still admissible. The bound on the local energy relative to $f$ is $C(1+(\Delta W)^2/s_0+T\int_J|g'-s|^2)$ for span length $s_0$ in $y=nF(x)$ and $W=N-y$. The tube estimate on all dyadic span sizes in that proof uses only empirical masses. Its Poisson moments transfer with a bounded factor since $P(J)\le1/2$ and the envelopes use only increments in $J$. Boundary bins add at most two. For $a$ selected cells, Cauchy–Schwarz gives the normalized count bound
$$
C\left(T^{-1}\sum_J K_J^2\right)^{1/2}(a/T+D_n)^{1/2}.
$$
This also gives uniform integrability of $m_g^-/T^2$ when $\mathbb E D_n\to0$, by Cauchy–Schwarz on events or by separating the term with $\sqrt{D_n}$, which vanishes in mean.

## 2. A fit with controlled energy

The original fit can have large energy at the ends even for $b=n^{-1/5}$ (A Theorem 3). We construct a different fit for applying MC. It agrees with the pilot fit on spans covering all but a vanishing share of the interval.

Group consecutive cells of $\mathcal J$ into blocks of $a=a_n$ cells, with a last remainder discarded, where $a\to\infty$ sufficiently slowly, $a=o(T)$. Keep a block only if
* its essential supremum slope error is at most $1/a$,
* it has an original knot in each of two strips, cells $2$ through $1+\lceil\sqrt a\rceil$ counted from the respective ends.

On each such block retain the original span from a knot in the left strip to one in the right strip. These spans are disjoint and have grid ends. The cell fraction lost to the first test is $O(a^3D_n)=o_P(1)$ by choosing $a$ slowly.

Here is a check of the second test. At a place $x$ outside $\{\mathcal M|g'-s|>s/32\}$, with $\mathcal M$ the uncentred maximal function, every bin $I\ni x$ of width $w$ has $\bar g_{\rm right}-\bar g_{\rm left}\ge sw/2-sw/32$ at any split. At the grid point nearest its midpoint the two empirical heights would differ by $sw/2$ up to $C\operatorname{osc}_I(P_n-F)/w$, provided $w\gg1/G$. The split gain is the product of the two lengths divided by $w$, times $v(2\Delta_g-v)$ with $v$ this signed height difference and $\Delta_g$ the mean difference. Thus an optimal bin of width at least $r/T$, $r\ge1$, through such a place requires $\operatorname{osc}_I(P_n-F)\ge c_f w^2$. For each fixed $x$ the probability of this oscillation on some such interval is at most $C_f/r^3$. Indeed on intervals of radius $u$ about $x$ the expected squared oscillation is at most $C u/n$ by the empirical maximal inequality (condition on the local count, use the uniform empirical CDF bound and the binomial variance). Sum over doubled radii from $r/T$. The maximal-function exceptional set has length $O(\sqrt{D_n})$. A strip without knots consists of places in bins of width at least $c\sqrt a/T$. Enlarging from failed strips to their blocks multiplies length by at most $C\sqrt a$, giving $O_P(a^{-1}+\sqrt{a D_n})=o_P(1)$. Together with the strip margins, the omitted portion is covered by $o_P(T)$ original cells. All uses here have $G\ge n^{199/100}$ eventually, or $G/n^2$ tending to a positive limit.

Fill the complement by grid bins of widths between $c/T$ and $C/T$ (including the two outer pieces). This is possible by the unused outer cell on each side. Call the result $\widetilde H$. It has a common bound on $n\|\widetilde H-f\|_2^2$ divided by $T$ bounded in $L^2$. Indeed compare on each retained span with a similarly spaced grid partition. For these regular bins the sum of costs is bounded as in MC §3 Comparator by $C\sum_J(1+\operatorname{osc}_{J^*}^2 Z)$ for fixed bounded enlargements of the cells, $Z=n(P_n-F)/T$. Each oscillation has bounded fourth moment. In the comparison the pilot error may be centered separately on each span by mass conservation (A (2.1)). Its oscillation is at most $C/T$ by the slope test, costing at most $Cn/T^2=CT$ over all spans. This proves the bound, hence also the energy hypothesis of MC Theorem 2.

**Local limit.** In MC Proposition 6(ii) the proof applies to $\widetilde H$ with these changes. The tightness, nullity of the limiting knot set and unboundedness in both directions use only the energy estimate and empirical masses. A fixed-radius window in $t=TF(x)$ around a uniform place lies inside a single retained span with probability tending to one, since the omitted length is $o_P(1)$ and there are $O(T/a)$ boundaries. For replacements between knots in that window the scaled square roots of local oracle losses satisfy
$$
\sqrt{nL_f(\widetilde H;I)}
\le\sqrt{nL_f(H';I)}+2\sqrt n\,|I|^{3/2}/a
=\sqrt{nL_f(H';I)}+o(1).
$$
This is again the centered comparison, now using $|I|=O(1/T)$. Round the finite competitor to the same grid as in MC, whose mesh in $t$ tends to zero. Thus any strictly improving limiting replacement is impossible. For the subsequence argument one may include indicators of containment for all integer radii in the joint limit, each converging to one. The same holds at two independent places. The ground-state identification and the one- and two-place tests of MC Corollary 7 are then unchanged.

As in GP §5 the upcrossing measure of $\widetilde H$ divided by $T^2$ therefore tends weakly in probability to $\mu(dx)=\kappa(fs)^{1/3}dx$. The omitted regions carry negligible upcrossings even though selected by the data. Round them out to entire deterministic unit roots in $t$, still $o_P(T)$ roots. MC Theorem 2 bounds the sum of absolute leaf errors over *all* roots after normalization by $O(a_0^{1/14})+o(1)$ in expectation for fixed smoothing width $a_0$. The smoothed mass over these roots is $o_P(1)/a_0$. Let $a_0$ tend to zero last.

Inside a retained span the target is increasing, so adjacent heights are nondecreasing and empty bins can occur only initially. Count crossings only in occupied bins. The downcrossings alternate with upcrossings up to bounded errors per span and per interval, almost surely by the finite-grid no-tie argument of GP. We obtain the same $\mu$ for these downcrossings. The original occupied count outside retained spans is negligible by (2).

## 3. Words and pilot loss

Use GP §6 inside retained spans, with the energy of the modified fit. Drop sampling blocks crossing a span endpoint. At block length $b_0$ in $y$ this loses $O_P(T b_0)$ crossings by the simultaneous block observation bound. This is $o_P(T^2)$ both for $b_0=\lceil\log^8 n\rceil$ and for RT's $b_0=\lceil n^{38/500}\rceil$. Also drop blocks meeting the end of any initial flat part, with the same bound. Blocks wholly inside empty parts have no occupied crossings. The rank comparison and simultaneous prefix bounds of GP therefore give its word law (4) for fixed word size. For growing words use instead the single good-word indicator of RT §2. Neither application conditions on the spans. The height cutoff of GP applies by the modified energy bound. For forcing in a span, use $s/2$ in place of $s$ in the sufficient grid split condition of GP §7 since $\Delta_g\ge sw/4$ on every bin there. Increase the forcing threshold accordingly.

Write $R$ for the retained word's rank span, $L$ for its grid width, $B=\lfloor L/R\rfloor$, $A=L-BR$. In these local coordinates $B\asymp G/n$. Denote by $\eta$ a bound on the span's slope error. In the units of GP (2), replacing $f$ by $g$ adds a term bounded, after subtracting the value for the single bin, by
$$
C_f\eta\, (G/n^2) R\left(\sum|m|+R\right). \tag{3}
$$
Indeed the physical loss multiplier is $n^2B^3/G$. A path with widths $Bk+m$ differs from the single-bin fit in $L^1$ on the span by exactly
$$
\frac1n\sum\left|k-\frac{R(Bk+m)}{L}\right|
\le\frac{\sum|m|+A}{n B}.
$$
The oscillation of $g-f$ is at most $\eta L/G=O_f(\eta R/n)$. Use the centered loss difference $-2\int(H-H_{\rm single})(g-f)$ to get (3).

For bounded $G/n^2$, the weighted Cauchy–Schwarz comparison in RT §3 still gives $\sum|m|\le C_f R^2$ for the pilot path, because (3) grows at most linearly in that sum. For any fixed word the feasible bounded competitors therefore include every primary optimizer, by GP's interpolation argument. Conversely the actual knots are listed returns. At fixed $d>0$ the pilot objective differences converge on this finite list to GP (1) at $z=ds/f(x)^3$, as $\eta\le1/a\to0$. Thus outside neighborhoods of finitely many rational comparison values the actual paths are primary minimizers. They have no equal adjacent slopes $m/k$ since these give identical physical heights, permitting a loss-free merge for **any** pilot. Higher moments need not decide all remaining ties in the same way as for $f$.

## 4. Which primary ties matter?

Call a primary path reduced if adjacent slopes $m/k$ are unequal. Merging equal slopes is neutral, so a reduced optimum always exists. For irrational $z$ define $q_{\rm red}(z)$ by the same free cycle average as $q$ with reward the maximum count among reduced primary optima. A forced gap endpoint cannot be merged away in any optimum. Thus reduction never couples separate runs across a forced gap. The averages are measurable by finite truncation as in GP.

The fixed-end theorem GP Claim 1 holds also for this maximum. Indeed the free reduced maximum on a finite word is piecewise constant in phase, so the same marked averaging applies. In the endpoint correction argument only primary excess matters. On a short run with the correct free total, replacement by a reduced primary maximum at that total preserves reduction across forced boundaries, since an equal neighboring slope there would contradict forcing. Away from the excluded distinct-total ties its reward is exactly the free reduced maximum. This gives the same uniform endpoint and trimmed conclusion. The upper bound of RF applies to this count since every reduced free optimum satisfies the strict merge inequality for irrational $z$, and RF's upper path sum includes all such paths. The lower bound follows from $q_{\rm red}\ge q$.

Sandwich the actual count in each word between the primary minimum count and reduced maximum count at its endpoint residue, then take the extrema over residues. Apply GP §8 with these two functions, including the trimming error for the upper one. Fixed word truncation precedes the removal of rational comparison neighborhoods and the large word limit. This proves Theorem 2.

For irrational $z>1/2$ the two envelopes agree. In the free problem the only possible composite joins two unit gaps. Its increment must be even by the odd split test in [Poisson transition](poisson-transition.md), Proposition 2. Refining all such joins produces the unique separately rounded path except on finitely many phases per word. An eligible pair of equal unit increments cannot overlap another since $2z>1$. Every reduced optimum must merge precisely these pairs. Thus both envelopes equal $1-e^{-2}(1-z)_+$.

For irrational $1/3<z<1/2$ use the refinement in [return branch](return-branch.md). Every optimal path refines, by splitting only at identical slope, to elementary gaps and odd-increment pairs of units. Outside finitely many phases per word this refined optimum is unique, since the positive pair gains conflict only in groups of two and each conflict has just one tie phase within its overlap. Hence every reduced optimum is the coarsening into maximal constant-slope runs of this same refined sequence. In particular $q_{\rm red}=q$ here too. The argument uses free phases only, with the endpoint constraints handled separately by the two envelope limits above.

At finite $d>0$, $z(x)$ is strictly monotone, so the exceptional rational levels and equality at either threshold have zero $\mu$ mass. For $d=\infty$ the forcing test itself forces both ends of **every** elementary gap on clean words of bounded height, since $G/n^2\to\infty$. This gives the full crossing count directly, with the same negligible discarded fraction. Applying the result also to $g=f$ proves Theorem 1, including ratio one by positivity.

## 5. Shrinking grids

Use the notation $P=n^{1/500}$ and $M=\lceil P^6\rceil$ of RT. For the bandwidths of Theorem 3 require in addition that a retained block have slope error at most $P^{-52}$. This still loses $o_P(1)$ of the length. Indeed outside strips of width $n^{-1/5}\log n$ the reflected bias in the slope is smaller than every power of $n^{-1}$ by the Gaussian tail. The expectation of the integrated squared cell suprema of the centered noise is $O(n^{-2/5})$ as in §1. Enlarging failed cells to their blocks costs at most $O_P(aP^{104} n^{-2/5})=o_P(1)$ for slowly growing $a$. Enlarge the deterministic end strips by one block on each side. All of §2 still applies.

Apply RT §2 with the preceding retained-span restrictions and the larger forcing threshold $C_fP^5$ chosen with $s/2$. The extra edge-gap requirements still fail with probability exponentially small in $M/P^{5/2}$. There remain at least $c_f T^2/M$ clean good words with high probability. For each, $R\le P^{13}$ and the additional error (3) on the bounded candidate set is $O_f(P^{-52}R^3)=O_f(P^{-13})$. The other errors from RT §3 remain $O_f(P^{-12})$ and every primary competitor under the bound remains feasible. The actual primary excess is consequently at most $P^{-11}$ for large $n$. Reduction was checked in §3. RT §1 gives at least $c_f M (G/n^2)^{1/5}$ occupied bins per retained word. Their interiors are disjoint, proving Theorem 3.

**Limitations.** Where $ds/f^3<1/3$ the fixed-$d$ comparison could require a more precise analysis of persistent primary ties. No equality of the two envelopes there is assumed. The shrinking result is an order bound and leaves most intermediate grids open. Condition (1) uses local slope suprema and does not cover arbitrary step pilots.
