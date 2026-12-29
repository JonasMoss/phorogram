# The pilot has as many bins as the oracle: ratio one up to $n^{22/51-\epsilon}$

**Why count bins?** Two histograms can have nearly the same squared error and very different numbers of bins. The [attainment entry](../entries/attainment.md) explains how a smooth estimate of the density, called the pilot, can guide the choice of bin edges. Both the pilot fit and the oracle use the observed counts for bin heights. The oracle chooses the edges that bring the histogram closest to the true density. The pilot fit chooses them to come closest to the estimate. Here we ask when the two choices recover the same number of occupied bins up to a vanishing relative error.

**Status.** The three count theorems remain **Paper**. **Lean** proves the uniform slope and oscillation estimates in §1, including the pilot conditions for both grid ranges, the long-bin bound and subdivision in §2, the sample second moments in both parts of Lemma 2 and the sample comparison of Corollary 3, including the reflected Gaussian pilot. It proves Lemma 1 for fixed-size iid samples and for the Gaussian lattice on finite intervals and the line, including existence and fixed-price uniqueness on the line. It also proves Lemma 4, the Poisson–Gaussian strong approximation, (4.1) for deterministic and cutoff Gaussian slopes, and the transfer of path moments in §5. For the reflected pilot with fifth-root bandwidth it proves (5.1) and both scaled cost limits on the stated polynomial grid ranges, as well as the price inequalities (5.4). It proves the finite-grid Gaussian comparison (5.2) and its uniform limits. The step to mean counts (5.3) is **Lean, conditional** on two uniform second moments at negative prices. Those bounds, higher count moments and the Gaussian count formula (3.2) remain **Paper**, as do the quoted lemmas from GL, GP, MC and NG.

AI agents wrote the note. Another agent refereed the [two drafts](../reviews/sample-to-limit-referee.md) and the [merged note](../reviews/ratio-one-general-referee.md). It found no fatal error. A separate AI referee read the revised Lemma 1. Its requests about lattice spacing, grid indices and simultaneous intervals are addressed below. The latest edits have not been reread. **No human has read this.**
Marks: **[P]** proved here, **[Q]** quoted, **[H]** heuristic, **[N]** numerical.

**Result.** The first three rows: $f\in C^{1,1}[0,1]$, $\inf f>0$, $f$ not constant. Zeros and flat pieces of $f'$ are allowed. $g$ is the reflected Gaussian kernel estimate from the same sample with $b\asymp n^{-1/5}$, and $n^{1/3}\ll G$.

| Grid | $m_g/m_f\to1$ | Needs |
|---|---|---|
| $G\le n^{22/51-\epsilon}$ | Theorem 1 | nothing more. $\frac{22}{51}=0.431>\frac5{12}$ |
| $G\le n^{7/11-\epsilon}$ | Theorem 2 | (J): no jump at price zero in a lattice problem with one parameter |
| $G\le n^{7/11-\epsilon}$ | Theorem 3, with the limit of $m/J$ | (H): a limit in the same problem |
| Normal density on the grid of the paper, pilot not reflected, bandwidth by cross-validation | Corollary 5 | nothing more |

GL = [grid-law.md](grid-law.md), GP = [grid-pilots.md](grid-pilots.md), MC = [mean-constant.md](mean-constant.md), RO = [ratio-one.md](ratio-one.md).

**The idea.** Cut $[0,1]$ into windows of fixed length $2R$ in natural units.
* *Far data* reach a window only through an exact common knot at tight distance (Lemma 1).
* *A constant error* $g-f$ on a window costs nothing. *A small slope error* changes the law of the window by $o(1)$.
* *The pilot does not see the window:* its slope there is asymptotically independent of the sample inside (Lemma 4).
* *All other errors* are small errors of cost. They are absorbed by a bound on near ties (Theorem 1) or by a small price per bin (Theorems 2 and 3).
* *Where $f'$ is small* there are few bins, for $f$ and for $g$ (Lemma 2).

## 1. Setting and results

$T=n^{1/3}$, $\lambda=G/T\to\infty$, $w=\lambda^{-2/5}$, $p=w^3=\lambda^{-6/5}$, $J=T\lambda^{1/5}=Tw^{-1/2}$. Note $\lambda w^{5/2}=1$.
**Natural units:** length $T|I|$, height $T^2(P_n-P)$. The mesh is $1/\lambda$, heights lie on a lattice with step $1/T$, up to a drift. A bin of natural length $l$ costs $\frac{\sigma^2l^3}{12}+\frac{(\Delta Y)^2}l$ in $nL$ if the target has slope $\sigma$, and $Y$ has variance $f$ per unit length. A *price* $\beta p$ is added to the cost of each bin.
$K_q$ is the knot set of a minimizer of $\int(H-q)^2$, $m_q$ its number of occupied bins, $q=f$ (oracle) or $q=g$ (pilot). As $\inf f>0$ and $n/G\ge n^c$, all cells are occupied with probability tending to one, so $m_q$ is the number of knots up to one.

**Pilots.** Put $e=g-f$. A deterministic pilot has $|g'|\le M_0$ and $\sup_{[\zeta,1-\zeta]}|e'|\to0$ for each $\zeta>0$. The other choice is the [reflected Gaussian estimate](../lean/KernelSlope/Risk.lean) $g_b$ from the same observations. The count theorems take deterministic $b>0$ with $b\log n\to0$ and $nb^3/\log n\to\infty$.

**Uniform slope consistency (Lean).** Let the observations be iid from a nonnegative $C^1$ probability density $f$ on $[0,1]$. For this result it suffices that the deterministic bandwidth satisfies $b\to0^+$ and $nb^3/\log n\to\infty$. By [`kernel_uniform_slope`](../lean/KernelSlope/Uniform.lean) there is a fixed $M$ such that for every $0<s<1/2$ and $\epsilon>0$, for all sufficiently large $n$, outside one measurable event of probability at most $4/n$,
$$\sup_{[0,1]}|g_b'|\le M,\qquad \sup_{[s,1-s]}|g_b'-f'|\le\epsilon.$$
The second supremum [tends to zero in probability](../lean/KernelSlope/Uniform.lean). On the whole closed interval this convergence holds **if and only if** both one-sided derivatives $f'(0)$ and $f'(1)$ vanish, by [`kernel_global_iff`](../lean/KernelSlope/UniformGlobal.lean). Reflection forces [both estimated slopes to be zero](../lean/KernelSlope/UniformMeanKernel.lean) for every sample.

**Rate for Lipschitz $f'$ (Lean).** Under the same hypotheses with $f'$ Lipschitz, [`kernel_uniform_rate`](../lean/KernelSlope/UniformRate.lean) gives, for each fixed interior strip and all large $n$, outside a measurable event of probability at most $4/n$,
$$\sup_{[s,1-s]}|g_b'-f'|\le C_s\left(b+\sqrt{\frac{\log n}{nb^3}}\right).$$
For [`fifthBandwidth`](../lean/KernelSlope/UniformFifth.lean) $b=n^{-1/5}$, [`kernel_fifth_scaled`](../lean/KernelSlope/UniformRate.lean) verifies the scaled slope condition of Theorems 1 and 2 whenever $\lambda\ge0$ eventually and $\lambda\log n/n^{2/5}\to0$. This includes [every power](../lean/KernelSlope/UniformFifthRate.lean) $\lambda=n^a$ with $a<2/5$.

*Proof idea.* [The mean derivative](../lean/KernelSlope/UniformMeanKernel.lean) integrates $f'$ against a signed sine kernel. The absolute value of the sine kernel is bounded by the reflected kernel, which has mass one and [concentrates near the evaluation point](../lean/KernelSlope/UniformMeanLocal.lean). To see why the signed mass tends to one in the interior, test it on $\sin(\pi x)$. Smoothing multiplies this function by $e^{-(\pi b)^2/2}$, and the function is bounded away from zero on the strip. [Uniform continuity](../lean/KernelSlope/UniformMean.lean) then gives the interior limit. If $f'$ vanishes at the ends, [the missing mass there](../lean/KernelSlope/UniformMeanEnds.lean) multiplies a uniformly small slope. For Lipschitz $f'$, the [first absolute moment](../lean/KernelSlope/UniformMoment.lean) of the reflected kernel is at most $48b$, giving the [linear bias bound](../lean/KernelSlope/UniformBias.lean).

The [centered derivative](../lean/KernelSlope/UniformCenter.lean) is an average of centered contributions from single observations. Parseval bounds the [second moment](../lean/KernelSlope/UniformScoreBound.lean) of each uncentered contribution by $C/b^3$, which also bounds its magnitude. At the [chosen tolerance](../lean/KernelSlope/UniformRateScale.lean), a [two-sided exponential bound](../lean/KernelSlope/UniformTail.lean) gives failure probability at most $2/n^2$ at each of the $n+1$ points $i/n$. By [differentiating the series](../lean/KernelSlope/UniformOscillation.lean), the centered slope changes by at most $128/(nb^3)$ across a mesh cell. This proves the [uniform noise rate](../lean/KernelSlope/UniformNoiseRate.lean) on all of $[0,1]$.

**Oscillation (Lean).** For $0<\zeta<1/2$ and $R>0$ let $\omega$ be the supremum of $|g'(x)-g'(y)|$ over $x,y\in[\zeta,1-\zeta]$ with $T|x-y|\le2R$. Under the hypotheses of the Lipschitz slope rate above, [`kernel_oscillation`](../lean/KernelSlope/Oscillation.lean) gives, for all sufficiently large $n$, outside one measurable event of probability at most $4/n$,
$$\omega\le 2R\,C_{\zeta}\Bigl\{\frac1T+\frac{(\log n)^{1/2}}{T(nb^5)^{1/2}}\Bigr\}.\tag{1.1}$$
For a fixed strip the same event works for every $R>0$ and $T>0$. Below, $T=n^{1/3}$ and limits involving the pilot hold in probability for each fixed $R,\zeta$.

*Proof idea.* Write $v=f'$ with one-sided values at the ends and let $K_b$ be the reflected Gaussian kernel. [Integration by parts](../lean/KernelSlope/OscMeanParts.lean) gives the second derivative of the mean pilot as
$$\int_0^1 v'(t)K_b(x,t)\,dt+v(0)K_b(x,0)-v(1)K_b(x,1).$$
The integral is bounded in magnitude by the Lipschitz constant of $v$, since $K_b$ is nonnegative with mass one. For $0<b\le1$ and $x$ in the strip, [each endpoint kernel is at most $24/\zeta$](../lean/KernelSlope/OscMean.lean). This gives a uniform bound even when the endpoint slopes are nonzero.

For the random term, [`bendScore_second_moment`](../lean/KernelSlope/OscScoreBound.lean) bounds the second moment of $\partial_x^2 K_b(x,X_1)$ by $C/b^5$ using Parseval. Multiplying the contribution by $b$ multiplies its second moment by $b^2$, giving the same $C/b^3$ bound used for the slope. The [scaled centered second derivative](../lean/KernelSlope/OscCenter.lean) changes by at most [$128/(nb^3)$](../lean/KernelSlope/OscSpatial.lean) in a mesh cell of width $1/n$. The [same concentration proof](../lean/KernelSlope/UniformNoiseRate.lean) as for the slope gives, after division by $b$, a [uniform fluctuation bound](../lean/KernelSlope/OscNoise.lean) of order $\sqrt{\log n/(nb^5)}$ on $[0,1]$. Apply the mean value theorem on the strip. This works even when $nb^5$ stays bounded.

**Theorem 1 [P].** If
$$\lambda^{17/5}\Bigl(\frac{\log n}T+\omega\Bigr)\to0,\qquad\lambda^{1/2}\sup_{[\zeta,1-\zeta]}|g'-f'|\to0,$$
then $m_g/m_f\to1$ in probability, for all minimizers at once.

**The lattice problem.** $\xi_i$ iid $N(0,1)$, $i\in\mathbb Z$. A bin of $k$ sites costs $\frac{\theta k^3}{12}+\frac{(\sum\xi)^2}k+\beta\theta^{2/5}$. $K_{\theta,\beta}$ is the optimal set as in GL, section 3, and $\psi(\theta,\beta)=\Pr(0\in K_{\theta,\beta})$. For fixed $\beta$ and small $\theta$ it exists and is unique (Lemma 1). $\psi$ decreases in $\beta$. $\psi(\theta,0)\asymp\theta^{4/15}$ [Q, GL, Theorem 0].

> **(J)** $\displaystyle\lim_{h\to0}\limsup_{\theta\to0}\theta^{-4/15}\{\psi(\theta,-h)-\psi(\theta,h)\}=0.$
>
> **(H)** There are $\beta_0>0$ and $\nu_*$ on $[-\beta_0,\beta_0]$, continuous at $0$, with $\theta^{-4/15}\psi(\theta,\beta)\to\nu_*(\beta)$ for $|\beta|\le\beta_0$. Put $c_*=\nu_*(0)$.

(H) implies (J). Both are open. (J) is (D) of RO for the lattice.

**Theorem 2 [P, given (J)].** If
$$\frac{\lambda^{11/10}\log n}T\to0,\qquad\lambda\,\omega\to0,\tag{1.2}$$
and $\lambda^{1/2}\sup_{[\zeta,1-\zeta]}|g'-f'|\to0$, then $m_g/m_f\to1$ in probability, for all minimizers at once.

**Theorem 3 [P, given (H)].** Under (1.2) alone, for all minimizers at once, in probability
$$\frac{m_f}J\to c_*\int_0^1\Bigl(\frac{f'^2}f\Bigr)^{4/15}dx,\qquad\frac{m_g}J\to\text{the same limit}.$$

**Pilot conditions for $b\asymp n^{-1/5}$ (Lean).** Keep the density assumptions of (1.1). Let $b$ be deterministic and eventually between [two fixed positive multiples](../lean/KernelSlope/OscRange.lean) of $n^{-1/5}$. Then [`FifthRange.log_small` and `FifthRange.oscillation`](../lean/KernelSlope/OscFifth.lean) give $b\log n\to0$ and $\omega\le C_{R,\zeta}\sqrt{\log n}/T$ outside an event of probability at most $4/n$ for all large $n$.

Assume $0\le G\le n^a$ eventually and take the exponents in either row below. For each $\epsilon>0$ and all sufficiently large $n$, the following three quantities are simultaneously at most $\epsilon$ outside one measurable event of probability at most $8/n$. This is [`ReflectedRates`](../lean/KernelSlope/OscRates.lean).
$$\lambda^q\frac{\log n}T,\qquad \lambda^r\omega,\qquad \sqrt{\lambda}\sup_{[\zeta,1-\zeta]}|g_b'-f'|.$$

| Pilot conditions | Grid exponent | $q$ | $r$ | Lean declaration |
|---|---|---|---|---|
| Theorem 1 | $a<22/51$ | $17/5$ | $17/5$ | [`reflected_rates_one`](../lean/KernelSlope/OscRates.lean) |
| Theorem 2, including (1.2) | $a<7/11$ | $11/10$ | $1$ | [`reflected_rates_two`](../lean/KernelSlope/OscRates.lean) |

The [grid calculation](../lean/KernelSlope/OscGridScale.lean) uses $(a-1/3)q<1/3$ for the logarithmic term, $(a-1/3)r<1/3$ for oscillation and $a-1/3<2/5$ for the slope error. The count conclusions above remain **Paper**.

**Integer grids (Lean).** For $f(x)=2/3+x^2$ and $b=n^{-1/5}$, [`quadratic_oscillation`](../lean/GridCounts/OscExample.lean) checks the window bound. In the same file, [`quadratic_rates_one` and `quadratic_rates_two`](../lean/GridCounts/OscExample.lean) check the respective rows on $G=\lfloor n^{5/12}\rfloor$ and $G=\lfloor n^{3/5}\rfloor$. Both [rounded grids](../lean/GridCounts/PowerGrid.lean) satisfy the growth assumptions of sample Corollary 3, whose comparison is verified by [`quadratic_power_windows`](../lean/GridCounts/OscExample.lean).

**Remarks.**
* *Smaller grids.* With GP, Theorem 1(a),(c), the ratio tends to one for all $G$ with $cT\le G\le n^{22/51-\epsilon}$. [P: pass to subsequences along which $\lambda$ converges in $(0,\infty]$.]
* *Bandwidth from the sample.* If $\hat b\in\{2^{-j}\}$ and $\hat b/b_n$ is tight in $(0,\infty)$ for a deterministic $b_n$, the theorems hold for $g_{\hat b}$. Up to a small probability only boundedly many values occur. [P]
* *$f\in C^{1,\alpha}$.* Only $\omega$ and the drift in step 2 change. Add $\lambda^{17/5}T^{-\alpha}\to0$ in Theorem 1 and $\lambda T^{-\alpha}\to0$ in Theorems 2 and 3. [P] For $f\in C^1$ alone the question is open.
* *The normal density* conditioned to a fixed interval $[-M,M]$ is covered, with its zero of $f'$. For the growing core of the paper see section 6.

## 2. Flat and steep intervals

**Subdivision (Lean).** For $f\in C^1[0,1]$ and $\delta>0$, [`mixed_subdivision`](../lean/GridCounts/MixPartition.lean) divides $[0,1]$ into $N=N(f,\delta)$ equal pieces. Each piece is **flat** ($|f'|\le2\delta$ inside) or **steep** ($f'\ge\delta$ throughout the interior or $f'\le-\delta$ throughout). Choose a mesh on which the oscillation of $f'$ is less than $\delta$. If $|f'|$ exceeds $2\delta$ anywhere inside a piece, the whole interior is steep with the same sign. This works for any zero set of $f'$.

For $\zeta>0$ let $D=D_{\delta,\zeta}$ be the union of the steep intervals, each shortened by $\zeta$ at both ends. Windows $W_j$ of natural length $2R$, with middle $x_j$ and grid ends, tile $D$ up to $O(R/T)$ at the ends. (Rounding to the grid changes $R$ by a factor $1+O(1/\lambda)$, which plays no role.)
**Order of limits:** $n\to\infty$ with everything else fixed. Then the auxiliary $k_0\to\infty$, $A_1\to\infty$ (Theorem 1) or $h\to0$ (Theorems 2, 3). Then $R\to\infty$, then $\zeta\to0$, then $\delta\to0$. $C$ does not depend on $\delta,\zeta,R$. $C_\delta,C_R$ may (and $C_R$ may depend on $\delta$).

**Long bins (Lean).** *With probability tending to one, every fitted bin meeting $D$ has natural length strictly less than $4\log n$.* Here are the hypotheses of [`sample_long_bins`](../lean/GridCounts/LongSample.lean). Take iid observations from a continuous strictly positive density $f$ on $[0,1]$, $\lambda\to\infty$ and $n/G\to\infty$. Fix $\delta,\zeta>0$ and $M\ge0$. There is a fixed $0<\rho\le\min(\zeta/2,\delta/(2\cdot10^{27}))$ for which the following holds.

For each fixed grid offset, one event works for all steep intervals, targets and tied minimizers at once. Its probability tends to one uniformly in the offset. Allow every zero-price minimizing grid path with knots in $[0,1]$, on any pair of grid endpoints. For the target $q$ require [`LongPilot`](../lean/GridCounts/LongBin.lean). This means $e=q-f$ is continuous on $[0,1]$, differentiable inside, with $|e'|\le M$ there and $|e'|\le\rho$ on $(\rho,1-\rho)$. The oracle always qualifies. The target can depend on the data. For $D$ we may take the union over *all* intervals $[A,B]\subset[0,1]$ on whose interior $f$ is differentiable and either $f'\ge\delta$ throughout or $f'\le-\delta$ throughout, trimming each by $\zeta$ at both ends.

*Proof idea.* Put $s=(\log n)/T$ and $\epsilon=\delta s/16$. With probability tending to one, simultaneously on every grid interval in $[0,1]$ of length at least $s$, the empirical height differs from the mean of $f$ by at most $\epsilon$. [`sample_long_noise`](../lean/GridCounts/LongNoise.lean) uses a Poisson tail with parameter $4\log n$, a factor $C\sqrt n$ for conditioning on sample size and at most $(n+1)^2$ endpoint pairs. If a grid cut leaves both pieces at least $s$ long, optimality [bounds the contrast](../lean/GridCounts/LongSplit.lean) between their means of $f$ by $2\epsilon+2r$, where $r$ bounds the contrast for $e$.

* If the bin lies in $[A+\zeta/2,B-\zeta/2]$ and has length $b\ge4s$, a grid cut near its midpoint leaves both pieces at least $s$ long. Their [means of $f$ differ](../lean/GridCounts/LongMean.lean) by at least $\delta b/2$, whereas $r\le\rho b$. This contradicts the contrast bound.
* Otherwise a bin meeting $[A+\zeta,B-\zeta]$ overlaps $[A,B]$ by at least $\zeta/2$. [Place three grid points](../lean/GridCounts/LongGrid.lean) there, separated from one another and the bin ends by at least $d=\zeta/16$. Test each cut separately. If all three contrasts for $f$ are at most $k$, each of the two interior pieces has mean within $2k/d$ of the whole-bin mean. Indeed for a bin $[u,v]$ with mean $\bar f$, the magnitude of $\int_u^t(f-\bar f)$ is the contrast at $t$ times $(t-u)(v-t)/(v-u)\le1$. The two interior means differ by at least $\delta d$, so [`SteepOn.three_cuts`](../lean/GridCounts/LongThree.lean) gives $\delta d^2\le4k$. The [boundary strips](../lean/GridCounts/LongMean.lean) allow $r=4M\rho+2\rho$. With $k=2\epsilon+2r$, [`long_bin_bound`](../lean/GridCounts/LongBin.lean) rules this out by choosing $\rho$ small and then $n$ large.

**Example (Lean).** For $f(x)=1/2+x$ and $G=\lfloor n^{2/3}\rfloor$ on the unshifted grid, [`linear_long_bins`](../lean/GridCounts/LongExample.lean) checks existence of a fit from $0$ to $1$ and the bound for every oracle fit on $[\zeta,1-\zeta]$.

**Reflected pilot (Lean).** [`reflected_pilot_slopes`](../lean/GridCounts/ReflectedPilot.lean) verifies the pilot hypothesis of Corollary 3 under the bandwidth assumptions of the uniform slope result in §1. Since $f'$ is bounded, [`PilotSlopes.long`](../lean/GridCounts/MixPilot.lean) supplies the required global and interior bounds on $e'$ for the long-bin argument.

## 3. Three lemmas on counts

**Lemma 1 (exact common knots, Lean).** For the sample see [`sample_common_rate` and `SampleRate`](../lean/GridCounts/ConeSampleLemma.lean). The proof follows MC, Lemma 5. Take $n$ iid observations on $[0,1]$ from a strictly positive $C^1$ density $f$. Fix $\delta>0$. There are constants $C_\delta,c_\delta>0$ depending only on $f,\delta$. Take any $\beta_0\ge0$ and grid sequence with $\lambda=G/T\to\infty$ and $n/G\to\infty$. For all sufficiently large $n$ the following holds uniformly in the grid offset and the choices below.

Let $I_0=[A,B]\subset[0,1]$ have natural length at most $2(\log n)^2$. Fix $|\sigma|\ge\delta$ and let $\mathcal Q$ consist of targets continuous on $I_0$, differentiable in its interior, with $|q'-\sigma|\le10^{-27}|\sigma|$ there. Require $f\in\mathcal Q$. Fix a test interval $[L,U]\subset I_0$ with $T(U-L)\ge d\ge1$.

*With probability at least $1-C_\delta e^{-c_\delta\sqrt d}$ there is one grid point $t^*\in[L,U]$ that is an interior knot of all the following fits at once.* Allow every target $q\in\mathcal Q$, every price $\beta p$ in natural units with $|\beta|\le\beta_0$, and every minimizing partition of any interval $I_1$ with grid endpoints containing $[L,U]$. Require either

* $I_1\subseteq I_0$, or
* $[L,U]$ lies in the middle half of $I_0$ and every fitted bin meeting that half has length at most $(B-A)/4$.

The second alternative includes the global fits with $I_1\supseteq I_0$. Only the minimizer needs to satisfy the length bound. The [exact event](../lean/GridCounts/ConeSampleNatural.lean) includes ties between minimizers. It uses bin counts on $(a,b]$ and adds $\beta p/n$ per bin to integrated squared error. For the given test, [`selectedSite_meas` and `selectedSite_congr`](../lean/GridCounts/ConeSampleSelect.lean) give a measurable choice of $t^*$ determined by the cumulative counts on the lattice. Each observation is recorded by its first grid point to the right or at equality and whether it is positive. This record has countable range, so [`naturalKnot_meas`](../lean/GridCounts/ConeSampleSelect.lean) covers the simultaneous event even for uncountably many targets. [`linear_sample_rate` and `integer_sample_regime`](../lean/GridCounts/ConeSampleExample.lean) check $f(x)=1/2+x$ and the example $G=\lfloor T^2\rfloor$.

**Gaussian lattice (Lean).** In normalized units put $u=\theta^{1/3}$ and use the lattice $a+u\mathbb Z$. Let $Y$ be two-sided Brownian motion built from independent Wiener paths. There are $C,c,u_0>0$ such that for every $a,L\in\mathbb R$, $0<u\le u_0$ and $d\ge1$, the outer probability that **no** single lattice site in $[L,L+d]$ works for all the following fits is at most $Ce^{-c\sqrt d}$.

* Take any finite grid interval containing $[L,L+d]$, any price $-u/10^{13}\le\pi\le10^{-26}$ and any minimizer. One may use the linear cost $l^3/12+(\Delta Y)^2/l+\pi$, or the integrated histogram cost of step 2 with the centering and slope conditions on that fitted interval. No bound on bin length is required. The site is an interior knot.
* For the linear cost, the site belongs to every optimal set on the line at every such price. An optimal set is unbounded both ways and minimizes between every two of its knots.

See [`wiener_line_rate`](../lean/GridCounts/ConeTwoSided.lean), [`lineSite` and `forcesSite.mem_line`](../lean/GridCounts/ConeLine.lean) and [`latticeFit`](../lean/GridCounts/ConeGaussianRate.lean). [`latticeNoise_indep`, `latticeNoise_law` and `latticeWalk_cost`](../lean/GridCounts/ConeGaussianModel.lean) identify the model of §1. The increments of $Y(a+ui)/\sqrt u$ are iid standard normals and the costs agree bin by bin. For any fixed $\beta_0$, [`lattice_prices`](../lean/GridCounts/ConeWiener.lean) puts all $\pi=\beta\theta^{2/5}$ with $|\beta|\le\beta_0$ in range for sufficiently small $u$, since $|\pi|/u=|\beta|u^{1/5}$. The probability bound uses outer measure so that no measurability assumption about the family of all targets is needed.

*Proof.* Start with Poisson sampling of intensity $nf$. The lattice proof starts directly with independent normal increments. Use [MC, Lemma 5](mean-constant.md#4-the-brownian-problem-on-the-line) coordinates. For local variance $f_0$ per unit length, divide lengths by $s=(f_0/\sigma^2)^{1/3}$, heights by $\sqrt{sf_0}$ and costs by $f_0$. These scale factors and their inverses are bounded for fixed $\delta$. The reference slope now has magnitude one. We give explicit, deliberately narrow margins for the finite grid proof.

**The event.** Write $Y$ for the centred path relative to a local origin. All tests are at grid sites. Put $\rho=10^{-11}$ and $S=[1/2-\rho,1/2+\rho]$. The [`ReferenceSpike` event](../lean/GridCounts/ConeDrift.lean) at $t^*\in S$ requires the following.

* On the buffers $[-256,0]$ and $[1,257]$, $|Y|\le10^{-19}$. On $[-256,257]$, $Y\ge-10^{-6}$. On $(\rho,1-\rho)\setminus S$, $Y\ge6$.
* $1.001\cdot10^{-5}\le Y(t^*)\le1.009\cdot10^{-5}$ and $Y(z)\ge Y(t^*)+\Lambda|z-t^*|$ throughout $S$, with $\Lambda=300001$. In particular a tie fails the test.
* For each grid site $r$ within distance one of a buffer midpoint and every grid site $z$ in the reference interval, $|Y(z)-Y(r)|\le32+|z-r|$.

Index the sites of $S$ by $0,\ldots,N$. In constructing the event take $t^*$ at a minimum with index $i$ satisfying $N\le4i\le3N$. This extra restriction is for the probability estimate.

**1. Probability of the cone.**

**The Brownian event (Lean).** [`strictTube_positive`](../lean/GridCounts/ConeBrownian.lean) gives a single $p_*>0$ for all finite $A<-256$, $B>257$. On a measurable event of probability greater than $p_*$ the Brownian path recentered at zero satisfies [`StrictTube`](../lean/GridCounts/ConeTube.lean) on $[A,B]$. In particular the tip is within $10^{-12}$ of the centre and the cone slope is $2\Lambda$. Here is how the proof obtains a sharp minimum without conditioning on its location.

1. On $[0,1]$ a Brownian path has [positive probability](../lean/GridCounts/ConeSupport.lean) $p_V$ of staying at uniform distance at most one from $V(x)=1024|x-1/2|-512$. On this event a minimum on the mesh of $128m$ steps lies in the middle half. Sites more than $m$ steps away are already high enough for a cone of slope $0<\ell\le1$.
2. If arbitrarily fine meshes admit such a cone, take a convergent subsequence of the minimizing sites. [Continuity gives the cone on the entire interval](../lean/GridCounts/ConeValley.lean). Thus failure forces a near tie within $m$ steps on **every sufficiently fine mesh**. The [discrete Gaussian estimate](../lean/GridCounts/ConeBrownianGrid.lean) below bounds each probability by $D\ell$ with an absolute $D$. The [increasing union of tail intersections](../lean/GridCounts/ConeMeshValley.lean) has the same bound. There is no sum over mesh sizes.
3. Choose $0<c\le10^{-25}$ with $D(2\Lambda c)\le p_V/2$. Rescale time by $c^2$ and height by $c$. [`central_positive`](../lean/GridCounts/ConeCentral.lean) gives a cone of physical slope $2\Lambda$ with positive probability on $[1/2,1/2+c^2]$. The oscillation is now small enough to fit the height margins.
4. Impose [two continuous profiles](../lean/GridCounts/ConeWings.lean) on the independent increments on either side. Each rises to seven by distance $10^{-12}$ from the short interval, stays there through the wall and returns to the buffer level. Recentering at zero fixes the height of the tip. [`centerTube_positive`](../lean/GridCounts/ConeGlue.lean) joins the three events. The [outward increments](../lean/GridCounts/ConeOuterGuard.lean) stay within $20+s$ at elapsed time $s$ with probability at least $1/2$ on each side, uniformly in the two lengths. Independence retains at least a quarter of the central probability.

**From the Brownian event to the grid (Lean).** [`weak_coarse_probability`](../lean/GridCounts/ConeWeakTrial.lean) needs only weak convergence on a fixed window $[A,B]$ with $A<-256$, $B>257$. Parametrize the window on $[0,1]$. Suppose the continuous interpolations converge in law in the uniform topology to the Brownian increment path of duration $B-A$. Recenter at spatial zero when testing a path. Assume the regular meshes $u$ tend to zero and eventually satisfy [`SpikeGrid`](../lean/GridCounts/ConeMesh.lean). There is a $p_1>0$ independent of the window and the mesh sequence such that for **each** $0<\kappa\le10^{-13}$, all sufficiently fine grids in the sequence have $1\le M=\lfloor\kappa/u\rfloor$, $128M\le N$ and outer probability of coarse failure at most $1-p_1$.

The success sets $S_m$ vary with the grid. Use the [open sets](../lean/GridCounts/ConeWeak.lean) $G_n=\operatorname{int}\bigcap_{m\ge n}S_m$. Each strict Brownian path has a whole uniform neighborhood passing every sufficiently fine test. Hence the $G_n$ increase to a set of limiting probability greater than $p_1$. Fix one such $G_n$ and apply the open-set inequality for weak convergence. The [pathwise version](../lean/GridCounts/ConeMesh.lean) also applies if a coupling is available.

The [sampling argument](../lean/GridCounts/ConeTube.lean) needs uniform error at most $e$ and one central site with limiting height at most $e$ above the minimum, where $e\le10^{-20}$ and $6e\le\Lambda\kappa$. A discrete minimum is then at most $3e/(2\Lambda)$ from the limiting tip. This ensures the index lies in the middle half despite rounding. At distances at least $\kappa$ the extra slope covers both the location error and the height errors. This proof allows discrete ties before the near-tie test.

**The Poisson window (Lean).** Let $P$ be a probability law on $[0,1]$ with continuous density $f\ge m>0$. Write $C_n(J)$ for the count in $J$ of a Poisson sample of intensity $nP$. Take any sequence of windows $[a,a+w]$ with $0\le a$, $w>0$, $a+2w\le1$ eventually, $w\to0$ and $nw\to\infty$. Freeze the density at any $r\in[a,a+w]$. For fixed $D>0$ put
$$
 Z_n(t)=\sqrt{\frac{D}{nw f(r)}}\{C_n((a,a+wt])-nP((a,a+wt])\},\qquad 0\le t\le1.
$$
For any finite set of times at each $n$, there are measurable continuous interpolations agreeing with $Z_n$ at every one of those times. Their laws in the uniform topology converge to the law of $\sqrt D$ times standard Brownian motion. See [`ShrinkingWindow.poisson_limit`](../lean/GridCounts/ConeDensityLimit.lean).

Cut the expected count into [steps of size one](../lean/GridCounts/ConeUnitGrid.lean). The centred counts on these steps have [exactly the iid walk law](../lean/GridCounts/ConeUnitCounts.lean). [`poisson_donsker`](../lean/GridCounts/ConePoissonLimit.lean) follows from the [Poisson moments](../lean/GridCounts/ConePoissonSteps.lean) and [functional limit for iid walks](../lean/GridCounts/ConeDonsker.lean). The [integrated intensity](../lean/GridCounts/ConeMassClock.lean) times the squared jump height tends uniformly to $Dt$. A [comparison at nearby ticks](../lean/GridCounts/ConeCountBracket.lean) brackets each actual count, even across flat parts of a general clock. The spare width supplies the final comparison tick. The [local interpolation](../lean/GridCounts/ConeInterpolate.lean) itself uses only the original window. [`WindowClock.poisson_limit`](../lean/GridCounts/ConeSampleLimit.lean) transfers convergence without a union bound over grid sites.

**Poisson trials with growing guards (Lean).** [`histogram_coarse_probability`](../lean/GridCounts/ConeHistogramTrial.lean) gives a single $p_1>0$. For each such density and each $0<\kappa\le10^{-13}$ there is $K>0$ with the following property. In physical coordinates put $x(z)=x_0+hz$, $h>0$. Require $Kh\le x_0\le1-Kh$, $nh\ge K$ and $u\le1/K$. Use a finite observation grid with all $x(z)\in[0,1]$, central sites satisfying [`SpikeGrid`](../lean/GridCounts/ConeMesh.lean) and at least one site in each of $[-256,-129]$ and $[130,257]$. Write $F_n(x)=C_n((0,x])-nP((0,x])$. Test
$$
 Y(z)=\frac{F_n(x(z))-F_n(x_0)}{\sqrt{nh f(x_0)}}.
$$
Then $1\le M=\lfloor\kappa/u\rfloor$, $128M\le N$ and the probability of coarse failure is at most $1-p_1$ for **any** set of guard sites on the grid. This includes all of them. [`linear_coarse_probability`](../lean/GridCounts/ConeHistogramTrial.lean) checks $f(x)=1/2+x$.

First take $D=B-A$ on a fixed normalized window and include spatial zero in the interpolation sites. [`density_coarse_probability`](../lean/GridCounts/ConeDensityTrial.lean) applies the Brownian bound to the actual recentered counts. A violating choice at every proposed threshold would contradict the sequential limit, giving [one cutoff for all locations and offsets](../lean/GridCounts/ConeUniformTrial.lean). If $f\le H$, [`density_guard_failure`](../lean/GridCounts/ConeDensityGuard.lean) bounds the probability of the shape event and a guard failure outside $[-256-R,257+R]$ by
$$
 4\exp\{-m(31+R/2)/(2H)\}
$$
when $nh\ge1/m$ and $R\ge0$. Sort the observation distances outwards from the two buffer sites and apply the [Poisson crossing estimate](../lean/GridCounts/ConePoissonGuard.lean) in both directions. [`growing_density_coarse`](../lean/GridCounts/ConeGrowingTrial.lean) chooses a fixed $R$ making this cost at most half the fixed-window lower bound before choosing $\kappa$.

**Lean.** Write $0,\ldots,N$ for the sites of $S$. For a nondecreasing grid $g$, a probability law $P$ and $0<c\le1$, let
$$
 X_j=c\{\#(g_0,g_j]-nP(g_0,g_j]\}.
$$
Assume $B\ge1$ and $(b-a)/B\le c^2nP(g_a,g_b]\le B(b-a)$ for $0\le a<b\le N$.
For $A\ge0$, $1\le M\le N/128$, the following is an **unconditional** bound:
$$
 \Pr\left\{\begin{array}{l}
 \exists i,j\in\{0,\ldots,N\},\quad N/4\le i\le3N/4,\quad X_i=\min_k X_k,\\
 1\le |j-i|\le M,\quad X_j-X_i\le A|j-i|
 \end{array}\right\}\le D(A\sqrt M+c).
$$
For the Poisson sample $D$ depends only on $B$. For $n\ge1$ fixed-size iid observations assume also $P(g_0,g_N]\le1/2$ and allow dependence on $P$. See [`empirical_poisson_cone` and `empirical_fixed_cone`](../lean/GridCounts/ConeSample.lean). For a walk with independent standard normal increments the same bound holds with $c=0$ and an absolute constant ([`gaussian_cone`](../lean/GridCounts/Cone.lean)).

*Why the probabilities multiply.* For distance $r=|j-i|$ use the largest power of four $m\le(r+1)/2$. If the smaller index belongs to $[a,a+m-1]$, $a$ a multiple of $m$, the other belongs to $[a+2m-1,a+9m]$. Even at $m=1$ these blocks are separated by $m$ steps. Both block minima must be within $h=8Am$ of the global minimum. It is enough to treat $8A\sqrt M\le1$, since otherwise a constant times $A\sqrt M$ bounds one.

* First test each block against its **own** exterior, to the left of the first and to the right of the second. Both exteriors have length at least $N/8$. If the drop from the shared endpoint to the block minimum is $U$, the exterior cannot drop more than $U+h$. It uses independent steps. The [survival estimate](../lean/GridCounts/ConeSurvival.lean) gives $C(1+U+h)/\sqrt N$ for its conditional probability. The [maximal inequality](../lean/GridCounts/ConeMax.lean) gives $\mathbb EU\le C\sqrt m$. Thus each test costs at most $C\sqrt{m/N}$. The two tests are independent.
* Now hold **all** steps outside the gap fixed. The difference of the block minima is the gap increment plus a known offset. Neither exterior test uses this increment. The probability of landing within $h$ is at most $C(h+c)/\sqrt m$. This proves the [pair bound](../lean/GridCounts/ConePair.lean) without conditioning on which site wins.
* There are at most $2N/m$ block pairs at this scale. Summing $C(A\sqrt m+c/\sqrt m)$ over the powers of four gives the [claimed estimate](../lean/GridCounts/ConeTip.lean). The one-sided estimates use a bounded conditional mean overshoot at a crossing and an interval probability bound for sums, in both time directions. These are checked for [Poisson](../lean/GridCounts/ConePoisson.lean) and [Gaussian](../lean/GridCounts/ConeGaussian.lean) increments.

**Application to the central cells (Lean).** Write $m\le f\le H$ with $m>0$ and $f_0=f(x_0)$ at a trial origin. Use physical length $h=s/T$ per normalized unit and mesh $u=1/(Gh)$. Divide the normalized path by $\sqrt u$ and recenter it at the first central site. The jump of the resulting empirical walk is $c=(nhuf_0)^{-1/2}=\sqrt{G/(nf_0)}$. Its variance over $k$ cells lies between $km/H$ and $kH/m$ by [`SpikeGrid.empirical_mass`](../lean/GridCounts/ConeEmpiricalTrial.lean). For $M=\lfloor\kappa/u\rfloor$ the slope test has $A=\Lambda\sqrt u$, so $A\sqrt M\le\Lambda\sqrt\kappa$. [`sample_cutoff`](../lean/GridCounts/ConeSampleCutoff.lean) first chooses $\kappa$ and then a lower bound for $n/G$, giving at most $p_1/4$ for each term in the near-tie estimate. The estimate only covers interior minima, which is why the Brownian construction placed the tip there.

**2. The target and the buffers (Lean).** The deterministic result is [`ReferenceSpike.common_knot_intervals`](../lean/GridCounts/ConeLocal.lean). Work in the normalized coordinates above, with $I_0=[A,B]$. Require grid spacing at least $u>0$ and a site in $I_0$ within $\rho$ of every point of either buffer. The functions $f,q$ are continuous on $I_0$, differentiable in its interior, and their derivatives are within $10^{-27}$ of the same sign $\pm1$. The cumulative mass $M$ satisfies $\Delta Y=\Delta M-\int f$ on grid intervals in $I_0$. Let the normalized price $\pi$ be in $[-u/10^{13},10^{-26}]$. Minimize the sum over bins $[a,b]$ of
$$
  \int_a^b \left(\frac{M(b)-M(a)}{b-a}-q(z)\right)^2\,dz+\pi
$$
over increasing grid partitions of any size with fixed ends spanning $[-256,257]$. Require either that both ends lie in $I_0$, or that $[-256,257]$ lies in its middle half and every fitted bin meeting that half has length at most $(B-A)/4$. **On the reference event every such minimizer contains $t^*$ as an interior knot.** The event and its tip precede all choices of $q$, price and fit.

To see this, [restrict the fit](../lean/GridCounts/ConeLocal.lean) to knots bracketing both buffers. Under either interval condition they belong to $I_0$. Each segment is [optimal against paths of any length](../lean/GridCounts/ConePath.lean). [Extending both targets](../lean/GridCounts/ConeExtend.lean) at the reference slope preserves local costs. Write
$$
 D_q(z)=\int_0^z \{q(v)-f(v)-(q(0)-f(0))\}\,dv,\qquad W=Y-D_q .
$$
[Expanding the loss](../lean/GridCounts/ConeLoss.lean) gives the noise term $(\Delta W)^2/l$, integrated squared bias around the bin mean and price, up to a telescoping endpoint term. [`ReferenceSpike.targets`](../lean/GridCounts/ConeDrift.lean) bounds drift increments by $(1+|a|+|b|)|b-a|/10^{26}$. Thus $W$ has cone slope at least $300000$, tip height in $[10^{-5},1.01\cdot10^{-5}]$, absolute height at most $10^{-18}$ on both buffers and height at least five on the walls.

If a buffer has no knot, split at a site near its midpoint. Both lengths $l,m$ exceed 100. From this site the drifted increments over either distance $h$ have magnitude at most $64+2h+h^2/1000\le h^2/3$. The chord error is at most $lm/3$, whereas the target means differ by at least $2(l+m)/5$. The [split identity](../lean/GridCounts/ConeSplit.lean) gives a strict gain even with the price. Hence [both buffers contain knots](../lean/GridCounts/ConeBuffer.lean).

**3. The neighbours (Lean).** Between a knot in each buffer, [a competitor through the tip](../lean/GridCounts/ConeComparator.lean) costs at most $1/48+8\cdot10^{-10}$. Its short buffer steps have lengths in $[\rho,10\rho]$. Within $4\rho$ of the inner edge it goes directly to the tip. The possible subsidy on any segment is at most its length divided by $10^{13}$. Thus the [unpriced energy](../lean/GridCounts/ConeCheap.lean) of the minimizing segment is at most $1/48+10^{-9}$. The [integrated squared bias](../lean/GridCounts/ConeTarget.lean) of a bin of width $l$ lies between $(1-10^{-12})l^3/12$ and $(1+10^{-12})l^3/12$.

For any subpath of length $L$ and any real $v$, [summing a tangent bound](../lean/GridCounts/ConeEnergy.lean) gives
$$
 2v\,\Delta W \le \sum_{\rm bins}\frac{(\Delta W_{\rm bin})^2}{l_{\rm bin}}+v^2L .
$$
With $v=1/100$ from the first buffer knot this excludes a knot of height five or more. Every bin is shorter than $3/4$ by the bias bound. The fit must therefore visit $S$. The bins leading to its first knot and away from its last each have width at least $1/2-2\rho$ and cost at least $1/96-10^{-11}$. At most $2\cdot10^{-9}$ remains on either side.

Here is why a chain of short bins cannot hide a high neighbour. Every remaining bin is shorter than $1/200$. On the left, if the exterior neighbour has crossed zero, trace back to the last knot in the buffer. The entire intervening length is below $1/200+\rho$. The tangent bound with $v=1/2000$ now bounds the rise by less than $5\cdot10^{-6}$. On the right use $v=-1/2000$ toward the buffer. Consequently [both exterior heights](../lean/GridCounts/ConeNeighbours.lean) lie in $[-10^{-5},W(t^*)/2]$, regardless of the number of intervening knots.

**4. The last step (Lean).** Collapse all knots in $S$ to $t^*$. For one outer bin let $x,l$ be its old drifted increment and width and $z,m$ the new ones, with both increments taken **from the fixed neighbour**. Put $r=|c-t^*|$ for its moving endpoint $c$. The exact inequality is
$$
 \frac{x^2}{l}-\frac{z^2}{m}\ge 2\frac zm(x-z)-\left(\frac zm\right)^2(l-m),
$$
since the remainder is $(x-lz/m)^2/l$. Here $1/4\le m\le5/4$, $4.9\cdot10^{-6}\le z\le0.01$, $x-z\ge290000r$ and $l-m\le r$. The [noise saving](../lean/GridCounts/ConeReplace.lean) is at least $9r/4$. The squared bias increases by at most $2r$, since the target oscillates by at most $11/8$ over either width and one may keep the old mean when extending. [Both outer bins](../lean/GridCounts/ConeBridge.lean) therefore save at least $r/4$ each for their respective displacements.

Interior unpriced costs are nonnegative. Removing $k$ knots loses at most $ku/10^{13}$, bounded by $10^{-13}$ times the distance between the first and last old knots. The net saving is at least **one eighth of the sum of the two displacements**. [Optimality forces both displacements to vanish](../lean/GridCounts/ConeForce.lean). Strict increase then leaves exactly one central knot, at the tip.

**Rate (Lean).** The [local failures](../lean/GridCounts/ConeTrial.lean) are independent under Poisson sampling on disjoint trial regions. A common count record handles the transfer to the fixed sample. In a trial let $p_1$ bound its success probability from below, $\varepsilon$ bound the unconditional near-tie probability, and $q_1$ bound the chance that the coarse trial passes but a distant guard fails. Here and below a success lower bound means an upper bound on its complement. [`CentralGrid.finish`](../lean/GridCounts/ConeTrial.lean) converts the cone estimate to the reference event with slope test $A=\Lambda u/\mathrm{scale}$, where one step unit of $X$ is $\mathrm{scale}$ units of $Y$.

The following estimates are checked in Lean.

* For an outward walk on either side, assume independent measurable increments and $\log\mathbb E\exp(\pm t\Delta Z)\le Ct^2\Delta s$ with $0<t$, $Ct\le1/2$ and elapsed time $s$. The [two-sided crossing bound](../lean/GridCounts/ConeGuard.lean) for $|Z(s)-Z(0)|\ge B_1+s$ anywhere past $R$ is $2e^{-t(B_1+R/2)}$. The file verifies the moment condition for Gaussian and centred Poisson increments under the variance and jump bounds there. Start each walk at a grid site near the outer end of its buffer. If the walks cover the omitted sites at times $s\ge R$ no greater than their distances from the guard anchors, [`Trial.Tracks.bound`](../lean/GridCounts/ConeTracks.lean) gives $q_1=4e^{-t(31+R/2)}$. This uses the small buffer heights on the coarse event.
* For $r$ trials with independent truncated failures, the probability that no path has a reference spike is at most
$$
 \exp\{-r(p_1-\varepsilon)\}+r q_1 .
$$
The truncated failure is the union of coarse failure and a near tie. [`Trial.gaussian_miss` and `Trial.fixed_miss`](../lean/GridCounts/Cone.lean) use the respective walk laws and cone errors. The fixed-size bound has an extra constant factor. [Disjoint Poisson regions](../lean/GridCounts/ConeRegions.lean) give the required independence when finite counts there determine each local path. [Measurability of the joint failure](../lean/GridCounts/ConeTrial.lean) follows when the full trial paths on the grids are determined by the recorded counts. Thus [`local_sample_transfer`](../lean/GridCounts/ConeSample.lean) applies **once** to the whole failure on a window of mass at most $1/2$. No independence under the fixed-size law is required.
* With $p_1-\varepsilon>0$, $r\ge a\sqrt d$, $r\le b R$ and $R\ge c\sqrt d$ for fixed positive constants, [`Trial.sqrt_rate`](../lean/GridCounts/Cone.lean) absorbs the prefactor into a smaller exponent.

**Gaussian trials (Lean).** [`brownian_trial`](../lean/GridCounts/ConeBrownianTrial.lean) chooses $\kappa$ after fixing the probability of the central event. The [near-tie cost](../lean/GridCounts/ConeSampled.lean) is at most $D\Lambda\sqrt\kappa$. A [fixed modulus of continuity](../lean/GridCounts/ConeModulus.lean) on $[-256,257]$ retains at least half the central probability and gives a mesh threshold independent of the outer guard lengths. [`gaussian_block_failure`](../lean/GridCounts/ConeGaussianTrial.lean) therefore gives a success probability $p>0$ uniform over all sufficiently fine meshes, offsets and positive guard lengths. The local test also observes the two outer buffer endpoints. [These extra anchors](../lean/GridCounts/ConeTranslate.lean) never become available cuts.

For $d\ge513^2$ set $R=\sqrt d$. [Pack](../lean/GridCounts/ConePacking.lean) $\sqrt d/8\le r\le\sqrt d$ blocks of length $513+2R$ inside the test interval. The [truncated failures](../lean/GridCounts/ConeHits.lean) are independent even when two blocks share an endpoint. The [two omitted tails](../lean/GridCounts/ConeDistant.lean) cost at most $4e^{-(20+R/2)}$ per block. Thus the failure probability is at most
$$
 e^{-rp}+4r e^{-(20+R/2)}.
$$
[`gaussian_translated_rate`](../lean/GridCounts/ConeGaussianRate.lean) absorbs the prefactor and covers smaller $d$ by increasing $C$. Its constants are independent of the observation interval. [`wiener_common_knot`](../lean/GridCounts/ConeWiener.lean) gives the finite result with the prices of §1.

**The whole line (Lean).** Expand the observation interval to $[L-m,L+d+m]$. The failure events increase, so [continuity from below](../lean/GridCounts/ConeLineRate.lean) retains the same bound on their union. If every horizon succeeds, [one of the finitely many candidates recurs for arbitrarily large horizons](../lean/GridCounts/ConeLine.lean). It works for every finite fit. Bracketing the test interval by knots of an optimal set on the line shows that it contains that same site.

For each fixed sufficiently small mesh and offset, [existence holds almost surely for all bounded tilts at once](../lean/GridCounts/ConeExistence.lean). Apply the rate on both sides of $[-m,m]$ and let the test length tend to infinity, then intersect over integer $m$. This gives common knots arbitrarily far both ways. [Finite minimizers exist](../lean/GridCounts/ConeMinimizer.lean) since their costs are sums over subsets of a finite edge set. Take an [ultrafilter limit](../lean/GridCounts/ConeLimit.lean) of their knot sets on expanding intervals. The common knots persist, so the limit is unbounded both ways. On any bounded interval all membership decisions occur together in some finite minimizer, proving optimality between any two limiting knots.

[`wiener_line_unique`](../lean/GridCounts/ConeUnique.lean) fixes the tilt **before** the probability-one assertion. If two candidate paths starting at $s$ have different first knots $t<w$, fix the increments after $t$. The two costs are quadratics in the independent Gaussian increment $Y(t)-Y(s)$ with leading coefficients $1/(t-s)$ and $1/(w-s)$. A [tie has at most two roots](../lean/GridCounts/ConeNoTie.lean). There are [only countably many continuation costs](../lean/GridCounts/ConeFirst.lean) on the lattice. Almost surely every pair of finite optima with the same endpoints agrees at the first step and hence at every step. Two line optima then agree between common knots arbitrarily far apart.

**Sample application (Lean).** [`fixed_sample_rate`](../lean/GridCounts/ConeSampleRate.lean) gives the finite bound. Here is how its hypotheses are met.

1. At an origin $x_0$ choose $h$ from $nh^3\sigma^2=f(x_0)$. The derivative of $f$ is bounded, so the slope condition bounds $|\sigma|$ from above as well. Thus [`sample_units`](../lean/GridCounts/ConeSampleUnits.lean) gives $\ell/T\le h\le H_*/T$ for constants $0<\ell\le H_*$. For $D=d/H_*$ large, [`pack_sample_blocks`](../lean/GridCounts/ConeSamplePacking.lean) reserves space using the largest unit $H_*/T$. It places $\sqrt D/8\le r\le\sqrt D$ trials with guard radius $R=\sqrt D$. The actual units can only shrink their regions. This also leaves the required margin for the fixed comparison window.
2. [`SampleBlock.trial`](../lean/GridCounts/ConeSampleBlock.lean) observes every grid site in $I_0$. For the local test it needs only counts between points in the truncated region. [`Trial.independent_counts`](../lean/GridCounts/ConeRecords.lean) uses half-open intervals, so touching endpoints preserve independence. For the full event, [`Trial.common_record`](../lean/GridCounts/ConeRecords.lean) sorts the union of grid sites and origins into one count record. The mass of $I_0$ is eventually at most $1/2$ by [`sample_thresholds`](../lean/GridCounts/ConeSampleUnits.lean). [`fixed_blocks_miss`](../lean/GridCounts/ConeFixedBlocks.lean) now applies the rate estimate with $\varepsilon=p_1/2$ and $t=m/(2H)$. Increasing the leading constant covers bounded $d$.
3. Write $k=n/\sqrt{nhf(x_0)}$ and $\phi(z)=x_0+hz$. In local units the cumulative mass is $kP_n((0,\phi(z)])$ and the density and target are $khf(\phi(z))$ and $khq(\phi(z))$. [`observedMass_centred`](../lean/GridCounts/ConeSampleCentre.lean) verifies the increment identity. The [slopes](../lean/GridCounts/ConeSampleSlope.lean) are divided by $|\sigma|$ and the [physical fee](../lean/GridCounts/ConeSampleTransport.lean) is multiplied by $k^2h=n/f(x_0)$. [`sample_prices`](../lean/GridCounts/ConeSamplePrice.lean) puts all the resulting prices in the range of step 2. [`SampleBlock.forces`](../lean/GridCounts/ConeSampleKnot.lean) returns the same physical knot for every eligible fit. $\square$

**Lemma 2 (moments of counts, Paper) [P, given GP, section 4.1, step 1, and GL, Lemma 2, (7), (8)].** Let $\lambda^{4/5}\log\lambda=o(T)$. Let $I$ have natural length $S\ge1$ and $P(I)\le\frac12$.
* (i) *For fixed $M_0,\beta_0$ there is $\mathcal K$ with $\mathbb E\mathcal K^r\le C_r$ for all $r$, such that $\#(K\cap I)\le\mathcal KS\,w^{-1/2}$ for all minimizers $K$ on any interval that contains $I$, all targets with $|q'|\le M_0$ on $I$ and all prices $|\beta|\le\beta_0$. Among the dyadic cells of natural length $c_0Yw$, $Y=2^k\ge1$, at most $\mathcal KS\{(Yw)^{-1/2}Y^{1/8}+(\log\lambda)^2\}$ contain a knot in $I$.* The same holds for a Gaussian path with independent increments of the same variances.
* (ii) *Let $I$ be fixed, $\delta$ fixed, and $|f'|,|q'|\le3\delta$ on $I$. For large $n$ and price $0$, $\#(K\cap I)\le\mathcal K\,\delta^{8/15}\,|I|\,J$ with $\mathbb E\mathcal K^r\le C_r$, and $C_r$ depends on $\inf f$ and $\sup f$, not on $\delta$.*

*Proof of (i).* This is GP, section 4.1, with equal cells. All comparisons are between knots in $I$, so the rest of the fit does not matter.
*Energy and visited cells.* Step 1 there gives a curve $u^*$ that equals the path at the knots, with energy at most $C\sum(1+O_B^2)$, plus short runs. A price changes a comparison on a unit block by at most $C\beta_0\lambda p\to0$. GL, Lemma 2, and the leaf sum with fourth powers give the bound for visited cells. (In the Gaussian case let $\varepsilon\to0$ in GL, Lemma 2: move the curve at one contact in every second visited cell by the distance of the two paths, at an energy $o(1)$.)

**Adjacent bins (Lean).** Let $s_1,s_2$ be the chord slopes of the path on adjacent bins, $l=l_1+l_2$. Merging does not pay, so
$$|s_2-s_1|\le C\Bigl\{l+\Bigl(\frac{\beta_-\,p\,l}{l_1l_2}\Bigr)^{1/2}\Bigr\},\qquad\beta_-=\max(-\beta,0).\tag{3.1}$$
For continuous $f,q$ differentiable inside the interval with $|f'|\le E$, $|q'|\le D$, [`BestPath.adjacent_natural`](../lean/GridCounts/WindowAdjacentNatural.lean) gives coefficient $2D+E$ on $l$ and $1$ on the square root for the centred sample path. The price in integrated loss is $\beta p/n$. Both bins must be inside the interval of the derivative bounds. The [merge identity](../lean/GridCounts/WindowAdjacentMerge.lean) compares the two bins with their union.

**Transitions (Lean for the sample).** Work first with a Poisson sample of mean size $n$. Fix the first slope. For each candidate length $l_2$ the second increment must lie in an interval of length twice $l_2$ times the bound in (3.1). Its lattice has step $1/T$. When the mean count is at least $mT^2l_2$ with $m>0$, [`poisson_transition_bound`](../lean/GridCounts/WindowWeightPoisson.lean) bounds the probability by $C_m$ times the interval length plus one spacing, all divided by $\sqrt{l_2}$. We can use the widest test, at $\beta=-\beta_0$, for every eligible fit by [`ChainBins.allowed_of_fit`](../lean/GridCounts/WindowChainFit.lean).

For $\beta<0$ the plain sum over $l_2$ need not be bounded for small $l_1$. Use $\phi(l)=l^{-1/2}$. For $1/\lambda\le l_1\le\ell$, the [weighted sum](../lean/GridCounts/WindowWeight.lean) of the transition probabilities times $\phi(l_2)$ over $l_2\le\ell$ is at most
$$C\lambda\{\ell^2+w^{3/2}l_1^{-1/2}\ell\}+\frac{C\lambda}T(1+\log(\lambda\ell))\le C\Bigl\{\lambda\ell^{5/2}+\lambda w^{3/2}\ell+\frac\lambda T\sqrt\ell(1+\log(\lambda\ell))\Bigr\}\phi(l_1).$$
The $1$ covers the first term of the harmonic sum, including $\lambda\ell=1$. For $\ell=c_0Yw$, $Y\ge1$, the bound is $C\{c_0^{5/2}Y^{5/2}+c_0Y+o(1)Y\}\phi(l_1)$ uniformly in $Y$. Under the growth condition of Lemma 2, [`weighted_sample_eventually`](../lean/GridCounts/WindowWeightSample.lean) chooses one $0<c_0\le1$ giving at most $Y^{5/2}\phi(l_1)/16$, also for a row truncated at the window edge.

**Count tail (Lean).** Take the fixed sample of §1 with continuous density $f\ge m>0$ on $[0,1]$. Fix nonnegative $D,E,\beta_0$ and impose the growth condition of Lemma 2. For all sufficiently large $n$, take $I=[a,a+N/G]\subseteq[0,1]$ with $P(I)\le1/2$, $|f'|\le E$ in its interior and lattice $a+\mathbb Z/G$. Write $N=\lambda S$. For a fit let $V_r$ count distinct cells of natural width $c_0 2^rw$ visited by its knots in $I$, indexed by $\lfloor T(x-a)/(c_0 2^rw)\rfloor$. Include both endpoints of $I$ when they are knots.

For any integers $s,d\ge0$, [`sample_count_tail`](../lean/GridCounts/WindowCountTail.lean) gives a measurable exceptional set of probability at most
$$C N^{5/2}\exp\{2s\log 16-2d\}.$$
Off that set, whenever $c_0 2^Kw\ge S$ and $\sum_{r<K}V_r\le s$, there are at most $d+1$ knots in $I$. This holds simultaneously for all continuous targets on $I$ differentiable inside with $|q'|\le D$, all $|\beta|\le\beta_0$, all fitted intervals on this lattice and all minimizers.

To see this, label each adjacent pair by the least $k$ with both lengths at most $c_0 2^kw$. At scale $r<k$ charge the pair to the cell containing its left end and to the parity of its starting index. Pairs of the same parity have disjoint interiors. Hence [`BestPath.run_levels`](../lean/GridCounts/WindowVisits.lean) bounds the sum of the labels by $2\sum_{r<K}V_r$. More than $d+1$ knots give a run of $d+1$ bins with $d$ such pairs.

In a fixed chain the Poisson counts on successive bins are independent. The [weighted products](../lean/GridCounts/WindowChain.lean) telescope, costing $\sqrt N$ once. Summing first-bin counts costs at most one per interval, with at most $N^2$ intervals. The [local transfer](../lean/GridCounts/WindowChainTransferLocal.lean) costs a constant since $P(I)\le1/2$. Thus [`ChainBins.iid_chains`](../lean/GridCounts/WindowChainSample.lean) bounds the expected number of labelled chains, counting overlaps with multiplicity. The [grid states](../lean/GridCounts/WindowChainGridSample.lean) include all ordered pairs of sites and counts $0,\ldots,n$. The [run bound](../lean/GridCounts/WindowTail.lean) uses a union over these labels alone.

**Visits on a bounded interval (Lean).** Fix $R_0\ge1$, $D,E,\beta_0\ge0$ and a continuous density bounded between $m>0$ and $M$ on $[0,1]$. Take $I=[a,b]\subseteq[0,1]$ with $S=T(b-a)\le R_0$ and $f$ differentiable inside with $|f'|\le E$. Suppose $\lambda\ge1$, $MR_0/T\le1/2$, $0<u\le R_0$ and $nmu/T\ge2$. Count cells by $\lfloor T(x-a)/u\rfloor$. [`visit_physical`](../lean/GridCounts/VisitPhysical.lean) gives a measurable $V_u\ge0$ with
$$\mathbb E V_u^2\le C/u.$$
Almost surely it bounds the number of cells visited by knots in $I$, simultaneously for every grid offset, fitted interval, minimizer, target as in the count tail and $|\beta|\le\beta_0$. The constant depends only on $m,M,D,E,\beta_0,R_0$.

Here is how the proof handles arbitrarily short runs of knots.

1. Change time by the distribution function of $f$. The [transformed observations](../lean/GridCounts/VisitTransportAE.lean) give uniform jump times. In a dyadic block of probability at most $1/2$, split into $2^h$ cells of expected count at least one. [`visit_block`](../lean/GridCounts/VisitBlock.lean) bounds the number of cells touched by any finite contact set of a curve of energy $e$ by $(1+e)U\sqrt{2^h}$, with $\mathbb E U^4\le C$. A contact allows a discrepancy of one count. The [stopping rule](../lean/GridCounts/VisitStop.lean) leaves at most $1+2e$ stopped intervals per generation. The [local rare-cell bound](../lean/GridCounts/VisitRareBound.lean) controls contacts on these intervals.
2. Compare the run between the extreme knots in the block to one bin. By [`BestPath.visit_energy`](../lean/GridCounts/VisitEnergy.lean), the excess over the chord energy is at most $(2D^2+2E^2)R_0^3+2\beta_0 R_0$ in natural units. This includes negative prices. [Interpolate at the knots](../lean/GridCounts/VisitCurveContact.lean) to obtain a contact curve.
3. A span no larger than the final mesh visits at most two cells. Otherwise pick depth $j$ where the span is between half and all of a block width. It meets at most two blocks at this depth. The [endpoint fluctuation](../lean/GridCounts/VisitOscPair.lean) costs a factor $(41/40)^{2j}$ in the energy and the [simultaneous bound over subblocks](../lean/GridCounts/VisitSubblocks.lean) costs $(4/3)^j$. Their product is at most $2^{j/2}$, precisely the saving from having only $2^{h-j}$ cells in each block. [`VisitData.fit_block`](../lean/GridCounts/VisitFit.lean) combines the estimates. The density bounds convert the result back to the original time scale.

**Maximal count (Lean).** Under the growth conditions of Lemma 1 and Lemma 2, keep $f,D,E,\beta_0$ as above. For each closed interval $I\subseteq[0,1]$ of natural length $S$ with $|f'|\le E$ in its interior, and each lattice offset, let $Z_I$ be the [largest knot count](../lean/GridCounts/VisitCountMax.lean) in $I$ over the same fits, or zero for the empty family. [`sample_count_interval`](../lean/GridCounts/VisitLength.lean) proves, uniformly for all sufficiently large $n$,
$$\mathbb E Z_I^2\le C^2(1+S)^2\lambda^{2/5}.$$
This is a bound for each deterministic interval and offset. The maximum over fits is inside the expectation. The endpoints may lie between grid sites, and the estimate includes $I=[0,1]$.

For lattice endpoints and $0<S\le1$, take the first $K$ with $c_0 2^K w\ge S$. The [sum of visit bounds](../lean/GridCounts/VisitBudget.lean) has second moment at most $16C/(c_0 w)$. Integrating the [count tail](../lean/GridCounts/VisitCountMaxMoment.lean) adds a term of order $1+\log^2 N$, absorbed since $N\le\lambda$. This gives [`sample_count_second`](../lean/GridCounts/VisitCount.lean). For general $I$, [cover it](../lean/GridCounts/VisitInterval.lean) by at most $1+S$ closed intervals of natural length at most one. A piece with at most one grid site contributes at most one knot. Trim each other piece to its extreme grid sites. All pieces eventually have probability at most $1/2$. Apply Cauchy–Schwarz to the sum of their counts. [`linear_count_interval`](../lean/GridCounts/VisitExample.lean) checks $f(x)=1/2+x$, $G=\lfloor n^{2/3}\rfloor$ and $D=E=\beta_0=1$.

**Higher moments (Paper).** Take the least $K$ with $c_0 2^Kw\ge S$. Below unit width, sum the visited-cell estimate in (i) over the $O(1+\log\lambda)$ levels. For larger widths use $V_r\le 1+S/(c_0 2^rw)$, whose sum is $O(S)$ for $S\ge1$. This gives a level sum at most $C\mathcal K'Sw^{-1/2}$, so the count exceeds $CxSw^{-1/2}$ with probability at most $\Pr(\mathcal K'>x)+(\lambda S)^Ce^{-cxS\lambda^{1/5}}$ for $x\ge1$. The simultaneous estimate over scales with all moments and the Gaussian version remain on paper.

**Flat intervals (Lean).** Suppose $0<m\le f\le M$ on $[0,1]$, with $f$ a continuous probability density. Assume $\lambda\to\infty$, $n/G\to\infty$ and $\lambda^{4/5}\log\lambda=o(T)$. Fix $0<\delta\le1$. Take a closed interval $I\subseteq[0,1]$ on which $f$ is differentiable in the interior with $|f'|\le3\delta$. Use price zero and let $Z_I$ be the maximal knot count above with $D=3\delta$. For all sufficiently large $n$, whenever $T|I|\ge R_\delta=\delta^{-2/3}$, [`sample_flat_count`](../lean/GridCounts/FlatInterval.lean) gives
$$\mathbb E Z_I^2\le \big(C\delta^{8/15}|I|J\big)^2.$$
Here $C$ depends only on $m,M$. The threshold may depend on $\delta$ and the grid sequence. The estimate holds for each deterministic interval and lattice offset, including all ties and all eligible targets on the same data. [`sample_flat_fixed`](../lean/GridCounts/FlatFixed.lean) removes the length condition for a fixed interval of positive length. [`uniform_flat_count`](../lean/GridCounts/FlatExample.lean) checks the uniform law on $[0,1]$ with $G=\lfloor n^{2/3}\rfloor$ for every such $\delta$.

Why the exponent? Take $R_\delta$ natural units as one block. This keeps the energy term $36\delta^2R_\delta^3$ equal to $36$. At the same time, the number of grid spacings per block grows to $\lambda R_\delta$. The following two bounds use the same block length.

* [`ChainBins.runEvent_flat`](../lean/GridCounts/FlatChain.lean) divides lengths by $R_\delta$ and multiplies slopes by $\sqrt{R_\delta}$. Thus the adjacent-bin coefficient becomes $9\delta R_\delta\sqrt{R_\delta}=9$. The count labels and observations are unchanged. The [chain cutoff](../lean/GridCounts/WindowChainSample.lean) and the [conditioning constant](../lean/GridCounts/WindowChainTransferLocal.lean) are uniform in the law and the choice of units.
* The first width in the original units is $u=cR_\delta^{3/5}\lambda^{-2/5}$. The [second moment of the sum of visits](../lean/GridCounts/FlatBudget.lean) is at most $16H R_\delta/u$. This gives a [root mean square per block](../lean/GridCounts/FlatCount.lean) of order $(\lambda R_\delta)^{1/5}$.

At most $2T|I|/R_\delta$ blocks suffice. The [remaining factor](../lean/GridCounts/FlatScale.lean) is $R_\delta^{1/5}/R_\delta=\delta^{8/15}$.

**All moments in (ii) (Paper).** The [AI referee](../reviews/ratio-one-general-referee.md) checked the change of units with the slope bound on $f$ included. Use the unit of length $1/T_\delta$, $T_\delta=T\delta^{2/3}$, and the height $(nT_\delta)^{1/2}(P_n-P)$. Then a bin of length $l$ costs $(\Delta Y)^2/l$ plus at most $Cl^3$, and $Y$ has again variance $f$ per unit. This is the setting of (i) with a slope bound that does not depend on $\delta$, mesh $1/\lambda_\delta$, $\lambda_\delta=G/T_\delta=\lambda\delta^{-2/3}$, and height step $\delta^{1/3}/T$. For large $n$ its conditions hold. The bound is
$$\mathcal K\,|I|\,T_\delta\lambda_\delta^{1/5}=\mathcal K\,|I|\,T\lambda^{1/5}\delta^{2/3-2/15}=\mathcal K\,\delta^{8/15}|I|\,J .\qquad\square$$

**Corollary 3 (sample windows, Lean).** [`sample_pilot_windows`](../lean/GridCounts/MixPilot.lean) takes iid observations from a strictly positive $C^1$ density $f$ on $[0,1]$. Use the unshifted integer grid with $G$ cells, $\lambda\to\infty$, $n/G\to\infty$ and $\lambda^{4/5}\log\lambda=o(T)$. The pilot $g$ may use the same observations. Assume [`PilotSlopes`](../lean/GridCounts/MixPilot.lean). For some fixed $M\ge0$ and each $s,\epsilon>0$, outside a measurable event of probability tending to zero, $g$ is continuous on $[0,1]$, differentiable inside, $|g'|\le M$ there and $|g'-f'|\le\epsilon$ on $(s,1-s)$.

For each $0<\delta\le1$ there are $N$ and $C_\delta$ independent of $\zeta,R$. For every $\zeta,R,\eta>0$ and all sufficiently large $n$ there is a deterministic cover with $2N$ short gaps of length at most $3\zeta$ each and windows of one physical width $2R/T\le d\le2R/T+1/G$. For $q=f,g$ let $N_j^+(q)$ and $N_j^-(q)$ be the largest and smallest numbers of knots of minimizing fits on $W_j$ **constrained** to have knots at both ends. Outside one measurable event of probability at most $\eta$, simultaneously for both targets and all minimizing histogram partitions,
$$\sum_jN_j^-(q)-E\ \le\ m_q\ \le\ \sum_jN_j^+(q)+E,\qquad\mathbb E|E|\le\Bigl(\frac{C_\delta}R+C_\delta\zeta+C\delta^{8/15}\Bigr)J.$$
The same integrable $E$ works for all these fits. Its mean bound is unconditional and $C$ is independent of $\delta,\zeta,R$.

**Corollary 3 (Gaussian windows, Paper) [P].** The [AI referee](../reviews/ratio-one-general-referee.md) checked the paper argument. For the Gaussian lattice with slope $\sigma$, variance $f_0$ and price $\beta p$, the count of the constrained problem in a window has mean $2R\lambda\,\psi(\theta_\sigma,\beta_\sigma)+O(C_\delta w^{-1/2})$, with
$$\theta_\sigma=\frac{\sigma^2}{\lambda^3f_0},\qquad\beta_\sigma=\beta f_0^{-3/5}|\sigma|^{-4/5}.\tag{3.2}$$
**Two common knots (Lean).** Count both endpoints of a closed window. The constrained extrema are [attained](../lean/GridCounts/WindowCounts.lean) on any finite grid in the window. Let $K$ be global and $K'$ constrained. If they share $c<d$ in the window, both paths are optimal between $c$ and $d$. [`BestPath.replace_between`](../lean/GridCounts/WindowSplice.lean) puts the segment of $K$ into $K'$ there, preserving the exact cost and both endpoints. Comparing the result with the two extrema gives [`BestPath.window_sandwich`](../lean/GridCounts/WindowCounts.lean),
$$N_j^--\#(K'\cap W_j\setminus[c,d])\le\#(K\cap W_j)\le N_j^++\#(K\cap W_j\setminus[c,d]).$$
Tied paths may have different numbers of knots between $c$ and $d$.

**Mean boundary error (Lean).** For the fixed sample under Lemma 1 take a positive-length window with grid ends in $I_0$. Use the targets, prices and two fit alternatives of that lemma, with the window as test interval. Divide the window into closed cells of natural width one, clipping the last cell. In each cell take the largest knot count over all eligible fits, or zero for the empty family. [`cellMax_meas` and `cellMax_memLp`](../lean/GridCounts/WindowMaximum.lean) prove measurability and a finite second moment for every sample size. Write $Q_j$ for the largest root mean square among these cells.

For a cell $r$ whole cells from the nearer end, test intervals of natural length $r-1$ at both ends. Charge the cell maximum if either test fails, always charging for $r\le1$. [`cellMiss_bracket`](../lean/GridCounts/WindowMomentSample.lean) puts each uncharged cell between two common knots. Use the first and last shared knots for the splice. With fewer than two, charge the whole window. [`BestPath.window_charge`](../lean/GridCounts/WindowBoundary.lean) bounds both errors by the same sum of charges. Lemma 1 bounds the failure probability by $C_\delta e^{-c_\delta\sqrt r}$ after adjustment of constants. Cauchy–Schwarz and summation over $r$ give [`SampleRate.window`](../lean/GridCounts/WindowEstimate.lean), with mean charge at most $C_\delta Q_j$. The bound is uniform in window length. It uses no independence between the count and the tests.

**Sample sum (Lean).** Impose the sample hypotheses of Lemma 1 and $\lambda^{4/5}\log\lambda=o(T)$. Use ordered windows with disjoint interiors, grid ends and natural lengths at least $2R>0$, each in a reference interval as in Lemma 1. [`sample_window_rms`](../lean/GridCounts/VisitWindow.lean) gives $Q_j\le H\lambda^{1/5}$ uniformly, even without a lower bound on the magnitude of the reference slope. The common-knot estimate still requires $|\sigma|\ge\delta$.

Let $b$ be any nonnegative integrable function of the sample with $\mathbb E b\le D_0$. [`sample_windows`](../lean/GridCounts/VisitWindow.lean) gives a common error with $\mathbb E|E|\le K_\delta J/(2R)+D_0$ in the displayed comparison for the total number of fitted bins. The comparison holds simultaneously whenever the paths are eligible on every window and their uncovered knot counts are at most $b$. The error has this mean bound under the original sample law. [`BestPath.window_sum`](../lean/GridCounts/WindowSum.lean) allows one correction per window for shared endpoints and the conversion from knots to bins.

**Covering the gaps (Lean).** Cover the complement of the windows in $[0,1]$ by finitely many closed subintervals of natural lengths $S_i$. Require $q$ continuous on each of these intervals, differentiable inside with $|q'|\le D$. For eligible fits with all knots in $[0,1]$ and prices $|\beta|\le\beta_0$, [`sample_windows_cover`](../lean/GridCounts/VisitCover.lean) gives the comparison with
$$\mathbb E|E|\le\frac{K_\delta}{2R}J+C\lambda^{1/5}\sum_i(1+S_i).$$
The cover is fixed before observing the sample and may vary with $n$. [`sample_gap_count`](../lean/GridCounts/VisitGaps.lean) takes $b$ to be the sum of the maximal counts on these intervals. This controls short gaps. On a flat interval of fixed positive length, the second term can still be of order $J$.

**Flat and short gaps together (Lean).** At price zero, take $0<\delta\le1$ and use the sample and window assumptions above. In the gap cover allow a second family of ordered closed intervals with disjoint interiors, each of natural length at least $\delta^{-2/3}$. On each of these flat intervals require $f,q$ continuous, differentiable inside and $|f'|,|q'|\le3\delta$. Let the sum below run only over the first family, where $|q'|\le D$. Then [`sample_windows_flat`](../lean/GridCounts/FlatCover.lean) gives
$$\mathbb E|E|\le \left(\frac{K_\delta}{2R}+F\delta^{8/15}\right)J+C\lambda^{1/5}\sum_i(1+S_i).$$
For fixed $D$, both $C$ and $F$ are independent of $\delta$. The [flat gap estimate](../lean/GridCounts/FlatGaps.lean) adds the root mean squares from (ii) and uses that the physical lengths sum to at most one. It pays no extra factor for the number of flat intervals.

**Occupied bins (Lean).** [`sample_guarded_windows`](../lean/GridCounts/LongComparison.lean) gives the preceding error bound for the occupied-bin count $m_q$ itself. Take a strictly positive $C^1$ density on $[0,1]$, iid observations, $\lambda\to\infty$, $n/G\to\infty$, $\lambda^{4/5}\log\lambda=o(T)$, $M\ge0$, $0<\delta\le1$ and $\zeta>0$. Use a deterministic [`GuardedCover`](../lean/GridCounts/LongCover.lean) with the windows and two families of gaps above, subject to these conditions.

* Each window lies in the middle half of its reference interval $I_0$, which has natural length between $16\log n$ and $2(\log n)^2$ and lies in the trimmed steep set of §2. For some $|\sigma|\ge\delta$ require $|f'-\sigma|\le|\sigma|/(2\cdot10^{27})$ inside $I_0$.
* Each flat gap lies in $[\zeta,1-\zeta]$ and has $|f'|\le2\delta$ inside. The short gaps can lie anywhere in $[0,1]$.

For a sufficiently small fixed $\rho>0$ as in §2, one event of probability tending to one per grid offset works for every such cover. For each deterministic cover a single integrable error gives both bounds in Corollary 3 for all targets satisfying `LongPilot` and all their zero-price minimizing grid paths from $0$ to $1$. The mean bound above is unconditional, with $C,F$ independent of $\delta$. There is no assertion of a whole-interval path for offsets that omit an endpoint.

Indeed, [`NoLongBins.window_fit`](../lean/GridCounts/LongWindow.lean) gives the second fit alternative in Lemma 1. The pilot has the remaining half of the slope tolerance and $|q'|\le3\delta$ on flat gaps. [`sample_grid_occupied`](../lean/GridCounts/LongOccupied.lean) shows that every positive-length grid interval in $[0,1]$ contains data with high probability. Samples almost surely miss the lattice, so the conventions $(l,u]$ and $[l,u)$ agree. The [path partition](../lean/GridCounts/LongPathPartition.lean) then has [one occupied bin per edge](../lean/GridCounts/LongPath.lean).

**Constructing the windows (Lean).** Under the sample assumptions of Lemma 1, fix $R,\delta,\zeta>0$. For all sufficiently large $n$, [`sample_steep_tiles`](../lean/GridCounts/LongTiling.lean) chooses one physical width $2R/T\le d\le2R/T+1/G$ for every steep piece and grid offset. On $[l,r]$ the ordered windows lie inside $[l+2\zeta,r-2\zeta]$ and cover $[l+2\zeta+1/G,r-2\zeta-d]$. Each [reference interval](../lean/GridCounts/LongGuard.lean) has natural length $2(\log n)^2$. The margin $\zeta$ protects the reference interval and the second $\zeta$ protects the window. To tile the set $D$ of §2 use $\zeta/2$ in this construction.

If $f$ is steep on $[0,1]$ and $6\zeta\le1$, [`sample_steep_cover`](../lean/GridCounts/LongSteepCover.lean) supplies a nonempty window family and just two short gaps, with $\sum_i(1+S_i)=2+6\zeta T$. [`linear_guarded_cover`](../lean/GridCounts/LongSteepCover.lean) checks this for the example in §2 and every $0<\delta\le1$.

**Mixed cover and total gap charge (Lean).** [`sample_mixed_cover`](../lean/GridCounts/MixCover.lean) uses the $N$ pieces of §2. Each piece $[l,r]$ contributes two [end intervals](../lean/GridCounts/MixPieces.lean) of length at most $3\zeta$, clipped to the piece. On a steep piece, the grid spacing and $d$ are eventually at most $\zeta$, so the windows cover the part between the end intervals. On a flat piece of length at least $3\zeta$, keep $[l+\zeta,r-\zeta]$ as a flat gap. Its natural length is at least $\zeta T$, eventually above the required $\delta^{-2/3}$. On shorter flat pieces the ends suffice.

[Joining adjacent covers](../lean/GridCounts/MixBlock.lean) preserves the common window width and the order of the windows and flat gaps. The [total charge](../lean/GridCounts/MixChain.lean) for the short gaps satisfies
$$\sum_i(1+S_i)\le N(2+6\zeta T)\le8N\zeta T\qquad(\zeta T\ge1).$$
Thus the short gaps cost at most $8NC\zeta J$. [`GuardedCover.cost_le`](../lean/GridCounts/MixRate.lean) absorbs $8NC$ into $C_\delta$, leaving the coefficient of $\delta^{8/15}$ independent of $\delta$. [`sample_mixed_windows`](../lean/GridCounts/MixComparison.lean) gives the comparison for paths on the resulting cover.

**All histogram minimizers (Lean).** [`gridFit_iff_path`](../lean/GridCounts/MixFit.lean) passes in both directions between optimal paths and [`GridFit`](../lean/SharpRisk/FewBins.lean) partitions on the unshifted integer grid. It preserves [every bin](../lean/GridCounts/MixGridPath.lean) and [the integrated loss](../lean/GridCounts/MixLoss.lean) whenever the observations miss the grid. Apply the pilot assumption with $s=\epsilon=\rho$ from §2. Boundedness of $f'$ gives a fixed global bound on the slope of $g-f$. [`PilotSlopes.long`](../lean/GridCounts/MixPilot.lean) gives the required target condition. Allow probability $\eta/2$ each for failure of this condition and of the comparison. The oracle always qualifies, and the same error still works for both fits.

**Mixed example (Lean).** Take [the density](../lean/GridCounts/MixDensity.lean) $f(x)=2/3+x^2$, $G=\lfloor n^{2/3}\rfloor$, $\delta=1/2$ and $0<\zeta\le1/12$. The left half is flat and the right half steep. [`quadratic_cover`](../lean/GridCounts/MixExample.lean) retains one flat gap and at least one window. [`integer_grid_fit`](../lean/GridCounts/LongExample.lean) gives an optimal path for every positive integer grid size. For any sample-dependent coefficient $a_n$ with $|a_n|\le1$, [`tilted_windows`](../lean/GridCounts/MixPilotExample.lean) checks the joint comparison with $g_n(x)=f(x)+a_n(x-1/2)/(n+1)$. This example tests the hypotheses using a perturbation of the known density.

**Reflected pilot (Lean).** [`reflected_pilot_windows`](../lean/GridCounts/ReflectedPilot.lean) gives the sample conclusion of Corollary 3 directly under its density and grid conditions and the bandwidth conditions for uniform slopes in §1. On the same quadratic example with $b=n^{-1/5}$, [`quadratic_reflected_windows`](../lean/GridCounts/ReflectedExample.lean) verifies the comparison and [`quadratic_reflected_scaled`](../lean/GridCounts/ReflectedExample.lean) checks the scaled slope condition. Yet $f'(1)=2$ and $g_b'(1)=0$, so [`quadratic_reflected_not_global`](../lean/GridCounts/ReflectedExample.lean) rules out uniform slope consistency on the closed interval. The example checks the window comparison and slope condition only. The grid is larger than the ranges of Theorems 1 and 2.

**Gaussian comparison (Paper).** The analogous argument uses $K=K_{\theta,\beta}$. The AI referee read the earlier application. These revisions have not been reread. $\square$

## 4. Lemma 4: the pilot does not see the window

Write $\Pi_j$ for the [unordered point record](../lean/GridCounts/LocalRecord.lean) in $W_j$, with multiplicities. Fix $R>0$ and $0<\zeta'\le\zeta$. Allow any measurable windows within $R/T$ of their centers in $[\zeta',1-\zeta']$. For rounded windows increase the fixed $R$ to cover the rounding.

For a deterministic pilot use $S_j=g'(x_j)$. For the reflected Gaussian pilot from the same sample use
$$S_j=\frac1{nb^2}\sum_i\chi_j(X_i)\varphi'\left(\frac{x_j-X_i}b\right),$$
where $\varphi$ is the standard normal density. Choose a [smooth cutoff](../lean/GridCounts/LocalCutoff.lean) bounded in absolute value by one, equal to one up to distance $\zeta'/8$ from $x_j$ and zero from $\zeta'/4$ onwards. This cuts off the slope after differentiation.

**Cutoff error (Lean).** Under the bandwidth assumptions of §1, [`reflected_cutoff_error`](../lean/GridCounts/LocalReflected.lean) bounds $|g_b'(x_j)-S_j|$ by $n^{-10}$ for all large $n$, uniformly in the centers, cutoffs and samples in $[0,1]^n$. The [reflected images](../lean/GridCounts/LocalImages.lean) and the omitted part of the central image contribute at most [$1000b^{-2}\exp(-(\zeta'/8)^2/(8b^2))$](../lean/GridCounts/LocalImageTail.lean). Add this slope error to $\omega$.

**Lemma 4 (Lean).** Let $f$ be a continuous, strictly positive probability density on $[0,1]$. Uniformly over pairs with $|x_j-x_k|\ge\zeta'$, the law of $(\Pi_j,\Pi_k,S_j,S_k)$ is within $o(1)$ in total variation of the [ideal law](../lean/GridCounts/LocalMap.lean). There the records are independent Poisson samples of intensity $nf$ on their windows and independent of $(S_j,S_k)$, which keeps its joint law. See [`fixed_local_windows`](../lean/GridCounts/LocalFixed.lean) and [`gaussian_local_windows`](../lean/GridCounts/LocalLimit.lean). For the cutoff scores themselves it suffices that $b\to0^+$ and $Tb\to\infty$. The [quadratic example](../lean/GridCounts/LocalExample.lean) uses $b=n^{-1/5}$ and centers $1/3,2/3$.

*Proof.* Put $U=W_j\cup W_k$ and $a=P(U)$. For disjoint windows [`local_pair_tv`](../lean/GridCounts/LocalPairTV.lean) bounds the error for the records by $a$, even when $na^2$ grows. Indeed, conditional on the record in $U$, the outside Poisson count has mean $r=n(1-a)$. Its mass at any count, times $1-a$, is [at most](../lean/GridCounts/LocalAtom.lean) the mass of $\mathrm{Poisson}(n)$ at $n$. Conditioning on total count $n$ gives $(1-a)P_{\rm iid}(E)\le P_{\rm Pois}(E)$ for each record event $E$. [Apply this also to the complement](../lean/GridCounts/LocalTV.lean). This proves the deterministic case.

For the random slopes take $n$ large enough that $a\le1/2$ and $R/T<b/4<\zeta'/16$. Independently of $X$, draw iid $Z_i$ from $P$ conditioned on $U^c$. Keep $X_i$ inside $U$ and use $Z_i$ elsewhere. The [resulting sample](../lean/GridCounts/LocalSpliceLaw.lean) is iid from $P$ and keeps both records. Compare its unscaled score sums with the sums on the full $Z$ sample plus a fixed centering vector. The latter pair is independent of the records. Choose the vector so that the difference has mean zero. Each coordinate then has [mean absolute value](../lean/GridCounts/LocalShiftFill.lean) at most
$$L=\sqrt{na\{2(R/(Tb))^2+4Db\}},\qquad D=\max f,$$
by the [inside bound](../lean/GridCounts/LocalShiftGaussian.lean) and [outside second moment](../lean/GridCounts/LocalShiftMoment.lean).

The probability of sharing fewer than $n/2$ terms is at most $2a$ by the [mean inside count](../lean/GridCounts/LocalCostCount.lean). On the remaining event, condition on $X$ and the unused outside draws. The difference is then fixed and the shared terms are still iid.

On $[x_j+b/4,x_j+b/2]$ the first score [increases over a fixed range](../lean/GridCounts/LocalGaussianCurve.lean) with derivative at most $1/b$, and the other score vanishes. The same holds with the centers interchanged. For shifts of size at most a constant $d>0$ along either axis, the outside score and its translate [share mass $cb$](../lean/GridCounts/LocalGaussianSlide.lean). [Averaging the corresponding weights](../lean/GridCounts/LocalWeight.lean) over $k$ shared terms bounds the error of a single shift by $2/\sqrt{kcb}$. [Split larger shifts into steps](../lean/GridCounts/LocalCommon.lean). The total error in the comparison with the independent scores is at most $2a+2(2+2L/d)/\sqrt{ncb/2}$ in expectation. Use this bound [twice](../lean/GridCounts/LocalIdeal.lean), once for the joint law and once to restore the true slope marginal, then add $a$ for the records. The [finite bound](../lean/GridCounts/LocalGaussian.lean) [tends to zero](../lean/GridCounts/LocalErrorLimit.lean) since $a\le4DR/T$ and $L^2/(nb)=O_R((Tb)^{-3}+T^{-1})$. $\square$

**Gaussian approximation (Lean).** Let $f$ be an [absolutely continuous probability density with square-integrable derivative](../lean/H1Counts/Public.lean) on $[0,1]$. Write $P$ for its law and $F$ for its distribution function. For $n\ge1$, $0\le l\le r\le1$, put $W=[l,r)$ and $a=P(W)<1$. With $N$ the Poisson record of intensity $nf$ in $W$, set
$$Y(t)=\frac{N([l,t))-nP([l,t))}{T},\qquad l\le t\le r.$$
There are constants $C,K,c>0$ depending only on $f$. [`poisson_path_bound`](../lean/GridCounts/PathStrong.lean) couples the full record to a continuous centred Gaussian path $Z$ starting at zero at $l$, with [independent increments of variance $T P([s,t))$](../lean/GridCounts/PathIncrements.lean), such that
$$\Pr\left\{\sup_{l\le t\le r}|Y(t)-Z(t)|>\rho\right\}\le K n^{-c}+a,\qquad \rho=C\frac{\log n}{T}.$$

*Proof.* Apply the [empirical bridge approximation](../lean/Penalised/EmpiricalKMT.lean) to $n$ iid observations. [Subtract the value at $l$](../lean/GridCounts/PathEmpirical.lean) and divide by $T$. This at most doubles the uniform error before rescaling. The bridge increments are multiplied by $\sqrt n/T=\sqrt T$ and evaluated at times $F(t)$. On any countable grid the joint law of the sample record and these increments has failure probability at most $K n^{-c}$.

Keep a fraction $1-a$ of that joint law. The conditioning argument in Lemma 4 shows that the Poisson record law dominates the [retained record marginal](../lean/GridCounts/PathPoisson.lean). The [retained path marginal](../lean/GridCounts/PathBridge.lean) is dominated by the law of Brownian increments with the same clock and scale. Indeed, before scaling, the bridge endpoint increment has variance $a(1-a)$ and the Brownian increment has variance $a$. For $a>0$ the [normal density comparison](../lean/GridCounts/PathNormal.lean) gives $(1-a)\varphi_{a(1-a)}\le\varphi_a$, where the subscript denotes the variance. After subtracting the chord in probability time, the [residual path](../lean/GridCounts/PathBridgeResidual.lean) has the same law in both cases and is independent of the respective endpoint increment. At $a=0$ both increments vanish. [Complete the two marginals](../lean/GridCounts/PathCompletion.lean) by adding the normalized product of their remainders. This adds at most $a$ to the failure probability.

Take a dense sequence including $l$ and [recover the continuous path](../lean/GridCounts/PathWindow.lean) from its evaluations. For every finite point configuration the count at $t>l$ agrees with the count just to its left. Thus [the grid detects every strict violation](../lean/GridCounts/PathDenseBound.lean), including at $r$. $\square$

**Passing to the data (Lean).** Given the observations, draw $\tilde Y_j^\circ$ from the conditional law of $Z$ given the window record, using the observed $\Pi_j$ as input. [`local_path_transfer`](../lean/GridCounts/LocalDisintegration.lean) adds at most $a$ to the failure probability, for a total of $K n^{-c}+2a$. For fixed $R$, [`poisson_path_uniform`](../lean/GridCounts/PathStrong.lean) makes both bounds $o(1)$ uniformly over $r-l\le 2R/T$. This holds for one window at a time. The supremum within that window covers all grid sites at once.

For two separated windows draw the paths independently given the data. By [`idealGap.path_pair`](../lean/GridCounts/PathPair.lean), Lemma 4 holds with each record accompanied by its path. The ideal law is the product of the two Poisson–Gaussian joint laws and the true joint slope law.

> **(4.1) (Lean).** For a strictly positive $C^1$ probability density, $b\to0^+$ and $Tb\to\infty$, [`pilot_path_uniform`](../lean/GridCounts/PathPilot.lean) gives the following agreement. Fix $\zeta'>0$ and $R\ge0$. For $x_j\in[\zeta',1-\zeta']$ and $[l,r]\subset[0,1]\cap[x_j-R/T,x_j+R/T]$, couple $(\tilde Y_j^\circ,S_j)$ to an ideal pair $(\tilde Y_j',S_j')$ with disagreement probability $o(1)$ uniformly over these choices. The ideal pair has the product of the Gaussian path law and the true slope law. The same path kernel works for every deterministic slope and every admissible cutoff at $x_j$.

Apply [`singleGap.disintegrate`](../lean/GridCounts/LocalDisintegration.lean) to [`fixed_single_window`](../lean/GridCounts/LocalSingleFixed.lean) or [`gaussian_single_window`](../lean/GridCounts/LocalSingle.lean). The latter uses an empty second window. The [separation bound](../lean/GridCounts/LocalGaussian.lean) only needs half the stated margin, leaving room for the extra center even when the first is at $1/2$. The [quadratic example](../lean/GridCounts/PathExample.lean) takes $f(x)=2/3+x^2$, $x_j=1/3$ and $b=n^{-1/5}$.

## 5. Proof of the theorems

Fix a window $W=W_j$, $\sigma=f'(x_j)$, $f_0=f(x_j)$, $|\sigma|\ge\delta$. Three problems on $W$, all with knots at both ends:
* **A:** the sample, target $g$, price $0$. $N_A$ is the count of any minimizer, so everything below holds for $N_j^+$ and $N_j^-$.
* **B:** target $\bar g(x)=f_0+S_j(x-x_j)$, noise path $\tilde Y_j^\circ$, price $\beta p$, $|\beta|\le\beta_0$. At a physical location $t$ the drifted path in natural height units is $\tilde Y(t)=\tilde Y^\circ_j(t)+T^2\int_l^t(f-\bar g)$, with target slope $S_j$. The drift depends on $S_j$ only. The minimizer is unique almost surely, with count $N_B^\beta$.
* **D:** the Gaussian lattice with variance $f_0$, slope $\sigma$, price $\beta p$. Count $N_D^\beta$.

**Transfer of path moments (Lean).** For the coupling in §4 and $P(W)\le1/2$, every nonnegative measurable path functional $H$ satisfies
$$\mathbb E H(\tilde Y_j^\circ)\le 2\mathbb E H(\tilde Y_j').$$
Indeed [`StrongWindow.sample_path_dom`](../lean/GridCounts/PathDomination.lean) passes the record domination through the conditional kernel, and [`StrongWindow.sample_moment`](../lean/GridCounts/PathDomination.lean) integrates it.

**Count moments (Paper).** Lemma 2(i) holds for A, B, D. For B it holds for all slopes $S_j$ at once, with $\mathcal K$ a function of $\tilde Y_j^\circ$, so the transfer applies. For $g_b$ this needs $|g_b'|\le M_0$. By Bernstein's inequality on a mesh this fails with probability at most $n^Ce^{-cnb^3}\le n^{-K}$ for every $K$ and large $n$, as $nb^3/\log n\to\infty$. The counts are at most $2R\lambda\le n$, so this event adds $o(1)$ to every moment, in the true and in the ideal law. So $w^{1/2}N_A$, $w^{1/2}N_B^\beta$, $w^{1/2}N_D^\beta$ are bounded in $L^4$ by $C_R$.

**Step 1 (A and B differ by a small cost).** Put $u=\log(n)/T$. The comparison is for costs **without** the price, in units of $n$ times integrated squared error. Subtract a single constant, the same for all chains, from the difference of the two costs. On a minimizer of A or of B at price $\beta p$, the absolute value of the result is at most
$$\varepsilon_\beta=H\mathcal K\Bigl\{\omega+u\bigl(1+\lambda^{1/10}\mathbf 1_{\beta\ne0}\bigr)+\lambda^{6/5}u^2\Bigr\}.\tag{5.1}$$
Write $\varepsilon$ for the relevant bound below. Here $\omega$ bounds the slope difference between $g$ and $\bar g$ on the window, including the cutoff error.

**Reflected pilot (Lean).** [`reflected_window_cost`](../lean/GridCounts/CostReflected.lean) proves (5.1) for strictly positive $C^{1,1}$ probability densities, deterministic $b\asymp n^{-1/5}$ and $\lambda\to\infty$ with $G\le n^d$ eventually for some $d<7/11$. Fix $R,\zeta'>0$ and $\beta_0\ge0$. Take $x_j\in[\zeta',1-\zeta']$ and $l<r$ with $[l,r]\subseteq[\zeta',1-\zeta']\cap[x_j-R/T,x_j+R/T]$. Use the lattice of spacing $1/G$ with any fixed offset, and endpoints on that lattice. There are constants $A,H$ such that one may use
$$\omega=A\frac{\sqrt{\log n}}{T}+n^{-10}.$$
The sample factor $\mathcal K\ge1$ has uniformly bounded second moment. For each $\epsilon>0$, one sample size threshold works for all such windows and offsets. For each choice the [joint law](../lean/GridCounts/CostStatement.lean) gives (4.1) and an event of probability at least $1-\epsilon$. On this event (5.1) holds simultaneously for all admissible cutoffs, $|\beta|\le\beta_0$ and all minimizing chains, including ties. The [two fits](../lean/GridCounts/CostWindow.lean) may each use the price $\beta p$.

*Proof.* In physical coordinates the two cumulative paths are the empirical CDF and $F+\tilde Y_j^\circ/T^2$. Multiplying bin lengths and histogram heights by $T$ [multiplies cost by $n$](../lean/GridCounts/CostScale.lean). Use natural units from now on. The [path event](../lean/GridCounts/CostData.lean) gives a discrepancy at most $\rho=Cu$ up to a vertical shift. The [pilot event](../lean/GridCounts/CostSlope.lean) gives a common slope bound $D$ for the two targets and the stated bound on their slope difference. It costs at most $8/n$ in probability. The [joint path and slope law](../lean/GridCounts/CostAgreement.lean) is the one used in (4.1).

*Common constant and target.* [Subtract each path's chord and each target's value at the left endpoint](../lean/GridCounts/CostCenter.lean). The resulting change of loss depends only on the endpoints, path and target. The difference of the two changes gives the constant in (5.1). For a window of natural length $S$, a single bin now has height zero. Thus a minimizer with $k$ bins at signed price $v$ has [unpriced loss](../lean/GridCounts/CostCenterBound.lean) at most $D^2S^3+k\max(-v,0)$. The centred targets differ by at most $\eta=\omega S$. By $2|z|\le z^2+1$, [changing the target](../lean/GridCounts/CostTarget.lean) on that chain costs at most
$$\eta\{D^2S^3+k\max(-v,0)+S\}+S\eta^2.$$

*Path.* At the knots let $\delta_i$ be the difference of the centred paths. It [vanishes at the endpoints and is bounded by $2\rho$](../lean/GridCounts/CostClose.lean). Let $s_i$ be the fitted height on bin $i$ of the original minimizer minus the mean of the new target there. For bin lengths $l_i\ge1/\lambda$, [expansion](../lean/GridCounts/CostPath.lean) and [summation by parts](../lean/GridCounts/CostAbel.lean) give
$$\Bigl|\sum_i\Bigl\{2s_i(\delta_i-\delta_{i-1})+\frac{(\delta_i-\delta_{i-1})^2}{l_i}\Bigr\}\Bigr|\le4\rho\sum_i|s_{i+1}-s_i|+16\rho^2\lambda k.$$
By [summing (3.1)](../lean/GridCounts/CostVariation.lean) the variation is at most $6DS+k\sqrt{2\max(-v,0)\lambda}$. [Start from whichever problem the chain minimizes](../lean/GridCounts/CostCompare.lean). For $v=\beta p$, $|\beta|\le\beta_0+1$, $S\le2R$ and $\omega\le1$ this gives the [rate in braces](../lean/GridCounts/CostRate.lean), denoted $e_\beta$, times $H_0 K(k)$ with $K(k)=1+k/\lambda^{1/5}$.

*One sample factor for both fits.* Take [$\mathcal K=1+Z_W/\lambda^{1/5}$](../lean/GridCounts/CostVisit.lean), where $Z_W$ is the maximal sample knot count from Lemma 2 with slope bound $D$ and price bound $(\beta_0+1)p$. Its [second moment](../lean/GridCounts/CostVisitMoment.lean) is bounded uniformly. For a B minimizer with $k$ bins at $\beta p$, take an A minimizer with $j$ bins at $(\beta-1)p$. [Add the two optimality inequalities](../lean/GridCounts/CostPrice.lean). The common offset cancels, giving
$$p(k-j)\le H_0 e_1\{K(k)+K(j)\}.$$
Since $\lambda p=\lambda^{-1/5}$ and [eventually $H_0\lambda e_1\le1/2$](../lean/GridCounts/CostGrid.lean), [rearrangement](../lean/GridCounts/CostAbsorb.lean) gives $K(k)\le3K(j)\le3\mathcal K$. This proves (5.1) with $H=3H_0$. $\square$

**Scaled errors (Lean).** [`CostWindow.tight`](../lean/GridCounts/CostTight.lean) replaces $\mathcal K$ by a deterministic bound at any prescribed additional failure probability. Under the same hypotheses [`reflected_cost_two`](../lean/GridCounts/CostRanges.lean) makes the cost discrepancy times $\lambda$ tend to zero in probability, uniformly over the permitted prices. At price zero and $d<22/51$, [`reflected_cost_one`](../lean/GridCounts/CostRanges.lean) gives the stronger multiplier $\lambda^{17/5}$. The [examples](../lean/GridCounts/CostExample.lean) use $f(x)=2/3+x^2$, $b=n^{-1/5}$ and the integer grids of orders $n^{5/12}$ and $n^{3/5}$, with nonempty windows about $1/2$.

**General pilot conditions (Paper).** For the broader hypotheses of §1, apply the same deterministic comparison with the actual slope oscillation plus the cutoff error where applicable. The count bound of Lemma 2(i) gives the common factor in (5.1). The earlier AI referee read the paper argument. The higher moments of the counts, including on the exceptional events, remain part of that argument.

**Step 2. Comparing B and D on the finite grid**

**Gaussian laws (Lean).** In the ideal product law of (4.1), fix the slope $S_j'=s$. Write $x=x_j$ and let $W=[l,r]\subset[0,1]\cap[x-R/T,x+R/T]$, with $0<x<1$, $R\ge0$ and $T,\lambda>0$. Take [all grid sites](../lean/GridCounts/GaussGrid.lean) from $l$ to $r$ with spacing $1/(T\lambda)$, giving $k\le 2R\lambda$ cells. In physical coordinates the [drifted path](../lean/GridCounts/GaussPath.lean) is
$$Y_s(t)=\tilde Y_j'(t)+T^2\int_l^t\{f(u)-f(x)-s(u-x)\}\,du.$$
Let $U_s$ be the law of its $k+1$ grid values. The [reference law](../lean/GridCounts/GaussWindow.lean) $Q$ starts at zero with independent centered normal increments of variance $f(x)/\lambda$. Total variation here is the supremum over events of these **finite vectors**.

Let $f$ be a $C^{1,1}$ probability density on $[0,1]$, $f\ge m>0$, $|f'|\le D$ and $\operatorname{Lip}(f')\le L$. With $\sigma=f'(x)$, [`WindowGaussian.grid_tv`](../lean/GridCounts/GaussWindow.lean) gives
$$d_{\rm TV}(U_s,Q)\le
4\sqrt{R\lambda}\,\frac{DR}{mT}+
4\sqrt{\frac{R^3}{m}}\left(|s-\sigma|+\frac{LR}{T}\right).\tag{5.2}$$

*Proof.* The [independent increments](../lean/GridCounts/GaussLaw.lean) on physical cells $[a_i,b_i]$ have means $\mu_i$ given by the drift increments and variances $v_i=T\int_{a_i}^{b_i}f$. Write $v_\star=f(x)/\lambda$ for the reference variance. The [one-cell bounds](../lean/GridCounts/GaussCell.lean) are
$$\left|\frac{v_i-v_\star}{v_\star}\right|\le\frac{DR}{mT},\qquad
\frac{\mu_i^2}{v_\star}\le\frac{1}{\lambda}\frac{R^2}{m}
\left(|s-\sigma|+\frac{LR}{T}\right)^2.$$
The affinity of two densities is the integral of their geometric mean. For the two normals on cell $i$, [completing the square](../lean/GridCounts/GaussAffinityProduct.lean) gives an explicit affinity $A_i$. By [`normal_affinity_bound`](../lean/GridCounts/GaussAffinity.lean),
$$1-A_i\le\left(\frac{v_i-v_\star}{v_\star}\right)^2+\frac{\mu_i^2}{v_\star}.$$
Affinities multiply across independent cells. Thus [`normalProduct_tv`](../lean/GridCounts/GaussProductTV.lean) bounds the squared error in the probability of any event by eight times the sum of these bounds. [Sum over cells](../lean/GridCounts/GaussError.lean) and take the square root. Passing to partial sums preserves the bound.

**Rescaling (Lean).** If $\sigma\ne0$ and $|s/\sigma-1|\le1/2$, [rescaling](../lean/GridCounts/GaussWindow.lean) $Y_s$ by $|\sigma/s|$ adds at most $30\sqrt{k}\,|s/\sigma-1|$ to the right of (5.2). Apply (5.2) to the inverse image of the event, then [compare the scaled and unscaled centered lattice](../lean/GridCounts/GaussScale.lean). For nonzero $s,\sigma$, [changing the slope](../lean/GridCounts/GaussPrice.lean) from $s$ to $\sigma$ and the price from $\beta p$ to $(\sigma/s)^2\beta p$ on this scaled path multiplies every chain cost by $(\sigma/s)^2$. All minimizers are preserved.

**Uniform limits (Lean).** Take $T=n^{1/3}$, $\lambda=G/T\to\infty$, $n/G\to\infty$ and fix $R,\zeta'>0$. The grid term vanishes since [$\sqrt\lambda/T=\sqrt{G/n}$](../lean/GridCounts/GaussRate.lean). [Ordinary slope consistency](../lean/GridCounts/GaussLimit.lean) suffices for (5.2). For the reflected pilot and the general bandwidths of §1, [`reflected_plain_tv`](../lean/GridCounts/GaussPlain.lean) bounds the unscaled total variation by any fixed $\epsilon>0$ for all large $n$ outside a measurable set of probability at most $4/n$. This holds simultaneously for $x\in[\zeta',1-\zeta']$, every cutoff in §4, every window above and every grid event.

With $b\asymp n^{-1/5}$ and $G\le n^d$ eventually for $d\le2/3$, [`reflected_grid_tv`](../lean/GridCounts/GaussReflected.lean) uses the [grid-scaled cutoff estimate](../lean/GridCounts/GaussSlope.lean) to bound both errors by $\epsilon$ outside one set of probability at most $8/n$. For the rescaled comparison require $|\sigma|\ge\delta>0$ fixed. Then $|s/\sigma-1|\le1/4$ there. [The quadratic example](../lean/GridCounts/GaussExample.lean) takes $f(x)=2/3+x^2$, $G=\lfloor n^d\rfloor$, $1/3<d\le2/3$. At $x=1/2$ the [window with $2\lfloor\lambda\rfloor$ cells](../lean/GridCounts/GaussGridExample.lean) has an admissible cutoff, slope one and a Gaussian path law.

**Mean counts (Lean, conditional).** Take the smallest optimal bin count in a tie. It is [attained and measurable](../lean/GridCounts/GaussCount.lean). Counting knots including both endpoints adds one to each bin count and leaves the differences unchanged. Write $M_j^\beta(s)$ for the mean of $\sqrt w N_B^\beta$ under $U_s$ and use $Q$ for D. Fix $0<2h\le\beta_0$. Under the rescaled limit above, suppose the second moments of $\sqrt w N_B^{-h}$ under $U_s$ and $\sqrt w N_D^{-2h}$ under $Q$ are bounded by one constant $H>0$ independent of the window and grid on the good slope event. Then [the three comparisons in `ReflectedGridTV.means`](../lean/GridCounts/GaussMeans.lean) hold with probability tending to one, uniformly over eligible windows with at least one cell,
$$M_j^0(S_j)=\mathbb Ew^{1/2}N_D^0+o(1),\qquad M_j^{-h}(S_j)\le\mathbb Ew^{1/2}N_D^{-2h}+o(1),\qquad M_j^h(S_j)\ge\mathbb Ew^{1/2}N_D^{2h}-o(1).\tag{5.3}$$

[Counts decrease with price](../lean/GridCounts/GaussBins.lean), and $(\sigma/s)^2<2$. The second moments at the two negative prices therefore control all intermediate prices. For total variation error $\epsilon$, [truncate the normalized count](../lean/GridCounts/GaussMean.lean) at $M>0$. The [error in each comparison](../lean/GridCounts/GaussBracket.lean) is at most $M\epsilon+H/M$. Choose $M$ large, then $\epsilon$ small. Lean proves finiteness for each fixed grid. The **uniform** moment bounds remain **Paper**, as does the extension of (5.3) to the other pilots under the scaled slope hypothesis in Theorems 1 and 2. The earlier AI referee read the paper argument.

**Step 3a (near ties: Theorem 1) [P].** *Let the conditions of Theorem 1 hold. Then $\limsup_n\sup_j\mathbb Ew^{1/2}|N_A-N_B^0|=0$, uniformly over the minimizers of A.*
Let $\omega_n$ be deterministic with $\omega\le\omega_n$ with probability tending to one and $\lambda^{17/5}\omega_n\to0$. Put
$$\varepsilon_0=k_0C_R\Bigl\{\omega_n+\frac{\log n}T+\lambda^{6/5}\frac{(\log n)^2}{T^2}\Bigr\},\qquad\ell'=A_1w,\quad A_1\ge4c_0 .$$
**$\varepsilon_0$ is deterministic.** Then $\lambda^{17/5}\varepsilon_0\to0$. (The third term gives $\lambda^{23/5}(\log n)^2/T^2=(\lambda^{23/10}\log n/T)^2$, which is smaller.)

*(a) Knots next to long bins.* In one fit distinct bins longer than $\ell'$ have left ends more than $\ell'$ apart. So these lie in distinct dyadic cells of length in $[\ell'/4,\ell'/2]$. By Lemma 2(i) with $Y\asymp A_1/c_0\ge1$ the knots of $K_A$ or $K_B$ next to a bin of their own fit longer than $\ell'$ number at most $C_\delta\mathcal KR\,w^{-1/2}\{A_1^{-3/8}+w^{1/2}(\log\lambda)^2\}$.

*(b) The near tie at one site.* Let $\varepsilon\le\varepsilon_0$ and let $p_0\in K_A\triangle K_B$ have both bins in its own fit at most $\ell'$ long. Let $V$ be the least B-cost of a chain through $p_0$ whose two bins at $p_0$ are at most $\ell'$ long, and $V^\neg$ the least B-cost of a chain without $p_0$.
If $p_0\in K_A$, then $V^\neg={\rm cost}_B(K_B)\le V\le{\rm cost}_B(K_A)\le{\rm cost}_B(K_B)+2\varepsilon$. If $p_0\in K_B$, then $V={\rm cost}_B(K_B)\le V^\neg\le{\rm cost}_B(K_A)\le V+2\varepsilon$. So $|V-V^\neg|\le2\varepsilon_0$.
Let $\mathcal N$ be the number of $p_0$ in $W$ with $|V-V^\neg|\le2\varepsilon_0$. **It is a function of $(\tilde Y_j^\circ,S_j)$ only.** Neither $\varepsilon$ nor problem A enters.

*(c) The envelope.* Work with the ideal pair of (4.1). Condition on $S_j'$ and on the path at all grid points except $z=\tilde Y(p_0)$. A chain without $p_0$ does not use $z$, so $V^\neg$ is fixed. A chain through $p_0$ splits there, so
$$V(z)=\min_a\Bigl\{\alpha_a+\frac{(z-\tilde Y_a)^2}{l_a}\Bigr\}+\min_c\Bigl\{\gamma_c+\frac{(\tilde Y_c-z)^2}{l_c}\Bigr\},$$
where $a<p_0<c$ run through the grid points of $W$ within $\ell'$ of $p_0$, at distances $l_a,l_c$, and $\alpha_a,\gamma_c$ do not depend on $z$. Each minimum has at most $N=\lambda\ell'+1$ terms. Two of them cross at most twice, so it is a lower envelope with at most $2N-1$ pieces (Davenport and Schinzel, order two). So $V$ has at most $4N$ pieces, each a quadratic with leading coefficient at least $\frac2{\ell'}$. On one piece $\{|V-V^\neg|\le2\varepsilon_0\}$ has length at most $4(\varepsilon_0\ell')^{1/2}$. The conditional density of $z$ is at most $C\lambda^{1/2}$. Hence
$$\Pr\{|V-V^\neg|\le2\varepsilon_0\}\le C\lambda^{1/2}\cdot\lambda\ell'\cdot(\varepsilon_0\ell')^{1/2}.$$

*(d) Sum.* There are $2R\lambda$ sites, $\lambda\ell'=A_1\lambda^{3/5}$ and $\ell'^{1/2}=A_1^{1/2}\lambda^{-1/5}$. So for the ideal pair
$$\mathbb Ew^{1/2}\mathcal N'\le\lambda^{-1/5}\cdot2R\lambda\cdot C\lambda^{1/2}\cdot\lambda\ell'(\varepsilon_0\ell')^{1/2}=CRA_1^{3/2}\lambda^{17/10}\varepsilon_0^{1/2}\to0 .$$

*(e) From the ideal pair to the true one.* A mean does not pass through total variation, since $\mathcal N$ can be as large as $2R\lambda$. Let $\mathcal X$ be the event that the pairs in (4.1) differ, or step 1 fails, or $\varepsilon>\varepsilon_0$. Its probability is at most $\Pr(\mathcal K>k_0)+o(1)$. Outside $\mathcal X$, $|N_A-N_B^0|$ is at most $\mathcal N'$ plus the number in (a). On $\mathcal X$ use $w^{1/2}(N_A+N_B^0)$, which is bounded in $L^2$. Together
$$\mathbb Ew^{1/2}|N_A-N_B^0|\le C_\delta R\{A_1^{-3/8}+o(1)\}+CRA_1^{3/2}\lambda^{17/10}\varepsilon_0^{1/2}+C_R\{\Pr(\mathcal K>k_0)+o(1)\}^{1/2}.$$
Let $n\to\infty$, then $k_0\to\infty$, then $A_1\to\infty$, all with $R,\zeta,\delta$ fixed. The left side does not depend on $k_0,A_1$. $\square$

**Step 3b (a price absorbs the error, Lean).** For $0<h\le\beta_0$, [`StepWindow.sandwich`](../lean/GridCounts/CostSandwich.lean) gives, on the event of Step 1 with $\varepsilon=\varepsilon_h$,
$$N_B^h-\frac{2\varepsilon}{hp}\le N_A\le N_B^{-h}+\frac{2\varepsilon}{hp}.\tag{5.4}$$
Indeed ${\rm cost}_B(K_A)-hpN_A\ge{\rm cost}_B(K_B^{-h})-hpN_B^{-h}$, with costs without price, and ${\rm cost}_A(K_A)\le{\rm cost}_A(K_B^{-h})$. Add them, with two errors $\varepsilon$. The other side is the same. After multiplication by $w^{1/2}$ the [error](../lean/GridCounts/CostSandwich.lean) is $\frac{2\lambda\varepsilon}h$. For fixed $h$ the [scaled rate](../lean/GridCounts/CostLimits.lean) and second moment in Step 1 make it tend to zero in probability in the reflected case above. The general case under (1.2) is **Paper**. The third term gives $(\lambda^{11/10}\log n/T)^2$.

**Step 4 (law of large numbers) [P].** Let $\mathcal J$ be the number of windows and $X_j=w^{1/2}N_B^\beta$ in window $j$. $X_j$ depends on the cut of the kernel at $\frac{\zeta'}4$ in $S_j$. *For $\eta>0$ and every fixed $\zeta'\le\zeta$, $\limsup_n\Pr\bigl(\bigl|\frac1{\mathcal J}\sum_j\{X_j-M_j^\beta(S_j)\}\bigr|>\eta\bigr)\le C_{R,\delta}\zeta'/\eta^2$.*
Let $\chi_j$ be the bracket. It is bounded in $L^4$. In the ideal law of a pair, given $(S_j,S_k)$, $\chi_j$ and $\chi_k$ are independent with mean zero. So for $|x_j-x_k|\ge\zeta'$, $|\mathbb E\chi_j\chi_k|=o(1)$ by Lemma 4 and the inequality of Cauchy and Schwarz. The other pairs are a share at most $C\zeta'/|D|$. So the second moment of the average is at most $C_{R,\delta}\zeta'+o(1)$.
*The end.* $N_j^\pm$ and $\Sigma^\beta$ below do not depend on $\zeta'$. So in every statement about them we may let $\zeta'\to0$ after $n\to\infty$. "By step 4" is meant in this sense.
*Bad windows.* The windows in which step 1 fails or $\frac{\lambda\varepsilon}h>\eta'$ have an expected share $o(1)$, for each $\eta'>0$. By the $L^2$ bounds their counts add $o_P(\mathcal Jw^{-1/2})$.

**Conclusion.** $w^{-1/2}\mathcal J=\frac{|D|}{2R}J(1+o(1))$. Let $\Sigma^\beta=\frac{w^{1/2}}{\mathcal J}\sum_j\mathbb EN_D^\beta(j)$, a deterministic number that does not depend on the pilot. The oracle is the case $S_j=\sigma$, $\omega\le CR/T$.
*Theorem 1.* By steps 3a, 4 and (5.3), $\frac{w^{1/2}}{\mathcal J}\sum_jN_j^\pm(q)=\Sigma^0+o_P(1)$ for $q=f$ and for $q=g$, for both signs. By Corollary 3 $|m_g-m_f|\le o_P(J)+E_f+E_g$ for all minimizers at once, with $\mathbb E(|E_f|+|E_g|)\le (\frac{C_\delta}R+C_\delta\zeta+C\delta^{8/15})J$. Let $R\to\infty$, $\zeta\to0$, $\delta\to0$: $m_g-m_f=o_P(J)$. By GL, Theorem 2(a), $m_f\ge cJ$ with probability tending to one, as $f$ is not constant. $\square$
*Theorem 2.* By (5.4), step 4 and (5.3) both averages lie between $\Sigma^{2h}-o_P(1)$ and $\Sigma^{-2h}+o_P(1)$. By (3.2) and Corollary 3
$$\frac{\Sigma^{-2h}-\Sigma^{2h}}{2R}\le\sup_j\lambda^{4/5}\{\psi(\theta_\sigma,-\bar h)-\psi(\theta_\sigma,\bar h)\}+\frac{C_\delta}R,\qquad\bar h=2h\sup f^{-3/5}\,\delta^{-4/5}.$$
Here $\lambda^{4/5}=\theta_\sigma^{-4/15}(\sigma^2/f_0)^{4/15}$. So by (J) the first term tends to zero as $n\to\infty$ and then $h\to0$. The rest is as before. $\square$
*Theorem 3.* The slope condition is not needed. By (5.2) $M_j^{-h}(s)$ is, up to $o(1)$, the mean for the lattice with slope $s$, that is $2R\lambda^{4/5}\psi(\theta_s,-h_s)+O(C_\delta)$, with $h_s=hf_0^{-3/5}|s|^{-4/5}\le\bar h$. By monotonicity and (H), for $S_j-\sigma\to0$, it is at most $2R(\sigma^2/f_0)^{4/15}\{\nu_*(-\bar h)+o(1)\}+C_\delta$. (One fixed price $\bar h\le\beta_0$ is used, since (H) asks for continuity of $\nu_*$ at $0$ only.) The lower bound has $\nu_*(\bar h)$. So by (5.4), step 4 and Corollary 3, up to terms that vanish in the order of limits,
$$\nu_*(\bar h)\int_D\Bigl(\frac{f'^2}f\Bigr)^{4/15}\le\frac{m_q}J\le\nu_*(-\bar h)\int_D\Bigl(\frac{f'^2}f\Bigr)^{4/15}.$$
Let $h\to0$, then $R\to\infty$, $\zeta\to0$, $\delta\to0$. The flat intervals contribute at most $C\delta^{8/15}$ to the integral over $[0,1]$. $\square$

## 6. The normal density on the grid of the paper

NG = [normal-grid-count.md](normal-grid-count.md) (refereed, its repairs were not reread). The grid: the core $[-M_n,M_n]$, $M_n=\lceil2n^{1/12}\rceil$, has mesh $1/G$, $G=\lceil4n^{5/12}\rceil$, and $\pm M_n$ are knots. Outside there are fixed bins. So $\lambda\asymp n^{1/12}$ and $J=n^{4/15}G^{1/5}\asymp n^{7/20}$. $m_q$ is the number of occupied bins.

**Corollary 5 [P, given NG].** *Let $f$ be the standard normal density and $g_b$ the Gaussian kernel estimate from the same sample, with $b$ deterministic, $b\asymp n^{-1/5}$, or chosen by least squares cross-validation as in the paper. Then $m_g/m_f\to1$ in probability, for all minimizers at once. Under (H) both $m_f/J$ and $m_g/J$ tend to $c_*\int(x^2\varphi_0)^{4/15}dx$.*

*Proof.* Fix $M\ge2$ and split the core at $\pm M$. First $n\to\infty$, then $R,\zeta,\delta$ go to their limits, and $M\to\infty$ last. So constants for the middle may depend on $M$.

*The middle, $b$ deterministic.* On $[-M-1,M+1]$ $f$ is smooth, bounded below, and $f'$ has one zero. Sections 2 to 5 use the fit only through comparisons between knots, windows inside steep intervals and Lemma 2 on fixed intervals, so they apply to the part of the fit in $[-M,M]$ (take the steep intervals up to $\pm(M+1)$, only windows inside $[-M,M]$, and pieces with $P\le\frac12$; the windows cut by $\pm M$ cost $O_P(w^{-1/2})$ knots). For the growing core use a separate argument for a bin that crosses out of the steep interval. It contains a steep segment of fixed length at least $\zeta/2$. A constant there has $L^2$ error at least $c\delta\zeta^{3/2}$. Yet on the core $\|H_q-f\|\le\|H_{\rm cells}-f\|+2\|q-f\|\to0$ in probability, since $\|H_{\rm cells}-f\|\to0$ (the noise has mean square at most $G/n$) and $\|g_b-f\|\to0$. The conditions of Theorem 1 hold by (1.1), since $\lambda^{17/5}\log n/T\asymp n^{-1/20}\log n$. There is no reflection, and the slope error tends to zero on all of $[-M,M]$. So the numbers of knots of $K_f$ and $K_g$ in $[-M,M]$ differ by $o_P(J)$, for all minimizers at once. There all cells are occupied with probability tending to one.

*The tails.* First merge adjacent empty bins. This gives a minimizer with the same occupied bins. Treat the two half lines separately. Take the shells of NG, section 5, starting at $M$, and let $W$ consist of them out to the first with $n_U<n^{1/3}$, so $x\le C\sqrt{\log n}$ on $W$. There (B) of NG holds for $f$ and $g_b$. Beyond $W$ the observations number $O(n^{1/3})$ in mean, and they bound the occupied bins there. The proof of NG, Theorem 1, uses only comparisons between knots in $W$, so it applies to $W$ inside the global fit. With the $p_U$ of NG, section 5, the number of occupied bins beyond $\pm M$ is in mean at most
$$CJ\int_{|x|\ge M-1}\{(x^2+1)\varphi_0\}^{4/15}dx+CG^{1/5}b^{-4/5}\sqrt{\log n}+Cn^{1/3}(\log n)^{3/2}\ =\ \{\epsilon(M)+o(1)\}J,\qquad\epsilon(M)\to0\ (M\to\infty).$$
The second term is $J(nb^3)^{-4/15}\sqrt{\log n}=o(J)$. By NG, Proposition 5, and "Largest count" in section 5 there, ties add $o(J)$, so the bound holds for all minimizers. It holds for $q=f$ and $q=g_b$. Outside the core there is no observation with probability tending to one.

*Together.* $|m_g-m_f|\le o_P(J)+E$ with $\mathbb E|E|\le C\epsilon(M)J$. Let $n\to\infty$, then $M\to\infty$. By NG, Theorem 2, $m_f\ge cJ$ with probability tending to one. Under (H) use Theorem 3 in the middle.

*Cross-validation.* Let $M_b=\|\mathbb Eg_b-f\|^2+\frac1{nb}$. The appendix "The cross-validated pilot" of [histograms.tex](../note/histograms.tex) shows $M_{\hat b}\le9\min_bM_b+\frac Cn+288Z$ with $\mathbb EZ\le C\log(en)/n$. For the normal density $\|\mathbb Eg_b-f\|\ge c\,b^2$ for $b\le1$, and $\min_bM_b\le Cn^{-4/5}$. So $M_{\hat b}\le C'n^{-4/5}$, and hence $C''^{-1}\le\hat b\,n^{1/5}\le C''$, with probability tending to one, for a fixed $C''$. The menu $\{2^{-j/4}\}$ has a bounded number of elements in this range. What was proved holds uniformly in this range: otherwise a sequence of nearly worst $b_n$ would contradict the result for deterministic sequences. So it holds for all these elements at once. $\square$

**Numbers [N].** The ratio of the mean counts in NG, section 6, for $b=1.06n^{-1/5}$ is $1.07$ at $n=10^3$ to $10^5$, then $1.06$, $1.05$, $1.04$, $1.03$, $1.03$ at $n=10^6,\dots,10^{10}$.

## 7. What is open, and limits of the method

* **(J) and (H).** Section 8 has numbers.
* **From $n^{7/11}$ to $n^{3/4}$.** The method cannot reach $n^{3/4}$. In step 1 the bound $CR$ for $\sum|s_{i+1}-s_i|$ is sharp in order **[P]**: on the event $\mathcal A$ of Lemma 1 the fit goes from height near zero up to $t^*$ and back within bounded distance, so the sum is at least a constant. So $\varepsilon$ contains $\frac{\log n}T$, and $\lambda\varepsilon\to0$ forces $G\le n^{2/3-\epsilon}$ at best. The step from $\frac7{11}$ to $\frac23$ needs
> **Lemma X (missing).** For minimizers in a window at small prices of both signs $\sum_i\min(l_i,1)^{-1}\le C\lambda^{3/5}$, up to logarithms.

  I can prove $\lambda^{6/5}$ only. For negative prices I expect a factor $\log\lambda$ [H]. Beyond $n^{2/3}$ one must bound the *change of cost differences* between near-optimal chains, where a long bin that both use drops out. Not done.
* **More without hypothesis.** Step 3a sums over all $\lambda$ sites per natural unit. Only sites near the curve matter. This would give $\lambda^{12/5}\varepsilon\to0$, $G\le n^{17/36-\epsilon}$ [H]. The true number of near ties should be $\lambda^{7/5}\varepsilon$, which is harmless for $\lambda^{6/5}\varepsilon\to0$, $G\le n^{11/18-\epsilon}$ [H]. The difficulty is that the curve depends on $z$.
* **A random price [sketch].** Give both fits the same price $\beta p$, $\beta$ uniform on $[-\beta_0,\beta_0]$. Monotone counts have jumps at few prices: $\int(N^{\beta-h}-N^{\beta+h})d\beta\le2h\,\sup N$. So (5.4), with step 2 under its slope condition, should give ratio one under (1.2) without (J). This is a different estimator.
* **Other densities with $f\to0$.** Section 6 does the normal density. The same proof should work whenever NG, Theorem 1, gives a small count in the tail for both fits. Not written out.
* **Pilots with (S) of GP alone.** Their slope may depend on the inside of a window in any way, and Lemma 4 is not available. RO, Theorem 1, covers small errors. Open otherwise.

## 8. On (J) and (H)

**Numbers [N].** [Programs](../sim/ratio_one/run_lattice.sh), [output](../sim/ratio_one/results_lattice.txt). "Jump" is $\{\psi(\theta,-\beta)-\psi(\theta,\beta)\}/\psi(\theta,0)$, standard error in brackets. RO, section 2, has the limit problem.

| $\theta^{1/3}$ | jump, $\beta=0.05$ | $0.1$ | $0.2$ | $0.4$ |
|---|---|---|---|---|
| 0.1 | 0.077 (0.001) | 0.140 (0.001) | 0.250 (0.002) | 0.423 (0.002) |
| 0.03 | 0.075 (0.001) | 0.134 (0.001) | 0.234 (0.002) | 0.392 (0.003) |
| 0.01 | 0.068 (0.001) | 0.122 (0.002) | 0.207 (0.003) | 0.352 (0.004) |
| 0.003 | 0.057 (0.003) | 0.103 (0.004) | 0.185 (0.007) | 0.309 (0.009) |
| limit problem, length 256 | 0.064 | 0.109 | 0.182 | 0.293 |

The jumps shrink with $\beta$ and do not grow as $\theta\to0$. This supports (J). The scaled counts $\theta^{-4/15}\psi(\theta,0)$ are $0.948$, $0.950$, $0.931$, $0.934$ at $\theta^{1/3}=0.01$, $0.003$, $0.001$, $0.0003$. The heuristic formula $c_*=\kappa\nu(0)$ gives $0.73$ to $0.85$. This disagreement is not explained.

**A warning for proofs of (H) through the limit problem [P].** *Uniformity over all boundary data is false.* Take the problem of RO, section 2, on $0<\ell<L$ with price $0$, and let the chain start and end at any height $|z|\le A$ at no cost. Then the number of knots of the optimal chain tends to infinity almost surely as $A\to\infty$.
*Proof.* Let $b_M$ be the least $\sum(\Delta t)^3/12$ over partitions of $[0,\tau_L]$ into at most $M$ bins with ends in the closed range of the clock $\tau$. It is attained, and some bin has a point of the range inside. So $b_{M+1}<b_M$. As $A\to\infty$ there are chains whose times are as close as we like to those of an optimal partition for $b_{M+1}$ and whose heights are as close to each other as we like. Their cost is below $b_M$. A chain with fewer than $M$ knots costs at least $b_M$. $\square$
So one must restrict the data to those that occur and prove that most boxes have such data. It is better to prove (H) for the lattice directly: it is one stationary model at all scales from $w$ to one, and Lemma 1 stops any recursion at the top.

## 9. Weakest points

1. **Lemma 2.** For the higher moments and Gaussian counts the proof still relies on GP, section 4.1, step 1 (short runs), and extends GL (7), (8) to negative prices by a weight. Uniformity in $\delta$ is checked in Lean for the sample second moment in (ii).
2. **Step 3a(c).** $V^\neg$ does not depend on $z$, and $V$ splits at $p_0$.


## Where to resume

**Lean.** Lemma 1 is checked for the [fixed sample](../lean/GridCounts/ConeSampleLemma.lean) and the [Gaussian lattice](../lean/GridCounts/ConeTwoSided.lean). The long-bin bound, sample second moments of Lemma 2 and the [mixed cover](../lean/GridCounts/MixCover.lean) give the [sample comparison of Corollary 3 for the reflected pilot](../lean/GridCounts/ReflectedPilot.lean). Section 1 checks the [oscillation estimate](../lean/KernelSlope/Oscillation.lean) and [joint pilot conditions](../lean/KernelSlope/OscRates.lean) in both grid ranges. Section 4 checks Lemma 4, the cutoff error, the full-window strong approximation and (4.1). Section 5 checks the reflected cost comparison, the two scaled cost limits, the Gaussian law comparison (5.2) and the price inequalities. From the repository root run `lake build KernelSlope GridCounts` and then `lake env lean` on each of `oracle/lean/KernelSlopeCheck.lean`, `oracle/lean/GridConeCheck.lean`, `oracle/lean/GridCountsCheck.lean`, `oracle/lean/GridLocalCheck.lean`, [`oracle/lean/GridPathCheck.lean`](../lean/GridPathCheck.lean), [`oracle/lean/GridCostCheck.lean`](../lean/GridCostCheck.lean) and [`oracle/lean/GridGaussCheck.lean`](../lean/GridGaussCheck.lean).

**Lean, conditional.** To finish (5.3), prove the two [normalized second moment](../lean/GridCounts/GaussBinMoment.lean) bounds used by [`ReflectedGridTV.means`](../lean/GridCounts/GaussMeans.lean). Start with D on a finite centered lattice at price $-2hp$, then B with drift at $-hp$ in the ideal law conditional on the slope. Keep the bound independent of the mesh for fixed $R,\delta$. The [sample visit argument](../lean/GridCounts/VisitLength.lean) suggests how to bound counts. The [finite-grid integrability proof](../lean/GridCounts/GaussBins.lean) alone grows with the number of sites. The earlier AI referee read the paper argument. No human has read this.
