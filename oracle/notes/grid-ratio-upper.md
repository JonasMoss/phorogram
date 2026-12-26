# Ratio one on approach to the quadratic grid

**Reviewed paper argument.** Conditional on the crossing estimates and
Brownian local limit of [MC](mean-constant.md), the block construction of
[BL](borel-law.md) and [GP](grid-phase.md), the upper bound of
[RF](renewal-fifth.md), and the new [subdivision estimate](grid-subdivisions.md).
Two independent AI reviewers checked the deductions in the
[phase report](../reviews/grid-ratio-upper-referee.md) and the
[subdivision report](../reviews/grid-subdivisions-referee.md).
The joint limit remains unformalized.

**Claim.** Fix $f(x)=1+s(x-1/2)$, $0<s<2$. For deterministic $G$ put
$h=(n^2/G)^{1/5}$, $T=n^{1/3}$, $J=T^2/h$. If
$$
 h\to\infty,\qquad h^{5/2}\log^2(2+h)=o(\log n),
 \qquad\text{then}\qquad m_G^+/m_G^-\to_P1.               \tag{1}
$$
In particular this includes $n^2/(\log n)^{2-\epsilon}\le G=o(n^2)$ for
each fixed $0<\epsilon<2$. The grid $G=2n^2$ in [quadratic ties](grid-ties.md)
is outside this range.

The main issue is that two optimal curves can see different lists of
returns. We compare their visible counts to weighted crossing counts with
**the same deterministic weights**. The weights may change with $n$.
Comparing the two curves at the same random place avoids needing a rate
in an unweighted weak limit, or a limit of $q_{\rm lin}(z)/z^{1/5}$.

## 1. The crossing comparison

Use $y=nF(x)$, $t=y/T^2$ and deterministic roots of equal length comparable
to one in $t$ as in MC §3. For each selected optimum $H$ let $C_I(H)$
count its downcrossings on root $I$ as in GP §5. For **any** uniformly
bounded deterministic marks $w_I$, and any two selected optima $H_1,H_2$
of the same sample,
$$
 T^{-2}\sum_I w_I[C_I(H_1)-C_I(H_2)]\to_P0.                \tag{2}
$$

Downcrossings and upcrossings differ by $O(1)$ per root by alternation.
In MC Theorem 2 the error is summed in absolute value over leaves of
these roots. Hence for each fit and fixed smoothing width $a$, replacing
the normalized sum by
$T^{-1}\int_0^T w_{I(t)}\rho_a(X(t))\,dt$ costs $O(a^{1/14})$ in
limsup mean, with $X$ the rescaled empirical minus fitted process of MC.
For the difference, bound by the supremum of the marks times the expected
absolute difference of the two smoothed values at one independent uniform
place. This tends to zero. Indeed MC Proposition 6 gives joint tightness
by marginal tightness. In every joint limit the driving Brownian path and
location are shared, and each fitted curve is the same measurable function
of that pair by MC Theorem 3. The kernel is bounded continuous at fixed
$a$. Let $a$ decrease to zero.

We also use a quantitative deletion bound. In any $r$ deterministic roots
the total downcrossings are $O_P(T^2(r/T)^{1/4}+T^{3/2}+T)$.
To see it use MC Theorem 2's leaf proof. At depth $j$, the fourth moment
sum of the unit envelopes on those candidates is $O(r2^j)$, at most
$O_P(T)$ leaves are selected by the energy bound, and the scale factor
is $O(T2^{-j/2})$. Hölder and geometric summation give the first term.
The high-energy terminal leaves and alternation give the other terms.
This works for a different deterministic set at every $n$.

## 2. Resolution and word sizes

Set $M=\lfloor n^{1/1000}\rfloor$, $b=\lceil M^{40}\rceil$, $\rho=1/b$.
All powers below refer to $M$. In particular $h=M^{o(1)}$. Freeze
$z=s/(h^5 f(x_I)^3)$ at a deterministic interior point of each root,
chosen with $z$ irrational. Discard roots whose resolution interval comes
within $M^{-1/20}$ of any rational of denominator at most $M^{1/100}$.
There are $O(M^{2/100})$ relevant rationals. The derivative in $x$ of
the resolution has magnitude comparable to $h^{-5}$, and $f$ is bounded
above and below. The discarded proportion is
$O(M^{2/100}(h^5 M^{-1/20}+1/T))$, so §1 charges $o_P(J)$ crossings.

Use iid Borel gaps and cycles as in GP §1, with forcing threshold
$D=\lceil C_f h^5\rceil$, $C_f$ large enough that $D>1/z$ everywhere
and the physical forcing argument of GP §7 applies for heights up to
$2\sup f$. The chance $p$ of a forcing gap is comparable to $h^{-5/2}$.
A cycle is a short word followed by a forcing gap. Its size counts gaps.
For a phase $V$ at its start its reward is one plus the **reduced** count
of the free short word after the GP secondary comparisons. Its mean reward
at uniform phase divided by mean size is $q_{\rm lin}(z)$, unchanged by
raising the forcing threshold. Indeed the intervening forced edges split
the free problem, and conditional on the gaps every translated phase is
uniform. The fixed-$z$ free limit in GP also gives this identity directly.

Keep types of cycles with short word length at most
$L=\lceil C'_f h^{5/2}\log(2+h)\rceil$, with $C'_f$ sufficiently large.
The expected size contributed by longer cycles divided by mean size is
$O(h^{-10})$ by the geometric tail. There are
$\exp(O(L\log(2+h)))=M^{o(1)}$ retained types, since the final forcing
gap contributes just one to the reward, regardless of its length.
The short rank span of a retained type is at most $LD$, a polynomial in $h$.

## 3. Uniform averaging on a word of $M$ gaps

The following assertions hold except on an event of probability $o(1/h)$
for a fresh word at each retained root resolution. More precisely the
supremum over those $z$ of the failure probability at $z$ is $o(1/h)$.
For a given $z$ the event works simultaneously for every initial phase
$U$. Section 5 assigns one deterministic $z$ to each root before sampling.

* The rank span is at most $M^3$, by truncation and the Borel tail.
  The middle half in gap index has a gap at least $M^{3/2}$, except with probability
  $\exp(-c M^{1/4})$. All cycle sizes meeting the word, counting also
  the unfinished cycle in the infinite continuation, are at most
  $O_f(h^{5/2}\log M)$ except with probability $O(M^{-2})$.
* For every initial phase $U$, the sum of free rewards of complete
  cycles is $M q_{\rm lin}(z)+o(M/h)$. Deleting the initial short run
  or the incomplete end costs $M^{o(1)}$. At most $o(M/h)$ gaps are
  in long types or in retained types at phases within $M^{-1/10}$ of
  a free tie of distinct totals.

Here and below the little-oh bounds on the good event are deterministic
and uniform. We detail the second assertion. Let $S_j$ be the starting
rank of cycle $j$. For a retained type $w$ of probability $p_w$, uniformly
over prefixes $N\le M$ and all circle intervals $I$ we have
$$
 \#\{j\le N:w_j=w,\ -zS_j\bmod1\in I\}
 =N p_w |I|+O(M^{.995}) .                                 \tag{3}
$$
For $1\le k\le M^{.01}$ the characteristic multiplier $r_k$ of a cycle
length at frequency $kz$ satisfies
$1-|r_k|\ge M^{-.1-o(1)}$. Indeed the consecutive lengths $D+1,D+2$
each have probability at least $cD^{-3/2}$, and
$\|kz\|_{\mathbb Z}\ge M^{-.05}$. Expand $1-|r_k|^2$ using two independent
copies. The unmarked Fourier sum thus has second moment at most
$C M^{1.1+o(1)}$ by the geometric series. Subtracting $p_w$ from the
type indicator adds a martingale difference sum with second moment at
most $M$, also for frequency zero. Check the sums at prefix lengths on
a mesh of $\lceil M^{.9}\rceil$ with tolerance $M^{.9}$. Chebyshev and
a union over types, frequencies and prefixes cost $M^{-.59+o(1)}$.
Interpolation by bounded increments and the Erdős–Turán inequality give
(3), including all translations by $U$.

The number of completed cycles is $Mp+O(M^{.9})$ by the binomial bound
on the number of forcing gaps. Apply (3) with the whole circle and sum
cycle sizes to bound the gaps lost to long types by
$O(Mh^{-10}+M^{.995+o(1)})$. On a retained type the freely rounded
candidate list on $[0,1]$ has size $M^{o(1)}$ (each increment is polynomial
in $h$ and there are at most $L$ edges). Relative primary costs are affine
in $V$ with slope minus twice the difference of totals. Thus at most
$M^{o(1)}$ breakpoints suffice, including all relevant intersections
between distinct totals. Include the circle seam, and allow all increments
attainable by nearest rounding anywhere in $[0,1]$. The reduced reward
is constant between these points. Applying (3) to each interval proves
the averaging assertion and the exceptional-phase bound. Mark the
neighborhoods of all these intersections, including any within
$M^{-.1}$ of the interval from outside. In particular the estimates allow
$U$ to be chosen after seeing the entire word.

## 4. Physical comparison with prescribed ends

In a clean word of GP §§6–7 trim to the left endpoint of its first forcing
gap and the right endpoint of its last. These are knots of the actual
fit. The preceding probability estimates allow this trimming with loss
$M^{o(1)}$. Use rank origin at the trimmed start, rank span $K\le M^3$,
physical width $W$ cells, $B=\lfloor W/K\rfloor$ and $A=W-BK$.

The estimates of [renewal transfer §3](renewal-transfer.md) apply with
the following errors. The $y$ span is $K+O(\rho)$, density variation
within the root is $O(1/T)$, and
$$
 B\asymp n/h^5,\quad z_B=nsB^3/G^2,\quad
 |z_B-z|=O(\rho/K+1/T+h^5/n).
$$
The exact and primary optimizers have $\sum|m|\le C K^2$ by comparison
with the single edge and Cauchy–Schwarz as in that note. Any path with
this bound and the required total is feasible: its knots deviate from
interpolation by $O(K^2)$ cells, hence $O(K^2(h^5+1)/n)=o(\rho)$ in
$y$ including curvature. The clean windows have margin $5\rho$ and the
interpolated times differ by at most $2\rho$ from the nominal ones.
On this list GP (2) differs from the primary objective at $z$ by at most
$$
 C(K^6/B+K^3|z_B-z|)=o(M^{-10}).
$$

Choose $U=A/K+zK/2$. The ideal increments sum to $A$ on every path.
Correct the freely rounded path on its largest gap as in GP §2. That
gap is forced and of length at least $M^{3/2}$. The cost excess over
the free minimum, evaluated on the physical solution in primary units, is at most
$O(M^{1/2})$ including the approximation error. All forcing gaps in
the trimmed path are actual edges by the clean split test. Thus the
primary excess is a sum of nonnegative excesses on the short runs and
the forcing edges. The discarded initial run merely translates the initial
phase for (3), which is uniform over all choices of that phase.

Away from the excluded phases on retained types, any wrong total for
a short run costs at least $M^{-.1}$ above the free minimum. Indeed for
each fixed partition its minimum rounds every increment. A non-nearest
increment costs at least the gap to switching one nearest choice to the
opposite adjacent integer. Include both such one-step alternatives
in the finite list of §3 and exclude their distinct-total intersections
as well. If the freely rounded total on that partition is wrong, the
two affine scores have slope difference at least two in absolute value.
If it is correct, a wrong total requires a non-nearest increment and the
same estimate applies to the one-step comparison. Rounding ties are
included among the exclusions. Consequently at most $O(M^{.6})$ such
runs have a wrong total, costing $M^{.6+o(1)}$ gaps.

### Why exact secondary comparisons are valid on the short runs

For a correct total translate by $c=\lfloor U-zS\rfloor$, with $S$ the
local starting rank relative to the trimmed origin. Replace $m$ by
$m-ck$ and $B$ by $B'=B+c$. This is an exact change of variables at
fixed ends, with $|c|=O(M^3)$, $|z_{B'}-z|=O(M^{-40})$.
The new phase lies in $[0,1)$ and the prescribed translated total is
polynomial in $h$ by free rounding. At this total the primary and
physical minimizers have increments polynomial in $h$, by the same
one-edge comparison on the short run. The one-edge competitor is
feasible since the ends are knots. Any bounded replacement at this
total is feasible by the preceding interpolation argument, increasing
the constant in the full-word bound if needed.

For two such paths the primary difference at fixed total is $a+zb$
with $b$ integer and $a$ rational of denominator at most
$\exp(O(L\log(2+h)))=M^{o(1)}$. Both coefficients have absolute value
at most polynomial in $h$. If $b\ne0$, $-a/b$ is a rational of denominator
at most $M^{.01}$ eventually. Hence a nonzero primary difference has
absolute value at least $M^{-.05}$ for large $n$, also when $b=0$.
The physical approximation preserves its sign.

If $a=b=0$, the exact difference is
$$
 \Delta\sum \frac{m^2 B'}{kB'+m}
$$
in translated coordinates. Clearing at most $2L$ positive linear
denominators gives an integer polynomial in $B'$ with every coefficient
bounded by $\exp(O(L\log(2+h)))=M^{o(1)}$, by multiplying coefficient
one-norms. If nonzero its leading coefficient determines the sign at
$B'\asymp n/h^5$, exactly the GP secondary comparison at infinity.
If zero the surviving paths have the same height runs by the moment
argument of [quadratic ties](grid-ties.md). Thus **every** physical
optimum, after collapsing equal heights, has the free reduced reward
on this run, up to boundary cuts. Across an internal forcing boundary
an equal-height merge would erase a forced return, impossible by the
strict split test. The only boundary allowance is at most two per
trimmed word. This proves that each passing word contributes
$M q_{\rm lin}(z)+o(M/h)$ visible bins uniformly over the prescribed ends.

## 5. Sampling the words and finishing

For completeness we spell out the error budget in the sampling argument.
Use the GP §6 construction separately for each selected optimal fit,
after collapsing equal heights. Divide each root into blocks of length
comparable to $b$ in $y$, merging a short remainder. Use tolerance and
level mesh $\rho$. With energy bounded by $O_P(T)$, the estimates of
BL §§5–6 and [renewal transfer §2](renewal-transfer.md) give

* $O_P(Tb^4)$ crossings in blocks of oscillation above $\rho$ (there
  are $O_P(Tb^3)$ such blocks and at most $O(b)$ observations per block
  with high probability),
* $N_{\rm act}=O_P(1+T^2\sqrt{\log n/b})$ active good blocks,
* $O_P(M N_{\rm act}\log n)$ gaps lost to incomplete words and dirty
  indices, including discrepancies between the nominal return list
  and the actual crossings,
* $O_P(MT)$ additional gaps lost to words touching a crossing in or at
  a bin higher than $2\sup f$, by the loss bound in GP §7.

All three loss terms are $o_P(J)$. A dirty index spoils every word
whose closed rank span contains it, whether or not it is a nominal
return. At the chosen level the nominal times are the rank integers
minus that level. As in GP §6, Poisson counts in windows of radius
$5\rho$ around those times have bounded total mean per deterministic
block and level. The $O(\log n)$ bound holds simultaneously.

At each deterministic block and level, take disjoint words of $M$ gaps
starting at the first nominal return. For this fixed root resolution the
test of §3 is a single event of the word (use only the observed part of
the unfinished cycle, or require a bound on its observed length).
The complete-cycle assertions and the trimmed conclusion depend only on
the word. They hold with the stated probability by extension with iid
gaps. Prefix Hoeffding after the first return, union over polynomially
many blocks, levels and prefix lengths, then conditioning on total $n$,
gives at most
$$
 o(1/h)\,O_P(T^2)+
 O_P\left(M\sqrt{N_{\rm act}\log n\,(T^2+N_{\rm act})}\right)=o_P(J)
$$
gaps in failing words. Here the sum of nominal return counts on active
blocks is $O_P(T^2)$ by the crossing bound plus the dirty-index errors.
There is no conditioning on the chosen level or on the number of returns
before block exit. Extra extensions needed after the end of the sample
may be taken on an enlarged probability space, as in BL.

Give occupied bins the rank of their right endpoint. Each gap of the
crossing list carries at most one such charge, with at most a bounded
number of endpoint errors per block. Thus, for either selected fit,
$$
 \frac{v(H)}{J}
 =T^{-2}\sum_I w_I C_I(H)+o_P(1),\qquad
 w_I=h q_{\rm lin}(z_I)
$$
with zero weights on discarded roots. RF bounds the weights by a fixed
constant because $z_I\asymp h^{-5}$. For the fits with least and greatest
occupied counts subtract these formulas and apply (2). By the subdivision
estimate, each occupied count differs from its visible count by $o_P(J)$.
Finally [FullCount](../lean/GridH1/FullCount.lean) bounds $J/m^-$ in
probability, proving (1).

**Limit of the argument.** The exact polynomial comparison in §4 and
the enumeration in §3 both use $L\log(2+h)=o(\log n)$. Neither step
covers $G=n^{2-\delta}$ for fixed $\delta>0$. The argument addresses
the ratio, leaving the universal leading constant open.

[Exact checks](../sim/transition/ratio_check.py) compare the sign of the
cleared polynomial with the first separating moment for short integer
slope sequences and check the power margins. They do not test the
stochastic convergence.
