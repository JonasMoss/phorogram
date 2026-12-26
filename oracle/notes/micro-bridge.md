# A pinned bridge criterion for the microscopic count

**Paper argument, unreviewed.** Use [short tails](count-short-tail.md)
(ST), with its paper inputs, and [renewal fifth](renewal-fifth.md)
(RF). We give a common finite-bridge limit, including a slope estimate
for returns under selection, and a bound on the price of selecting the
bridges. The count constant remains open. The outstanding condition
below involves only ordinary Brownian bridges with independent Poisson
marks given their local times. It concerns concentration, with no
prescribed value or convergence of the centers.

Use ST's units, measures $\mu_u,\nu_z$, order of limits and tie rule.
Write $J=\ell/\sqrt w$ or $M/h$ and use microscopic durations $x=l/w$
or $k/H$, respectively. Put $c=\sqrt{2/\pi}$.

## 1. Statement

For $s>0$ take a standard Brownian bridge from zero to zero of
duration $s$, with zero local time measure $dL$ in occupation-density
normalization and $L_s=L([0,s])$. Given the bridge, sample a Poisson
process on time and height with intensity $dL_t\,dy$. Include the two
fixed points $(0,0),(s,0)$. Minimize from one to the other with edge
cost $x^3/12+(\Delta y)^2/x$. Only $|y|\le s^2$ need be inspected by
comparison to the single edge and Cauchy–Schwarz. There are finitely
many such marks with distinct times, and a.s. no ties, by varying one
height present on only one competing path. Write
$$
F_s(f)=\sum_{\text{optimal edges}}f(x).
$$

**Criterion.** Let $f$ be continuous on $(0,\infty)$ with
$|f(x)|\le C_f\min(1,x)$. Suppose there are bounded deterministic
numbers $a_R$, for $R$ tending to infinity along any one sequence,
such that for each fixed $\epsilon>0$, eventually
$$
\sup_{R^{1/4}\le s\le 2R}
\Pr\left(|F_s(f)-a_R L_s|>\epsilon\sqrt R\right)
\le R^{-11}.                                                \tag{1}
$$
Then $a_R$ converges along this sequence, and
$$
\lim_{u\downarrow0}\int f\,d\mu_u
=\kappa\lim_{z\downarrow0}\int f\,d\nu_z=\kappa\lim_R a_R .
$$
In particular it suffices to prove (1) for $f(x)=\min(1,x/D)$ for
any sequence of fixed $D\downarrow0$, by ST §4. Any exponent
strictly above ten works by adjusting the intermediate exponent
$21/2$ in §2. No concentration at fixed
$D$ is assumed in the unconditional estimates in §§2–5.

## 2. Candidate skeletons

Group an optimal chain as follows. Keep each edge longer than $R$
alone. In each intervening run, stop a group the first time its sum
reaches $R$, and retain any final fragment separately. The number $m$
of groups and the sum $S$ over adjacent groups of the least
$b\ge0$ with their combined duration at most $2^bR$ satisfy
$$
\limsup_{J\to\infty}J^{-1}\mathbb E(m+S)\le C/\sqrt R .
                                                               \tag{2}
$$
Indeed $m\le 1+2\sum\min(1,x/R)$ over original edges. Use ST (1)
and integrate the tail. For $S$, levels beyond a constant can only
come from singleton long edges, and the dyadic estimate sums.

The group chords still satisfy the merge tests. For Gaussian slopes
the bound for the absolute difference is half the combined length
in natural units. Telescope the original bound between two individual
slopes, obtaining the distance of their midpoints, then average with
length weights across both groups. For returns use the unlifted
rational slopes $\alpha=m'/k$ for total increment $m'$ and length
$k$ in ranks. They decrease strictly, and the difference across a
boundary is less than $z$ times the sum of the group lengths in
ranks by the same averaging using RF (2). A grouped increment need
not obey free rounding.

Enumerate all possible such skeletons, without testing optimality
of the interiors. As in ST §1, the expected sum of
$$
B_0=(\rho R^{-5/2})^{m-1}2^{-4S}
$$
is polynomial in the original horizon for $R\ge2$, small absolute
$\rho$. Indeed the Gaussian extension bound and RF (5) give
$C(2^bR)^{5/2}$ before weighting. For returns use ranks at most
$M^4$, prescribe the total integer increment of each group, and
require the endpoints to be returns. Only polynomially many first
increments are needed since each original increment has magnitude
at most $1+k(1+zM^4)$ on this rank event, and there are at most
$M$ original edges. The last rank need not be return number $M$.

Condition for each candidate on Gaussian endpoint values or on the
required returns given $U$. Its interiors are independent bridges.

**Sparse failures.** Suppose we flag some of the selected groups,
based on a test of each group's data and its own interior. For
every prescribed group assume the conditional probability of the
test is at most $R^{-21/2}$. Ineligible data can just have test
identically false. Then the number $n$ flagged satisfies
$$
\limsup_{J\to\infty}J^{-1}\mathbb E n\le C/(R\log R)          \tag{3}
$$
for large $R$.

Indeed retain the flagged groups, and merge each intervening run
of unflagged groups into one group, also at the ends. The new
skeleton has $m'\le 2n+1$ groups. Use the preceding candidate
sum with scale $R^2$ in place of $R$, marking an arbitrary subset
of its groups. Require the test only on the marked groups and
multiply by $R^{21/2}$ per mark. The expected sum is still polynomial
in horizon, since the tests are conditionally independent and
the $2^{m'}$ choices can be paid by decreasing $\rho$. No information
about the subdivision of unmarked stretches enters the test.

Let $S'$ be the level sum at scale $R^2$ on this new skeleton.
For any grouping whatsoever,
$$
S'\le 2\sum_{\text{original edges}}\sum_{j\ge0}
                   \min(1,x/(2^j R^2)).
$$
Indeed each pair above a threshold consumes at least one truncated
unit, with multiplicity at most two. Hence its expected value
divided by $J$ is $O(1/R)$ in the long limit by ST (1), summing
dyadically. For returns one can use RF (4) directly. For Gaussian
chains the tail beyond any fixed dyadic truncation also tends to
zero uniformly in horizon at fixed resolution by the deterministic
total length bound. The log weight of our marked skeleton is at least
$$
n\big((1/2)\log R+2\log\rho\big)-4(\log 2)S'
$$
since $m'-1\le2n$. Take logs of one plus the candidate sum and
apply Jensen. This proves (3), restricting first to $T_M\le M^4$
for returns. Its complement costs $o(J)$ at fixed resolution since
$n\le M$. This argument uses only the original endpoints of
flagged groups and makes no assumption about the distribution
conditional on selection.

## 3. Alignment and rotation for selected return groups

For every fixed $0<a<F<\infty$, among disjoint groups of the optimal
chain of durations in $[a,F]$, the expected number violating
$$
|\alpha-(U-zi)|\le \delta_h/H,\qquad \delta_h=h^{-1/16},       \tag{4}
$$
is $o(J)$ in the iterated limit. Here $i$ is the left rank.
The estimate applies to any data-dependent grouping.

To see this, put $K=h^{1/8}$, $T=h^{1/4}$, $A=h^{3/4}$, all in
microscopic units. Look right from the start to the first original
selected edge of duration at least $K$. If its start is within $T$
and its duration at most $A$, RF (1) on that edge and telescoping
RF (2) back through the group give
$$
H|\alpha-(U-zi)|\le 1/(2K)+C(T+A)/h<\delta_h.
$$
This edge lies beyond the group for large $h$. Starts within $T$ to
the left of a selected edge above $A$ cost at most
$C(1+T/a)J/\sqrt A+o(J)$ in expectation by separation and ST (1).

Every remaining failing start lies in a run of elementary gaps of
duration below $K$, with run length in microscopic time at least $T$
or with the run terminal. The group is wholly within that run.
For a fresh run of length $X$ up to but excluding the first large
elementary gap, $\mathbb E X^2\le CK^2$. Indeed the success probability
is $p_K\asymp1/(h\sqrt K)$, and the first two truncated moments of
one duration are bounded by $C\sqrt K/h$ and $CK^{3/2}/h$ by the
Borel tail. Expand the square up to the geometric stop. Thus the
expected total length in runs of length at least $T$ is at most
$(1+Mp_K)CK^2/T$ by summing over possible run starts, extending the
sequence if necessary. The terminal run alone costs $O(K)$ by reversal.
Divide by $aJ$ to obtain the assertion.

Here is the rotation consequence needed for bridges. With a further
$o(J)$ exceptions in mean, **uniformly** for the remaining groups,
$$
\begin{split}
h^{-1}\sum_{r\ge1,n\in\mathbb Z}
 \delta_{(r/H,\,h(n-r\alpha))}&\longrightarrow dt\,dy,\\
\lim_{\eta\downarrow0}\limsup_{h\to\infty}
\sum_{1\le r\le\eta H}r^{-1/2}
 1_{\{\|r\alpha\|_{\mathbb Z}\le B/h\}}&=0
\end{split}                                                  \tag{5}
$$
on bounded boxes and for each fixed $B$. Uniformity means these
limits hold for every sequence of retained candidate data.

For details, set $V=U-zi$ modulo one, $P=h^{1/64}$, $N=\lfloor H/P\rfloor$.
Exclude $V$ within $\delta_h/H+2/(qN)$ of any rational of denominator
$q<Ph$. Outside, Dirichlet at $N$ gives an approximation for
$\alpha$ with reduced denominator $Ph\le q\le N$, error at most
$2/(qN)$. In complete blocks of $q$ the discrepancy for an interval
is bounded by an absolute constant, and a partial block has at most
$O_B(1+q/h)$ hits in an interval of length $O_B(1/h)$.
This proves the first line by counting rectangles.

In addition for $D=H,H/2,\ldots\ge h$ exclude the neighborhoods
$\delta_h/H+2/(qD)$ for $q<P h(D/H)^{1/4}$.
Dirichlet at $\lfloor D\rfloor$ now bounds the contribution from
$(D/2,D]$ by
$C_B(\sqrt D/h+P^{-1}(D/H)^{1/4})$ as in RF §3.
For $r\le h$ exclude phases where the sum with $V$ and
$B=h^{1/16}+1$ exceeds $h^{-1/8}$, a set of vanishing measure by
integration. This gives the second line using (4).

All exclusions together still have measure $o(1)$ if imposed at
the origin of a box of length $aH$ containing the start, enlarging
the rational neighborhoods by $zaH$ and increasing the last
numerator $B$ by one. Indeed the first two exclusions have total
measure $O_a((\delta_h+h^{-1})P^2+P^2/h+P h^{-1/4})$ by summing
over denominators and scales. For the last one the phase drift
times $r\le h$ is $O_a(h^{-2})$. Given the gaps, each occupied
box sees uniform phase, and the expected number of occupied boxes
is $O_a(1+J)$ by the truncated gap estimate in ST §5. At most one
start lies in each half-open box. This proves the exceptional count
without conditioning the tilt on selection.

## 4. Conditional interior limit

Take candidate durations tending to $s\in[a,F]$, imposing the
nonexceptional data tests of §3 for returns. Subtract the chord
between endpoints and use microscopic time and height. Conditional
on candidate data, the interior marks on bounded height sets
converge in law to the marked bridge of §1. This is a statement
about **prescribed** candidates. The selected interiors need not
have this conditional law.

Indeed, write $p_t(0)=(2\pi t)^{-1/2}$. The limiting ordered
factorial densities for $d$ interior points are
$$
\frac{\prod_{j=1}^{d+1}p_{t_j-t_{j-1}}(0)}{p_s(0)}
\prod_{j=1}^{d}dt_j\,dy_j,\qquad t_0=0,\quad t_{d+1}=s .        \tag{6}
$$
These are the Brownian bridge local time moments by occupation
density, inserting the terminal transition density as well.
For Gaussian candidates let $v=u/w=w^{3/2}$. At mesh $v$ the
marks are standard bridge values divided by $v$, since the
height unit is $w^2$. Thus the conditional density for fixed
times is $v^d$ times the bridge density at ordinates $v y_j$,
giving (6) off the time diagonals by Riemann sums, with the
actual candidate duration used before taking limits.

For returns the marks after chord subtraction are exactly
$$
h(n-r\alpha)+t(t-s_h)/2,\qquad t=r/H,\quad s_h=k/H .
$$
Indeed the lift is that of [Poisson transition](poisson-transition.md)
§2. Conditional on the right return the joint renewal probability
is $\prod_{j=1}^{d+1}u_{r_j-r_{j-1}}/u_k$ with $r_0=0,r_{d+1}=k$.
Use (5) and $u_l\sim(2\pi l)^{-1/2}$ to get (6) away from
diagonals. The continuous height translation preserves Lebesgue
measure.

For both models designate one of the largest of the $d+1$ time
gaps, bounding its kernel divided by the terminal kernel by
$C\sqrt{d+1}$, since the gap is at least the duration divided by
$d+1$. Sum or integrate the remaining $d$ steps outward from
the two fixed endpoints toward this gap. In the Gaussian case
each step on a fixed height box costs at most
$C\sum_{jv\le F}v/\sqrt{jv}$, with cost $O(\sqrt\eta)$ on
durations below $\eta$. In the return case each step requires
$\|r\alpha\|_{\mathbb Z}\le C_F'/h$ for its rank difference $r$,
including from the right endpoint since $k\alpha$ is integral.
There is at most one possible height per new rank for large $h$.
The step sum is bounded by (5) and tends uniformly to zero on
short durations in the iterated limit. This handles every small
gap at fixed $d$, and bounds factorial moments by $d!C^d$ including
the choices of largest gap. These moments determine the joint box
counts. This proves the assertion, including tightness at both ends.

With fixed total endpoint displacement, subtracting the chord
changes all path costs by the same constant. Thus the actual
restriction is optimal for this pinned problem whenever the
candidate is selected. All minimizers have the same limiting law
of $F_s(f)$, even if taking the worst deviation among them, by
uniqueness and the finite box argument in §1. More precisely any
continuous function of finitely many such rewards, maximized over
minimizers, has expectation converging to that for the limiting
optimum. The rewards are bounded by $C_f F$ on this
duration interval. The same proof gives continuity in the limiting
duration, or rescale a unit bridge and thin a common Poisson
process on a bounded box. This implies uniform convergence of
expectations to those at the corresponding durations by compactness.

## 5. A local time proxy measurable on the chain

We record an unconditional concentration estimate in the pinned
model. Put $B=R^{1/8}$, $g_B(x)=\min(x,B)/\sqrt B$. Uniformly for
$R^{1/4}\le s\le 2R$, for some $\gamma>0$,
$$
\Pr\left( |F_s(g_B)-2c L_s|> \sqrt{s}\, B^{-1/20}\right)
\le C\exp(-B^\gamma).                                        \tag{7}
$$
Using this proxy avoids transferring the local
time at a data-dependent level from one model to the other.

**Proof.** For a zero set, let $Z_B$ be the sum of $g_B$ over
excursion lengths. The selected times are zeros, so
$F_s(g_B)\le Z_B$ by subadditivity. Cut at the midpoint, clipping
excursions and selected edges there. Each of the two sums changes
by at most $\sqrt B$. On either half, read from its exterior endpoint,
the bridge law has density at most $\sqrt2$ relative to Brownian
motion up to $s/2$, by the terminal heat kernel.

For Brownian motion use the standard inverse local time description
as in [ratio one](ratio-one.md) §2. Excursion lengths $x$ form a
Poisson measure in local time with Lévy measure
$\rho(dx)=(2\pi)^{-1/2}x^{-3/2}dx$. In particular
$\int g_B\,d\rho=2c$, $\int g_B^2\,d\rho\le C\sqrt B$.
Up to the local time $l$ of the half, the sum over all jumps
differs from the clipped sum by at most $\sqrt B$ from one terminal
jump. Set
$$
U_0=\sqrt s B^{1/100},\qquad d=\sqrt B .
$$
Outside probability $C\exp(-B^\gamma)$ for some absolute
$\gamma>0$, simultaneously on both halves the following hold.

1. $l\le U_0$, and the sum of $g_B$ up to any local time
   $v\le U_0$ differs from $2cv$ by at most $\sqrt s B^{-1/10}$.
2. The sum of lengths of jumps below $d$ up to $U_0$ is at most
   $\sqrt s B^{3/10}$.
3. Among jumps of size at least $d$ up to $U_0$, at most
   $\sqrt s B^{-3/4}$ have a preceding such jump within local
   time $1/d$.

For the first bound use the Gaussian tail for Brownian local time
and the compensated Poisson exponential martingale. For a bounded
jump reward $0\le b\le b_*$ the maximal deviation bound at $t$
is $2\exp[-c_0 t^2/(U_0\int b^2d\rho+b_*t)]$, by optimizing the
martingale parameter up to $1/b_*$. This also gives the second,
since the small jump sum has mean $O(U_0\sqrt d)$ and variance
$O(U_0d^{3/2})$. For the third, the rate is $c/\sqrt d$. With
exponentially small error there are at most $2cU_0/\sqrt d+1$
arrivals. Among that many independent exponential spacings the
mean number below $1/d$ is $O(U_0/d^2)$, so the binomial tail
suffices. All powers here use $\sqrt s\ge B$. These checks may
be made on Brownian continuations of each half under the bounded
density, with no need for independence across halves.

On the same probability scale every selected edge with endpoints
$P,Q$ at times $p_0,q_0$ separated by more than $B$ satisfies
$$
L([p_0+d,q_0-d])\le 1/d .                                     \tag{8}
$$
Indeed any mark in the open split strip of vertical width
$(t-p_0)(q_0-t)$ gives a strict improvement. If (8) fails this
strip has intensity at least $d$, conditional on the bridge.
Apply the Poisson insertion formula to candidate endpoint pairs
in $|y|\le s^2$, including the fixed endpoints, to bound the
failure probability given the bridge by
$(2+2s^2 L_s)^2 e^{-d}$. Its expectation is exponentially small
since $\mathbb E L_s^2=O(s)$. No conditioning on the selected
endpoints is used.

Consider each half with the clipped partition. On any piece of
duration at most $B$ the excursion contributions equal its reward,
since the zero set has zero Lebesgue measure. On each longer piece
discard the two margins of length $d$ at total cost at most
$2d/\sqrt B$. In the remaining interval (8) applies. Its small
excursions are charged to item 2. Among the excursions of full
length at least $d$ meeting this interval, the first contributes
at most $\sqrt B$, already paid by the piece. Every further one
is counted in item 3 because the local time is constant on
excursions and their labels lie in an interval of length $1/d$.
Here the Brownian continuation supplies the full length of any
last clipped excursion. Each excursion meets only one selected
piece within the half. The number of long pieces is at most the
clipped excursion sum divided by $\sqrt B$. Hence on these good
events
$$
|F_s(g_B)-2c L_s|\le C\big[
\sqrt B+\sqrt s B^{-1/10}+U_0 d/B+
 \sqrt s B^{3/10}/\sqrt B+\sqrt B\sqrt s B^{-3/4}\big].
$$
The right side is $o(\sqrt s B^{-1/20})$ uniformly. This
proves (7). $\square$

## 6. Transfer

Fix $\epsilon>0$ and take $R$ sufficiently large along (1). Set
$b_R=a_R/(2c)$. By (1) and (7),
$$
\Pr\left( |F_s(f)-b_R F_s(g_B)|> 2\epsilon\sqrt R\right)
\le 2R^{-11}
$$
uniformly on $[R^{1/4},2R]$. At fixed $R$ use §4 to flag
prescribed bridges when the maximal absolute difference over
minimizing paths exceeds $3\epsilon\sqrt R$. Their conditional
probability is at most $R^{-21/2}$ at fine enough resolution,
by a continuous cutoff between the two thresholds. Do not flag
exceptional return data from §3 or groups outside the duration
interval. By (3), since each group in the interval costs at most
$C R$ in absolute reward difference, the flagged groups contribute
at most $C/\log R$ in expected absolute differences divided by $J$
in the long interval limit. The unflagged eligible groups contribute
at most $C\epsilon$ by (2).

The exceptions within the interval cost $o(1)$ at fixed $R$ by
§3 because both rewards are bounded by a constant times duration.
Groups shorter than $R^{1/4}$ cost $O(R^{-1/4})$ by (2) and the
same reward bound. Groups above $2R$ are original singleton edges,
costing $O((1+\sqrt B)/\sqrt R)$ together by ST (1). Consequently
for either family of measures $\lambda$,
$$
\limsup_{\text{resolution parameter}\downarrow0}
\left|\int f\,d\lambda-b_R\int g_B\,d\lambda\right|
\le C\epsilon+O(1/\log R).
$$
ST (2) gives the iterated limit of the second integral as $R$
grows, $2c$ or $2c\kappa$ respectively, in the sense that the
inner limsup of its absolute deviation tends to zero. This
follows by diagonal selection, choosing $Bw\to0$ on the Gaussian
side. Since $a_R$ is bounded, first the return estimate forces
$a_R$ to be Cauchy (compare two large $R$ at arbitrarily fine
common resolution and let $\epsilon$ decrease to zero). Both
conclusions follow.

**Remaining issue.** Weak convergence of an ordinary pinned
bridge statistic, even after dividing by $\sqrt s$, does not by
itself pay the logarithmic cost per failure in §2. Equation (7)
does so for a growing cutoff by using only
single splits. It does not establish (1) at bounded durations.
No finite mean for the optimized cost per unit local time, or
exchange of long and microscopic limits for costs, is used here.
