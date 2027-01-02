# A pinned bridge criterion for the microscopic count

**Paper argument, unreviewed.** Use [short tails](count-short-tail.md)
(ST), with its paper inputs, and [renewal fifth](renewal-fifth.md)
(RF). We give a common finite-bridge limit, including a slope estimate
for returns under selection, and a bound on the price of selecting the
bridges. The count constant remains open. The outstanding condition
below involves only ordinary Brownian bridges with independent Poisson
marks given their local times. It concerns concentration, with no
prescribed value or convergence of the centers. Section 7 reduces the
required probability decay from exponent eleven to any exponent
strictly above one and needs only an average over durations. Its
last formulation does not involve unknown centers. A subsequent
[excursion argument](micro-excursions.md) shows that inverse
logarithmic powers already suffice in (9) and (13).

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

## 7. Amplifying a weaker bound by translating marks

The exponent in (1) can be reduced substantially. Here we use the
height translation from [micro locality](micro-locality.md) §2 in
a different way. Integrate over many prescribed endpoint heights
simultaneously. After translating the remaining Poisson marks
the pinned interior optimizations are fixed, and the merge tests
at the prescribed endpoints have an explicit volume. We also use
the multiplicity of possible choices of the endpoints.

**Improved criterion.** It suffices for the conclusions of §1 that
for some $p>1$, bounded $a_S$, and a sequence $S\to\infty$,
for each $\epsilon>0$ eventually
$$
\int_0^S\Pr\left(|F_t(f)-a_S L_t|>\epsilon\sqrt S\right)
            \frac{3\sqrt t\,dt}{2 S^{3/2}}\le S^{-p}.
                                                               \tag{9}
$$
In particular no center at a different scale is needed in this
hypothesis. This is still a sufficient condition, unproved at
fixed microscopic cutoffs.

We first make one adjustment to §6. It suffices in (1) to use
a threshold $\epsilon(\sqrt R+L_s)$ instead of $\epsilon\sqrt R$.
Indeed by (7) the discrepancy from $b_R F_s(g_B)$ then has, except
on probability at most $2R^{-11}$, the upper bound
$C\epsilon(\sqrt R+F_s(g_B))$, with an absolute $C$ for large
enough $R$. Use the continuous cutoff on the ratio with this
positive denominator. For the selected unflagged groups, the
extra term sums in expectation to $O(\epsilon J)$ in the long
limit because $\int g_B\,d\lambda\le C$ uniformly by ST (1).
The rest is unchanged.

Take $R=S^{1+\alpha}$, $d=S^\delta$, $D=d^2$. Choose
$0<\delta<1/16$ and $0<\alpha<\delta/20$ with
$q_*=1+3\alpha/2+5\delta/2<p$. Fix a positive integer $n$ so
large that $(n+1)q_*-np<-12(1+\alpha)$. Work on one ordinary
marked bridge of duration $s\in[R^{1/4},2R]$ with local time $L_s$.
All probability bounds below are uniform in this interval. We prove the adjusted
(1) with $a_R$ there set equal to $a_S$ here.

### 7.1. Simultaneous estimates for subpaths

For any interval $I$ between selected vertices, including the two
pinned endpoints, denote by $L(I)$ its local time and by $F_I$ the
sum over its edges. Define $Z_b(I)$ by the excursion sum as in §5
on that interval. With failure probability smaller than every
inverse power of $S$, simultaneously on all these intervals,
$$
\begin{split}
Z_1(I)&\le C L(I)+o(\sqrt S),\\
Z_D(I)&\le C L(I)+o(\sqrt S),\\
|F_I(g_d)-2cL(I)|&\le o(\sqrt S).
\end{split}                                                   \tag{10}
$$
The little-oh terms here and below can be deterministic and uniform.
Also $Z_S([0,s])\le C(L_s+\sqrt R)$ with this failure bound.

Here are details of the estimates. For an ordinary pinned bridge of
duration $t\le 2R$, $b\in\{1,D,S\}$, on each half the full sum of
$g_b$ up to local time $v$ is a subordinator with exponential
moment at $1/\sqrt b$ at most $\exp(Cv/\sqrt b)$ under Brownian
motion, since $g_b\le\sqrt b$ and $\int g_b\,d\rho=2c$.
The exponential martingale therefore bounds the probability of
ever exceeding $Cv+q\sqrt b$ by $e^{-q}$. Use §5's half-bridge
density bound and $q=\log^2 S$. This gives the first two
estimates and the assertion for $b=S$ on the whole bridge, since
$\sqrt S\log^2 S=o(\sqrt R)$. For $t\ge d^2$ the proof of (7) with
$B=d$ gives error at most $\sqrt{2R}d^{-1/20}=o(\sqrt S)$ outside
stretched exponentially small probability. That proof only requires
$t\ge d^2$ and a polynomial upper bound on $t$ in terms of $d$,
the latter for the endpoint pair count in (8). For $t<d^2$ use
$F_I(g_d)\le d^{3/2}$ deterministically and $L(I)\le d\log^2 S$
outside superpolynomially small probability by the Gaussian tail
on each half.

To pass to all subpaths, apply the Poisson insertion formula to
one or two interior vertices in the deterministic height box
$|y|\le s^2$, also allowing the fixed ends. Under integration
against ordered zero local times, the portions of the Brownian
bridge separated by prescribed times are ordinary independent
zero-to-zero bridges. Precisely, for $k$ ordered times the
disintegrating density is (6) without its height factors, with
independent bridges between the times. This follows by the
occupation-density approximation first for continuous bounded
functionals of the times and the path. The products of
heat kernels at zero dominate the densities, and the local time
approximations have bounded moments of every fixed order by the
same heat kernel integrals. Equality of finite measures extends
to bounded measurable functionals. Each portion gets its own
independent Poisson marks, and chord subtraction preserves their
conditional law. The total mass in this calculation is at most
$C_k s^{k/2}(2s^2)^k$ for $k$ inserted vertices, by the bridge
local time moments. Whenever both vertices are selected the
restriction is optimal, so the preceding single-interval bounds
with this polynomial loss give (10).

### 7.2. Consecutive level crossings

Index the selected vertices by their local times in $[0,L_s]$.
These are distinct almost surely since the marks use diffuse
local time. By the third estimate in (10) applied to single
edges, every successive local time gap is $o(\sqrt S)$, using
$g_d\le\sqrt d$. Call an interior vertex eligible if both
incident durations are at most $D$.

Every local time interval of length $b_0=\xi\sqrt S$, for any
fixed $\xi>0$, contains at least $c_0 b_0/\sqrt d$ eligible
vertices for large $S$. Indeed the subpath from its first to
its last vertex has local time $b_0-o(\sqrt S)$. Its edge count
is at least a constant times $b_0/\sqrt d$ by (10), whereas
at most $C b_0/\sqrt D$ edges exceed $D$, by subadditivity
$F_I(g_D)\le Z_D(I)$. Remove both subpath ends and the endpoints
of each such long edge. Also the absolute $f$-reward assigned
to any local time interval of length at most $b_0$, assigning
each edge to its left end, is bounded by
$C_f' b_0+o(\sqrt S)+O_f(1)$ by (10) for $Z_1$ and at most one
edge leaving the interval. These bounds hold for any fixed
positive $\xi$, with the constants independent of $\xi$.

Suppose that
$$
|F_s(f)-a_S L_s|>\epsilon(\sqrt R+L_s).                        \tag{11}
$$
Take the sign for which the discrepancy is positive, and form
the signed cumulative discrepancy up to local time $r$, using the
rewards of edges whose left local times are strictly below $r$
and subtracting $a_S r$ before taking the sign. This function
starts at zero, ends above $\epsilon(\sqrt R+L_s)$, and is affine
between finitely many jumps of size at most $C_f$. Take the
successive first crossings of the positive levels $j b_0$,
$b_0=\xi\sqrt S$, for
$1\le j\le N=\lfloor\epsilon(\sqrt R+L_s)/b_0\rfloor$,
writing $r_j$ for their local times. At a jump take its location,
so the discrepancy there differs from the level by at most
$C_f$. Choose $\eta>0$ sufficiently small depending only on $f$
and the bound on $|a_S|$. By the interval estimate above, every
change over length at most $\eta b_0$ has magnitude at most
$b_0/8$ for large $S$. Thus consecutive crossings are more than
$\eta b_0$ apart.

Call index $j\le N-2$ good if the clock span from $r_j$ to
$r_{j+2}$ is at most $S$, using the inverse local time at the
crossings, consistently choosing the right end on a plateau.
There are at most $2 Z_S([0,s])/\sqrt S$ bad indices. Indeed
the spans for either parity are disjoint apart from ends, with
endpoints at zeros, so each long span costs at least $\sqrt S$
in the excursion sum. Choose $\xi$ sufficiently small in terms
of $\epsilon,n$ and (10). There are then fewer than $N/(2n)$
bad indices, hence $n$ consecutive good indices for large $S$,
since $N\to\infty$ uniformly.

For a run $j,\ldots,j+n-1$ of such indices, choose one eligible
vertex in each open strip $(r_i,r_i+\eta b_0)$,
$i=j,\ldots,j+n$. These choices are disjoint and ordered.
The discrepancy changes by at most $b_0/8$ on moving each
endpoint. Thus each subpath $I$ between consecutive choices
satisfies
$$
|F_I(f)-a_S L(I)|> b_0/2,\qquad
 0< |I|\le S .                                        \tag{12}
$$
The upper duration bound uses the expanded clock spans in the
definition of good indices. Using strict left endpoint times
in the cumulative function counts exactly the edges from one chosen vertex up to
the next. By the eligible count bound each strip supplies at least
$c_{\epsilon,n}\sqrt{S/d}$ choices. This gives at least
$(c_{\epsilon,n}\sqrt{S/d})^{n+1}$ tuples of $n+1$ eligible selected
vertices whose consecutive subpaths all satisfy (12). Sharing the
vertices between subpaths avoids counting both ends separately
at every interior join.

### 7.3. Height volume and conclusion

Bound the expected number of these tuples by inserting $k=n+1$
vertices at times $t_1<\cdots<t_k$ with heights $y_i$. Put
$t_0=0$, $t_{k+1}=s$, $y_0=y_{k+1}=0$. Use the disintegration
in §7.1. For each vector of heights translate all other marks
by subtracting the piecewise affine interpolant through these
vertices and the fixed ends. Conditional on the Brownian paths
the translated marks have the same law for every vector, so by
Tonelli we may integrate the heights with the translated marks
held fixed. The pinned optima in the $k+1$ portions are now fixed,
including their counts, durations, and slopes relative to their
chords. When all prescribed vertices are selected these must
be the restrictions, by optimality and uniqueness.

Write $l_i=t_i-t_{i-1}$ and $v_i=(y_i-y_{i-1})/l_i$.
At each inserted vertex the merge test and eligibility force
$v_{i+1}-v_i$ into an interval of length at most $2D$, translated
by the now fixed relative slopes on its two sides. The linear map
from the $k$ heights to these $k$ differences has absolute
determinant $s/\prod_{i=1}^{k+1}l_i$ by the tridiagonal determinant
recursion (the leading minor of order $j$ has absolute determinant
$(l_1+\cdots+l_{j+1})/\prod_{i=1}^{j+1}l_i$). Thus the allowed
height volume is at most $(2Ds)^k$. This estimate uses all the
merge tests at once, with no dependence on where the intervals
are centered.

The tests (12) on the $n$ consecutive interior portions are
unchanged by these height translations and independent under the
disintegration at fixed times. Write $P(l)$ for the probability
of (12) on a pinned bridge of duration $l$, including $P(l)=0$
for $l>S$. Retain the exact factor $\prod l_i/s$ from the
height determinant. Against (6), the resulting upper bound for
the expected number of tuples is
$$
\frac{C_n D^{n+1}}{\sqrt s}
\int_{\sum l_i=s}\!
   \sqrt{l_1 l_{n+2}}\prod_{i=2}^{n+1}\big(\sqrt{l_i}P(l_i)\big)
     \,dl_1\cdots dl_{n+1},
$$
where the last length is determined and all are positive.
At fixed interior lengths, integrating the two end factors over
$l_1$ gives at most $Cs^2$. Drop the remaining sum constraint
and apply (9) with threshold $\xi/2$. This gives the bound
$$
 C_{n} D^{n+1}R^{3/2} (S^{3/2-p})^n
 \le C_n (D R^{3/2})^{n+1} S^{-pn}.
$$
Dividing by the multiplicity from §7.2 gives
$$
\Pr(\text{(11) and good event})
\le C_{n,\epsilon} S^{(n+1)q_*-pn} .
$$
The choice of $n$ makes this $O(R^{-12})$.
Adding back the exceptional probability gives the adjusted (1)
and proves the improved criterion. $\square$

### 7.4. A test with no prescribed centers

Draw two independent bridges with independent durations of density
$3\sqrt t/(2S^{3/2})$ on $(0,S)$. Write $(X,L),(X',L')$ for the
two pairs of $f$-reward and total local time. It suffices that,
along one sequence $S\to\infty$, for some $p>1$ and every fixed
$\epsilon>0$, eventually
$$
\Pr\left(|XL'-X'L|>\epsilon S\right)\le S^{-p}.                \tag{13}
$$
Indeed the primed sample has probability bounded below of satisfying
$L'\ge c_1\sqrt S$ and $|X'|\le C_1\sqrt S$, with fixed
$c_1>0,C_1<\infty$. Restrict to durations above $S/2$, use
Brownian scaling, and use $|X'|\le C_f Z_1$ with §7.1's
martingale estimate. By diagonal selection use a deterministic
$\epsilon_S\downarrow0$ in (13). Averaging gives a primed
realization satisfying these bounds for which the conditional
failure probability is at most $C S^{-p}$. Set $a_S=X'/L'$
from that realization. This proves (9) for any exponent strictly
between one and $p$.

For example, $\mathbb E|XL'-X'L|^6=O(S^{5-\eta})$ for any
$\eta>0$ suffices by Markov. Neither this moment estimate nor
(13) is proved here. The translation calculation uses the
invariance behind the path perturbation estimate. It does not
assume coalescence of paths at different prices.
