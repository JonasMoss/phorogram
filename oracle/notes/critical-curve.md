# Fixed offsets in the critical histogram window

Research proof draft. See the [self-audit](../reviews/critical-curve-audit.md)
for the selection checks and the scope of the Lean lemmas.
Two additional agent reviews cover the [local law](../reviews/curve-local-ref.md)
and [global selection](../reviews/curve-selection-ref.md). The full limit
remains a paper argument. What Lean has of the inputs is said in
[critical-geometry.md](critical-geometry.md) and [critical-optimum.md](critical-optimum.md). This
continues the [global reduction](critical-global.md) and the
[order-one bracket](critical-tight.md). The main new argument is in
Sections 3–5. A small deterministic shift of each candidate Brownian
path bounds the number of competing sequences of cut locations. This
lets a local distribution calculation survive global selection.

## Proposed theorem

Use the [global hypotheses](critical-global.md#statement), in particular
the positive-density model, finitely many flat or $C^{1,\eta}$ sloping
pieces with slope bounded away from zero on slopes, continuous endpoints,
fixed fitting and evaluation powers $\alpha,\gamma\ge0$, and one-unit
near maximisation of the weighted empirical score. Write
$$
 L=2\log(n^{-1/3}/w)\to\infty,\quad nw/(\log n)^3\to\infty,\quad
 h=(L/n)^{1/3},\quad d=1/h,\quad B_L=L+\tfrac53\log L.
$$
On slopes set $r(t)=(6f(t)/f'(t)^2)^{1/3}$, so the leading long-bin
width is $hr(t)$. The density integrals in (1) and the definition of $C_j$ are over the sloping set. Put
$$
 F_r(x)=1-I_0\left(\sqrt{\frac{2r}{3\sqrt{2\pi}}e^{-x/2}}\right)^{-2},
 \qquad C_j=\frac12\int f(t)^j/r(t)\,dt ,
$$
where $I_0$ is the modified Bessel function of order zero.
For $\lambda=B_L+x+o(1)$ with fixed real $x$, the proposed limits are
$$
 \frac{\#D}{d}\to\int\frac{1+F_{r(t)}(x)}{r(t)}\,dt,
 \qquad
 d^2D_\gamma(f,\widehat f)\to
 C_\gamma+\int\frac{f(t)^\gamma}{r(t)}F_{r(t)}(x)\,dt.              \tag{1}
$$
Both limits are in probability. For the loss the same limit holds
in mean absolute error under the [usual measurability and smoothing
conditions](../lean/Penalised/FastSubMean.lean), including raw heights at
positive power and $1/n$ uniform mixing for twice forward KL.

The identity $F_r(x)=F_1(x-2\log r)$ gives a universal shape locally.
The global excess fraction is an average with weights $f^\gamma/r$.
The fitting power cancels. An unshifted density-independent curve would
already fail for different constant values of $r$. For example take
$f(t)=(a+bt)^2$ where $b>0$, $b^2<3$ and
$a=\sqrt{1-b^2/12}-b/2$ normalises the density. Then
$r=(3/(2b^2))^{1/3}$ everywhere. The examples $r=1,2$ give predicted
risk ratios $1.24527,1.45420$ respectively at $x=0$. As $x$ increases
from $-\infty$ to $+\infty$ the ratio decreases from three to one.

### Checking the model for the examples

For these quadratic examples $a>0$ and
$\int_0^1 f=(a+b/2)^2+b^2/12=1$. Use the polynomial extension
on the real line and $g=f'$. On $[0,1]$ both $f$ and $g$ have positive
lower bounds. This supplies the density, mean and weight assumptions
of [Model](../lean/Penalised/FastAssembly.lean), including a positive
profile integral and bounded continuous profile. For the geometry
bound, $\psi_\alpha\circ f$ has bounded derivative, so its variation
on a cell of length $u$ is at most $K u$. Strong convexity on the
density range and $g\ge 2ab$ bound the integrated Jensen gap below
by $c u^3$ (use the double-integral formula for variance).
For the modulus and layout the speed is constant $(4b^2)^{1/3}$.
The remaining factors $f^\alpha,f^{2\alpha},f^{\alpha-1},g^2$
are positive Lipschitz functions on the unit interval, so on lengths
at most $L^{-2}$ their minimum-to-maximum ratios exceed $1-1/L$
eventually. Use one piece, a lower layout bound at most the smaller
of one and the speed, and upper bound the speed itself. This verifies
the auxiliary model inputs on paper.

## 1. Extreme scan at the microscopic scale

In units $h$ the width floor is $q=e^{-L/2}L^{-1/3}$. Use independent
standard motions $W,U$ for the long score and short scan, as justified
in [the bridge exchange](critical-global.md#41-separate-the-two-sources-of-randomness).
Write $Z_U(v,v+u)=(U(v+u)-U(v))/\sqrt u$. Look at starts
$v=v_0+s/L$, $s$ in a fixed compact interval $J$, and $q\le u\le L^{-6}$.
For continuous $g$ on $J$,
$$
 \Pr\{Z_U(v,v+u)^2\le B_L+g(s)\text{ for all such }s,u\}
 \to\exp\left(-c_*\int_J e^{-g(s)/2}ds\right),\quad
 c_*=\frac1{2\sqrt{2\pi}}.                                      \tag{2}
$$
The interval must fit inside the motion's domain with room for the
scan. This holds also for uniformly converging thresholds, by sandwiching.

Here is the normalisation check. Rescale by $q$ so lengths start at
one. For starts in an interval of fixed length $P$ and lengths in
$[1,M]$, $M>1$, [Kabluchko, *Extremes of the standardized Gaussian
noise*, Proposition 1](https://arxiv.org/pdf/1007.0312) in dimension
one gives the positive exceedance probability at $z\to\infty$ as
$$
 (1+o(1))\frac{P(1-1/M)}{4\sqrt{2\pi}}z^3e^{-z^2/2}.
$$
The endpoint-to-start-and-length Jacobian is one. Double this for
absolute exceedances: a simultaneous positive and negative exceedance
forces the supremum of differences above $2z$. These differences on
a compact index set have variance at most two by nonnegative increment
covariance, so Borell's inequality gives negligible overlap.
For $z^2=B_L+y$, $(Lq)^{-1}z^3 e^{-z^2/2}\to e^{-y/2}$.
Use independent blocks of starts of length $P$ separated by gaps $M$.
The product limit for constant $g=y$ therefore has exponent
$-c_*|J|e^{-y/2}(1-1/M)P/(P+M)$. By the [scan upper bound](critical-extremes.md#1-continuous-scan-estimates)
the gaps cost $O(M/(P+M))$ at fixed $M$, plus a vanishing end error.
For durations up to $Mq$ enlarge each gap of starts on the right by
$Mq$ only, giving a window of length $2Mq$. The larger enlargement
in the next step is paid once for the entire interval.
Lengths above $M$ cost $O(1/M)$ using the entire window enlarged by
$L^{-6}$ in original units. Send $P$ then $M$ to infinity.
The same construction in finitely many subintervals with gaps at their
boundaries proves the step-function version, hence (2) by approximation.
No independence of adjacent overlapping intervals is assumed.

## 2. Two sides of a Brownian minimum

Consider a deterministic cell of length comparable to $p=L^{-9/10}$.
Condition on the two endpoint heights, the minimum and its location
$z$ for $W$ in that cell. The paths above the minimum, run outwards
to either side, are independent three-dimensional Bessel bridges from
zero to the respective endpoint heights above the minimum.

One derivation uses the killed Brownian kernel
$K_t(a,b)=\varphi_t(b-a)-\varphi_t(b+a)$ on the positive half-line,
where $\varphi_t$ is the centred Gaussian density of variance $t$.
Differentiating the kernel with respect to a lower barrier $m$ at
fixed physical endpoints gives
$$
 -\partial_m K_t(a-m,b-m)
 =2\int_0^t H_s(a-m)H_{t-s}(b-m)ds,\qquad
 H_s(u)=u\varphi_s(u)/s .
$$
This follows from convolution of first-passage densities. Differentiate
the product of killed kernels for any finite time mesh. The differentiated
factor specifies the mesh interval containing the unique minimum, by
independence of bridge segments given mesh values. Refining also at any
specified time identifies the convolution variable as its time (use
$H_{s+t}(a)=\int K_s(a,b)H_t(b)db$). Dividing by the joint density
of the minimum and its time,
$2H_s(a-m)H_{t-s}(b-m)/\varphi_t(b-a)$ under the endpoint bridge law,
leaves two independent first-passage bridges reversed. These are the
Bessel bridges by the radial kernel $(b/a)K_t(a,b)$ with entrance
density $2bH_t(b)$, the ratios telescoping. Equivalently each is the
norm of a three-dimensional Brownian bridge to a fixed vector of the
given length, by rotational invariance.

Put $l=\log L$, $k=\lceil l^2\rceil$, $b=p/(100k)$.
Assume the endpoint heights above the minimum are at most
$C\sqrt{p l}$. If $z$ is at least $b$ from both ends, in coordinates
$s=L(v-z)$ the process
$$
 R_L(s)=\sqrt L(W(z+s/L)-W(z))
$$
converges on each compact set to independent BES(3) processes $R_+,R_-$
on the two sides. Indeed a scaled side of duration $T\ge Lb$ has
terminal vector of length at most $C\sqrt{Lp l}$ and hence terminal
slope $o(1)$. The usual Gaussian bridge representation gives compact
convergence uniformly in these parameters.

For a coefficient $c$ bounded above and away from zero consider the gain
$$
 V(v,u)=Z_U(v,v+u)^2-B_L-c R_L(L(v-z)).
$$
For starts in $|s|\le H$ and the lengths of Section 1, (2) and compact
convergence give the conditional limiting distribution of its maximum
at $y$ as
$$
 \mathbb E\exp\left(-c_* e^{-y/2}
        \int_{-H}^H e^{-cR(s)/2}ds\right),                         \tag{3}
$$
where $R$ joins the two radial processes. Independence from $U$ and
uniform convergence of deterministic thresholds in (2) justify this
step, for example by a Skorokhod coupling of the compact paths.

**Tail control.** Allow further starts only at distance at least $b$
from cell endpoints. Uniformly in the conditioning, the probability
of an exceedance at fixed $y$ outside $|s|\le H$ is at most
$C_y(H^{-1/2}+(Lb)^{-1/2})$ for $H\ge2$ and large $L$. To see this,
on a side of scaled length $T$ cover those starts by unit intervals
$[j,j+1]$. If $m_j$ is the minimum radial height there, the scan
bound conditional on the path is at most $C_y e^{-c' m_j}$, absorbing
the polynomial threshold factor in the exponential. At time $j$
the vector has density bounded by $C\min(j,T-j)^{-3/2}$. Given that
vector $X$, over the next unit the bridge mean has norm at least
$|X|/2-o(1)$ since $T-j\ge Lb-1$ and the endpoint divided by
$Lb-1$ is $o(1)$. The centred fluctuation has uniformly sub-Gaussian
supremum by the bridge representation. Therefore
$\mathbb E e^{-c'm_j}\le C\min(j,T-j)^{-3/2}$, and summation proves
the bound. It also holds for the probability of finding a radial
height below a fixed constant there, by the same exponential estimate.
If the minimum lies within $b$ of an endpoint, starts trimmed by $2b$
are all at scaled distance at least $Lb$ from it. On that longer side
the same bound gives $o(1)$ for either event, without requiring any
compact limit on the shorter side.

## 3. Candidate sequences that can actually compete

Take blocks of $k=\lceil l^2\rceil$ consecutive regular long bins.
Work on a deterministic enlarged tile in units $h$, over a sloping
piece, with length $O(k)$ and enough buffer for all blocks starting
in its central tile. Here and below constants are uniform over tiles.
We detail the changes needed in the [growing-block estimates](critical-global.md#6-refinement-to-a-log-log-window).

* The exceptional count there is $O_P(de)=o_P(d/k)$ because
  $e=\sqrt{l/L}+\sqrt{\log n/(nw)}=o(l^{-2})$. For each fixed
  tolerance the same count applies to longs whose length divided by
  $h$ differs from $r$ at the left endpoint by more than the tolerance.
  Indeed the weighted cubic bound controls the sum of squared
  deviations of $d\int_I 1/r$ from one by $O_P(de)$ on nonjunction
  longs, with $1/r=0$ on flats. Use uniform continuity on regular
  slopes. Multiple shorts and all interfaces incident to irregular
  bins can be discarded as in that proof.
* The local approximation applies with $l$ replaced by $k$ in domain
  lengths. The bridge, volatility and trend errors in standardised
  increments are $O_P(\sqrt h+kh\sqrt L+\sqrt L k^{1+\eta}h^\eta)$.
  The KMT errors remain $O_P(\log n/\sqrt{nw})$ on shorts and
  $O_P(\log n/\sqrt{nh})$ on regular longs. Multiply respectively
  by $O_P(\sqrt L)$ and $O_P(k\sqrt L)$ to check the square errors.
  Heights differ from the reference density by $o_P(1/L)$ on shorts
  and $O_P(kh)$ on longs. The cubic errors, penalty errors, bridge
  exchange and collapse errors thus remain $o_P(1)$ per bin.
* In particular on an event of probability tending to one the
  approximation error is uniformly at most a deterministic
  $\epsilon_L\downarrow0$ per bin, with a sufficiently slow sequence.
  Use a common such sequence over the tiles in the sense of uniform
  marginal failure probability. We never require simultaneous success
  on the entire domain. In the coupled model collapse each intervening
  short to its start, calling that cut marked. The score after dividing
  by the reference fitting weight and omitting common terms is
  $$
  G(t)-k\lambda+\sum_{i\ {\rm marked}}(Z_U(t_i,t_i+u_i)^2-\lambda),
  \qquad
  G(t)=\sum_{i=1}^k
  \frac{[a\sqrt L(t_i^2-t_{i-1}^2)/2+W(t_i)-W(t_{i-1})]^2}{t_i-t_{i-1}},
  $$
  where $a=|f'_0|/\sqrt{f_0}$ at the tile reference point,
  $q\le u_i\le L^{-6}$ and $W,U$ are independent. Spacings are
  bounded above and away from zero. The estimates include replacements
  with the spacing bounds relaxed by a fixed factor.
* Include in the good event a bound $L+C l$ for all short scan
  squares, and a Brownian increment bound $C\sqrt{s l}$ for distances
  at most $s$ at each dyadic scale from $L^{-5}$ to $O(k)$.
  The scan bound and reflection give these with failure $o(1)$
  for sufficiently large $C$ since $k$ is polylogarithmic. Allow
  the same bound at intermediate scales by doubling.

First compare the selected block to $k$ equally spaced longs within
its own endpoints, deleting all marks. Writing $\bar r=(t_k-t_0)/k$,
the deterministic part of $G$ is
$a^2 L(\int_{t_0}^{t_k} v^2dv-\sum_i(t_i-t_{i-1})^3/12)$.
The cross terms cost at most $C k^2\sqrt{Ll}$ in absolute value,
the pure noise at most $Ckl$ and the marks contribute at most $Ckl$.
Strong convexity of the cube on the spacing range therefore gives
$$
 \max_i |t_i-t_0-i\bar r|
 \le C k^2 L^{-1/4}l^{1/4}=o(L^{-1/5}).                        \tag{4}
$$
This coarse bound suffices. Round each exterior endpoint to a grid
of step $L^{-4}$, writing $z_0,z_k$ for the rounded pair and
$\bar r_z=(z_k-z_0)/k$. Rounding the endpoints costs $o(1)$ in
long score uniformly by the modulus. We consider deterministic pairs
with admissible mean spacing and room inside the enlargement.
The actual mean is within the relaxed bounds after rounding.

For each pair, put boxes of radius $2L^{-1/5}$ about the equally
spaced interior cuts of the rounded pair. The boxes are disjoint.
Use a grid of pitch $p=L^{-9/10}$ with a choice of $10k$ equally
spaced shifts modulo $p$. Keep only full cells contained in each
box. In each cell keep a closed core obtained by removing margins
of length $b=p/(100k)$ from both ends. Some shift puts every actual
interior cut at distance at least $2b$ from its core endpoints:
each cut excludes at most one of the $10k$ shifts since $6b<p/(10k)$.
By (4) the containing cells are full. This is a deterministic covering,
not a randomisation of the estimator.

For a tuple $J$ of one retained cell per box, let $y_i$ be their
centres, $y_0=z_0,y_k=z_k$, and $m_i$ the minima of $W$ on the cores.
Set $m_0=W(z_0),m_k=W(z_k)$. Define a score depending only on
these summaries:
$$
 P_J=a^2L\left(\int_{z_0}^{z_k} v^2dv-\sum_i(y_i-y_{i-1})^3/12\right)
       +a\sqrt L\sum_i(y_i+y_{i-1})(m_i-m_{i-1}).
$$
The cross coefficient at an interior minimum is
$-c_{J,i}\sqrt L$ with $c_{J,i}=a(y_{i+1}-y_{i-1})=
2a\bar r_z+O(L^{-1/5})$. When cuts vary inside their cores,
the deterministic change from the centre score is
$O(k L p L^{-1/5})=o(1)$, by taking derivatives in each interior
cut (neighbouring spacings differ by $O(L^{-1/5})$). Changing the
cross coefficients costs $O(k\sqrt L p\sqrt l)=o(1)$ by the increment
bound. The pure long noise is at most $Ckl$. Consequently the actual
tuple satisfies
$$
 P_J\ge\max_{J'}P_{J'}-Ckl.                                    \tag{5}
$$
Indeed the actual score is bounded above using the minima and the
scan cap, and each competitor can put its cuts at those minima,
without marks and with the actual exterior endpoints. All these
competitors are feasible. A one-unit optimality error divided by
the fitting weight is bounded uniformly.

### A bound on the expected number of near ties

For **fixed** exterior pair and grid shift let $E_J$ be (5) together
with the requirement that the two ramps joining the cell endpoints
to each chosen core have Brownian increments of magnitude at most
$C\sqrt{b l}$. These are included on the good event. Then
$$
                       \sum_J \Pr(E_J)\le 1+o(1).              \tag{6}
$$
For tuple $J$ translate $W$ down on every chosen core by
$\delta=l^5/\sqrt L$, ramping linearly in its margins and vanishing
elsewhere. The score increase of $J$ exceeds that of any other
tuple by at least
$$
 \delta\sqrt L\,[2a\bar r_z-O(k L^{-1/5})]> Ckl.
$$
At least one chosen cell is missing from the other tuple, and a
shared core can have a coefficient discrepancy of at most
$O(L^{-1/5})$. The translated events are disjoint because each
image requires its own tuple to win strictly.

For each translation the ratio of the translated set's probability
to the original set's probability is bounded below by
$\exp[-C k(\delta\sqrt{l/b}+\delta^2/b)]=1-o(1)$.
This follows directly by changing the Gaussian increment densities
on the ramps, the residual bridges being unchanged. Both error
terms vanish since $Lb=L^{1/10}/(100k)$. This proves (6) **without
a union bound over the number of cell tuples**. The argument uses
no restriction on the microscopic shape inside a core.

## 4. Conditional mark probabilities

Fix the pair and shift. Reveal the path outside all core interiors,
and the minimum and its time inside each core. This reveals all $E_J$.
Also require for a candidate that each core endpoint is within
$C\sqrt{pl}$ of its minimum, a revealed condition automatic on the
good event. Conditional on this information, the interiors of the
chosen cores have the independent bridge laws of Section 2. The
independent short scans in these separated boxes use disjoint
increments of $U$. We do **not** condition on the good event or on
which tuple the empirical optimiser chose.

Here is a more precise comparison inside any candidate tuple. The
pure long noise varies by at most
$C k(\sqrt l\sqrt{pl}+lp)=o(1)$ over the cores by factoring the
difference of squares. With exterior endpoints fixed at their actual
values, the score relative to placing every cut at its core minimum
without marks is therefore, up to uniform $o(1)$ for the Brownian
part and $O(k\epsilon_L)$ for empirical approximation,
$$
 \sum_{i=1}^{k-1}\left[
 -c_{J,i}\sqrt L(W(t_i)-m_i)
 +{\bf1}_{i\ {\rm marked}}\big(Z_U(t_i,t_i+u_i)^2-B_L-x\big)
 \right].                                                       \tag{7}
$$
Absorb any $o(1)$ price error per bin in $\epsilon_L$. The displayed
terms are separately optimisable: a short anchored anywhere in a
core leaves both neighbouring long widths admissible, even for
simultaneous insertions. Thus the sum of the nonnegative deficits
from the separate suprema is $o(k)$ for an actual near maximiser.
The constant one-unit tolerance is spent **once per block**.
[FastMarkAudit](../lean/Penalised/FastMarkAudit.lean) verifies the
finite deficit and count comparisons given the score and feasibility
hypotheses.

For an index let $V_i$ be the supremum over starts in its core of
$Z_U^2-B_L-c_{J,i}\sqrt L(W-m_i)$ with allowed short lengths.
Write $V_i^{\rm tr}$ for the same supremum restricted to starts
at least $2b$ from core endpoints. At any fixed tolerance $\eta>0$,
apart from $o(k)$ indices, an actual mark requires
$V_i^{\rm tr}\ge x-\eta$. An actual empty cut requires
$V_i\le x+\eta$ and a trimmed point with
$c_{J,i}\sqrt L(W-m_i)\le\eta$. The latter condition is necessary
even when the core minimum is very near an endpoint.

Let $F(c,y)$ denote one minus (3) with $H=\infty$. Uniformly in
the revealed data satisfying the endpoint bounds, the conditional
probabilities of these necessary tests are bounded above by
$$
 F(c_{J,i},x-\eta)+o(1),\qquad 1-F(c_{J,i},x+\eta)+o(1)          \tag{8}
$$
respectively. For a minimum at least $b$ from the ends, use the
compact limit, the trimmed tail estimate for marks, and just the
compact lower bound on $V_i$ for empty cuts. Send $H$ to infinity.
For a minimum closer to the edge, both tests have probability
$o(1)$ by the last part of Section 2. The integral at infinity in
(3) is finite almost surely by the three-dimensional Gaussian density
bound $O(s^{-3/2})$ for the expected exponential at large $s$.
Continuity in $c>0,y$ follows by domination locally in $c$. In
particular there are no threshold atoms. Uniformity follows also by
taking subsequences of the coefficients in their fixed compact
positive range.

## 5. Return to the selected histogram

Given any fixed positive tolerance, first choose $\eta$ small.
For each revealed eligible tuple, the independent indicator tests
in (8), separately for marks and empty cuts, have averages bounded
above in conditional expectation by
$F(2a\bar r_z,x)$ and its complement up to arbitrarily small error.
Hoeffding's inequality for each sum shows that the probability of a
deviation of the actual block mark fraction beyond the tolerance,
on the good event with this tuple, is bounded by
$2e^{-c_{\rm tol} k}\Pr(E_J)$. Let $\mathcal H$ be the revealed information,
$A_J\subset E_J$ the event including the revealed endpoint bounds,
and $D_J$ the union of the two test deviations. Then
$$
 \Pr(A_J\cap D_J)=\mathbb E[1_{A_J}\Pr(D_J\mid\mathcal H)]
 \le 2e^{-c_{\rm tol} k}\Pr(E_J).
$$
This step uses the original law. Translated paths enter only in (6).
The good event is dropped after deriving the necessary tests.
Sum using (6), then over the $10k$ shifts and $O((kL^4)^2)$
exterior pairs. This tends to zero since $k=\lceil l^2\rceil$.
Add the failure probability of the good event only once per tile.
Thus with probability tending to one on a deterministic tile, every
eligible selected block has mark fraction within tolerance of
$F(2a\bar r_z,x)$.

Use a common KMT extension and tile-specific independent bridge copies.
On canonical sample and path spaces let $Q_j(X)$
be the conditional probability of the measurable failure envelope
for tile $j$ given the sample, using a regular conditional law of
the auxiliary paths. A sample admitting any bad eligible block on
that tile forces failure for every auxiliary realisation. At most
a constant number of disjoint full blocks can start in one tile.
Thus $Ck\sum_j Q_j(X)$ is a measurable majorant for interfaces lost
through tile failures, with expectation $o(d)$, uniformly in selection.

Split the long runs into full blocks and remainders as in
[the bracket](critical-tight.md#4-sum-over-all-selected-neighbours).
The $o_P(d/k)$ breaks, remainders, block boundaries and failed tiles
cost $o_P(d)$ interfaces by Markov's inequality. For any fixed width
tolerance discard blocks meeting a long outside that tolerance as
in Section 3. Uniform continuity within a slope and $kh\to0$ now
allow replacement of $\bar r_z$ by the local $r(t)$, sending the
tolerance to zero. The same argument freezes $f^\gamma$ on a block.
On regular longs $1/d$ is approximated by $\int_I dt/r(t)$ with
error at most a constant times the width tolerance divided by $d$,
plus $o(1/d)$. Omitted slope mass tends to zero: short lengths sum
to $O_P(L^{-6})$, junction slope portions vanish, and on irregular
nonjunction longs use the cubic bound on $\sum(d\int_I 1/r)^3=O_P(d)$
and Hölder. Hence the weighted short count divided by $d$ tends to
$\int (f^\gamma/r) F(2ar,x)$. The global first-order reduction
identifies this with the noise limit and supplies the bias, smoothing
and mean-absolute transfer in (1).

## 6. Evaluate the integral law

For standard BES(3) starting at zero set $A=\int_0^\infty e^{-R(s)}ds$.
For $t>0$ its Laplace transform is
$$
 \mathbb E_0 e^{-tA}=1/I_0(\sqrt{8t}).                          \tag{9}
$$
Indeed put $u(y)=I_0(\sqrt{8t}e^{-y/2})$. The modified Bessel
equation gives $u''=2t e^{-y}u$, $u(\infty)=1$. The function
$v(y)=u(y)\int_0^y u(s)^{-2}ds$ solves the same equation with
$v(0)=0$, $v'(0)=1/u(0)$ and $v(y)/y\to1$. Then $g(y)=v(y)/y$
extends at zero with $g'(0)=0$ since $v''(0)=0$. Its radial
extension to three dimensions is bounded and twice continuously
differentiable and satisfies $\Delta g/2=t e^{-y}g$. Apply Itô's
formula to $g(|B_s|)\exp(-t\int_0^s e^{-|B_j|}dj)$ and use boundedness
and three-dimensional transience to pass to infinity. This proves (9).

By Brownian scaling the integral in (3) over the whole line has law
$4(A_++A_-)/c^2$ for independent copies. The no-mark probability
therefore equals
$$
 1-F(c,x)=I_0\left(\sqrt{32c_* e^{-x/2}/c^2}\right)^{-2}.
$$
Substitute $c=2ar$ and $a^2r^3=6$ to get $F(2ar,x)=F_r(x)$.
Both signs in the scan and both sides of the minimum matter:
the former doubles $c_*$ relative to a positive scan, the latter
squares the Laplace transform.

## 7. A deterministic offset for a sample crossing

The same derivation identifies the [penalty-weight crossing](critical-tight.md#5-a-price-crossing-that-is-tight-on-the-sample-itself).
Write
$$
 H(x)=\int \frac{f^\alpha}{r}(1+F_r(x)),\qquad T_\alpha=2C_\alpha.
$$
It is continuous and strictly decreasing from $2T_\alpha$ to
$T_\alpha$. For any fixed $\tau$ strictly between those values,
let $x_\tau$ solve $H(x_\tau)=\tau$. Then the last price in
$[L/2,2L]$ (supremum convention) admitting a near maximiser with
empirical penalty weight at least $d\tau$ satisfies
$$
 \widehat\lambda_\tau-B_L\ \longrightarrow\ x_\tau
 \quad\text{in outer probability}.
$$
Indeed the weighted-count conclusion of Section 5 and the
[penalty approximation](../lean/Penalised/FastPenalty.lean) give convergence
of the normalised weight to $H(x)$ at each fixed offset. Use two
reference fits at $x_\tau\pm\epsilon/2$. At prices a further
$\epsilon/2$ away on their respective sides the
[near-optimality comparison](../lean/Penalised/FastCutAudit.lean)
costs at most $4/(d\epsilon)$ in normalised weight, which tends to
zero. Thus all fits below $x_\tau-\epsilon$ are above the threshold
and all above $x_\tau+\epsilon$ are below it with probability tending
to one. This avoids assuming that the loss is monotone. At fitting
power zero the empirical weight is the bin count minus one almost
surely.

## Checks and limitations

* The shape above is for the project's score scale, with
  $\phi_\alpha''(y)=2y^{\alpha-1}$ and price per empirical weight.
  Conventional log likelihood uses half this price.
* The reference minima are inside deterministic cores. Conditioning
  on the minimum of an already selected cell without the argument
  in (5)–(6) would bias the law. The shift needs a gain larger than
  $kl$ but a path displacement much smaller than $\sqrt b$. Both
  hold because $p=L^{-9/10}$ and $k$ is only polylogarithmic.
* A finite grid with pitch comparable to $w$ has a different scan
  intensity. The previous [finite-grid experiments](../sim/critical/README.md)
  do not validate this continuum formula. The [curve checks](../sim/critical/curve.md)
  concern the final analytic expression only.
* No uniformity over densities, vanishing slopes within a slope piece,
  sparse widths or offsets growing with $L$ is claimed here. The
  diverging-offset assertion is a separate argument in the bracket.
