# The fixed-width loss law for every density in H¹[0,1]

See [Universal heterogeneity](universal-heterogeneity.md) for the exact
reduction, matching logarithmic bounds and improved exterior ranges.

**Status.** The limit of the mean in (2) under (1) is proved (**Lean**, [`power_mise_limit`](../lean/WidthPower/Mean.lean)),
and so is convergence in probability, for all near-maximisers at once (**Lean**,
[`whp_total`](../lean/WidthPower/Total.lean)). The Lean proof differs from §§3–4 below: it compares
a fit with power $\alpha$ to a least squares fit, and uses the Brownian limit only for least squares.
The failure of tolerance one for $\alpha>2$ in §6 is proved too (**Lean**, [`one_unit_fails`](../lean/NearZero/HighPower.lean)).
Convergence in $L^p$ and the sharpness of (1) in §6 are not in Lean (**Paper**). No human has read this note.

Research proof draft. The sample argument below uses the Brownian
subadditive limit and differentiability argument in
[Fixed relative width, §2](fixed-relative-width.md) and
[The loss constant](fixed-width-constant.md). These local arguments
and this extension have not been independently refereed. The comparison
conjecture about 0.82548 plays no part.

## Theorem

Let $f\ge0$ be any density in $H^1[0,1]$, using its continuous,
absolutely continuous representative. Let $X_1,\ldots,X_n$ be iid
from $f$, and $w=w_n$ deterministic with $n^{1/3}w\to c\in(0,\infty)$.
Allow every interval partition with lengths at least $w$. On bin $I$
write $N_I$ for its count and $g_I=N_I/(n|I|)$. Use left-closed bins
including the right endpoint of the support in the last bin.
For fixed $\alpha,\lambda\ge0$ maximise the following **total** score:
$$
 S(\pi)=n\int\phi_\alpha(g)-\lambda\sum_I g_I^\alpha(1-N_I/n),
 \qquad \phi_\alpha(t)=\frac{2(t^{1+\alpha}-t)}{\alpha(1+\alpha)},
 \qquad \phi_0(t)=2t\log t.
$$
Use $0\log0=0$ and $g_I^0=1$. Let $g$ come from a measurable
partition whose shortfall from the supremum is bounded by a
deterministic $\Delta_n$ satisfying
$$
 \Delta_n=o(w^{-1})\quad(0\le\alpha\le1),\qquad
 \Delta_n=O(w^{\alpha-2})\quad(\alpha>1).
 \tag{1}
$$
In particular exact optimisation works for every fixed power, whenever
attained. Tolerance 1 works through power 2. Section 6 shows that (1) is sharp
for a guarantee covering every density and every approximate fit. Arbitrarily accurate
measurable near-maximisers suffice. For example, for each feasible
count and consecutive allocation of observations to bins, lengths
satisfy linear constraints with some strict faces. Approximate these
faces from inside by closed constraints with rational positive slack,
take maxima on the resulting nonempty compact polytopes and choose
the first within the requested positive tolerance. The measurable
maximum theorem applies to each such polytope.

Then, for each fixed $f$,
$$
 \boxed{
 n^{2/3}\int_0^1(g-f)^2
 \ \xrightarrow{L^1}\
 \frac1c\int_{\{f>0\}} f(x)
 C\!\left(\frac{c^{3/2} f'(x)}{\sqrt{f(x)}},\lambda\right)\,dx .
 }
 \tag{2}
$$
Thus the same constant holds in probability and for the scaled mean
integrated squared error. Indeed the argument gives convergence in
every finite $L^p$, $p\ge1$. The power used for fitting cancels.
The zero set may contain intervals or have positive measure and empty
interior. Its contribution is zero. The result includes the uniform
density, with constant $C(0,\lambda)/c$. There is no uniformity over
a Sobolev ball, and no expectation assertion for forward KL.

Here $C(\theta,\lambda)$ is the true loss per length in the Brownian
experiment $dY=\theta x\,dx+dW$ with minimum length one and price
$\lambda$ on squared fit. In the notation of the local notes,
$C=H_q(\theta,\lambda,0)$. We use
$$
 0\le C(\theta,\lambda)\le K_\lambda(1+\theta^2).
 \tag{3}
$$
Indeed the Brownian dyadic estimate absorbs the cross term into half
the bias, bounds the noise in mean by a constant times length, and
comparison to lengths in $[1,2]$ bounds mean bias per length by
$K_\lambda(1+\theta^2)$. Equivalently use the two fixed tilt secants.
In particular the integrand in (2) is bounded by a constant times
$f+|f'|^2$. Absolute continuity gives $f'=0$ almost everywhere on
$\{f=0\}$, by differentiation at interior minima.

## 1. A fine refinement that costs little in squared error

Write $L=1/w$, so $nw^3\to c^3$. The quantity we first study is
$nw\int(g-f)^2$. Constants below can depend on $f,c,\alpha,\lambda$.
Let $V=\sup_{|I|\ge w}|g_I-\bar f_I|$, where $\bar f_I$ is the true
mean on $I$. For each $A$ there is an event $E_A$ of failure probability
$O_A(n^{-A})$ on which $V\le K_A w\sqrt{\log n}$. This follows by
Bernstein on a mesh $n^{-3}$ and interval bracketing, using boundedness
of $f$. Heights on $E_A$ are bounded above. We never require a global
positive lower bound. On the complement use $\int g^2\le1/w$, so
choosing $A$ large disposes of exceptional events in any fixed moment.

Subdivide each selected bin into equal lengths in $[w,2w)$ by taking
the integer part of its length divided by $w$. Let $u$ be the resulting
empirical histogram, $v=g$ the parent height, and $Z=\{f=0\}$.
For any such refinement, including a sample-dependent one,
$$
 \sup_n E\left(w^{-2}\int(u-f)^2\right)^p<\infty,
 \qquad E\, w^{-2}\int_Z u^2\to0. \tag{4}
$$
More locally the expected scaled error on a deterministic set $D$ is
bounded by
$$
 K\int_D\left[
     w^{-1}\int_{|y-x|\le 3w}|f'(y)|^2dy
     +\sup_{|y-x|\le 3w}f(y)\right]dx .
 \tag{5}
$$
For the bias use absolute continuity and Cauchy–Schwarz. For noise,
the largest centred count over subintervals of a deterministic window
of probability $p_0$ has second moment at most $Knp_0$.
Condition on the count in the window, apply the empirical CDF
inequality to the conditional observations, and add the variance of
the count. For higher moments of order $2p$ the bound is
$K_p[(np_0)^p+np_0]$. Apply this with the window around $x$ and divide
by $(nw^2)^{2p}$. Integrate in $x$ using Jensen for the noise, and
bound the integrated bias deterministically. The first term in (5)
converges in $L^1(dx)$ to $6|f'|^2$ by continuity of translations
after zero extension. The second converges uniformly to $f$ on
the support. This proves (4) and shows uniform absolute continuity
of the expected scaled refinement errors.

## 2. Transfer to the selected bins, including zeros

Write $d_\alpha(a,b)=\phi_\alpha(a)-\phi_\alpha(b)
-\phi'_\alpha(b)(a-b)$. When the parent is zero every child is zero,
and we set the contribution to zero. For $b>0$, $a\ge0$,
$$
 d_\alpha(a,b)\ge k_\alpha(a+b)^{\alpha-1}(a-b)^2 .
 \tag{6}
$$
This follows by homogeneity and continuity of the ratio as a function
of $a/b$ at $0,1,\infty$, with the infinite limit allowed at infinity
for power zero. Since a parent is the length-weighted mean of its
children, the score gain before penalty is exactly the integral of
this divergence times $n$. For any collection of parents $P$, refine
only those parents. Dropping the old nonnegative penalty gives
$$
 \int_P (u+v)^{\alpha-1}\frac{(u-v)^2}{w^2}
 \le K\left(\int_P u^\alpha+w\Delta_n\right).
 \tag{7}
$$
Here and below $P$ also denotes the union of its intervals.
More precisely assign each parent its positive part of the net
refinement gain $e_I$. The sum of $e_I$ is at most $\Delta_n$ by
refining exactly the favourable parents. Thus the last term of (7)
may be replaced by $w\sum_{I\subset P}e_I$, also when summing
weighted one-parent inequalities.

**Powers at most one.** On each parent multiply (7) by
$(2\max_I u)^{1-\alpha}$, skipping empty parents. This gives
$$
 w^{-2}\int_P(u-v)^2\le
 K\sum_{I\subset P}|I|\max_I u+K w\Delta_n
 \tag{8}
$$
on $E_A$. In particular it is bounded. For positive powers at most
one we could also use the unweighted right side of (7).

**Powers above one.** The following bound holds on each parent:
$$
 \int_I (u+v)^{\alpha-1}\frac{(u-v)^2}{w^2}
 \le K\big[|I|(v+w^2)^\alpha+w e_I\big].
 \tag{9}
$$
Indeed where $u>2v$ and $u>D w^2$, the integrand on the left
dominates $D u^\alpha/4$. Take $D$ large enough to absorb that part
of the right side of (7). Elsewhere $u\le 2v+D w^2$.
For fixed $M\ge1$, on $u+v\ge Mw$ divide by
$\max(v,Mw)^{\alpha-1}$, a parentwise constant, to obtain
$$
 w^{-2}\int_{P\cap\{u+v\ge Mw\}}(u-v)^2
 \le K\int_P(v+w^2)+K M^{1-\alpha} w^{2-\alpha}\Delta_n.
 \tag{10}
$$
The omitted part is bounded by $M^2|P|$. Taking $M=1$ proves a
global bound by (1).

**Removing the omitted part.** We now know that
$w^{-2}\int(v-f)^2$ is bounded in all fixed moments from (4),
(8)–(10) and the exceptional-event estimate. In particular $u,v$
converge to $f$ in measure on the product of sample and space.
For each fixed $M$, on $Z^c$ the expected scaled omitted part tends
to zero by boundedness and convergence in measure. On $Z$ we need to
exclude a parent with small positive height leaking over a zero set.
Let $P_M=\{v\le Mw\}$, a union of parents. Mass conservation gives
$$
 \int_{P_M\cap Z}v/w
 \le \int_Z u/w+
 |P_M\setminus Z|^{1/2}\,\|(u-v)/w\|_2 .
$$
The right side tends to zero in mean by (4), Cauchy–Schwarz and
$E|P_M\setminus Z|\to0$. On the omitted part $v^2/w^2\le M v/w$.
This proves that the entire omitted contribution vanishes in mean
for fixed $M$. We may subsequently let $M\to\infty$ in (10).

**Small-density regions.** In fact the maximum oscillation of $f$
over the selected bins tends to zero in probability. A bin of
oscillation at least $\epsilon$ has a fixed positive integrated
squared error against every constant, by uniform continuity at its
extreme values. This contradicts the global bound with probability
tending to one. Thus on parents meeting $\{f\le b\}$, the maximum
of $u$ and $v$ is at most $b+o_P(1)$ uniformly, by the bound on $V$.
Use (8) or (10) on that union of parents, followed by (5) on the
actual region. First let $n\to\infty$, then $M\to\infty$ if needed,
then $b\downarrow0$. We conclude
$$
 \lim_{b\downarrow0}\limsup_n E\,nw
   \int_{\{f\le b\}}(g-f)^2=0 .
 \tag{11}
$$
The order of these limits is essential. For example no boundedness
of $|f'|^2/f$ was used.

## 3. Insert deterministic boundaries on a positive patch

Fix a closed interval $P=[a,b]$ in $\{f>0\}$, possibly meeting a
support endpoint. Constants in §§3–4 may depend on this patch.
Use complete consecutive blocks of length $Jw$ from $a$, for a fixed
integer $J\ge32$. If the exterior remainder at 1 would be shorter
than $w$ and nonempty, omit the last block. Denote the block union
by $P_n$. Its missed part of $P$ has length at most $2Jw$.

Any interval meeting a sufficiently small fixed neighbourhood of $P$
has true average bounded below by a positive constant: use a fixed
positive collar for short intervals and the mass of a piece of that
collar for long ones. On $E_A$ the same holds for its empirical height
if its length is at least $w$. The derivative $\phi'_\alpha$ is then
Lipschitz and curvature has a positive lower bound on the height range.

For each selected parent $I$ let $d_I$ be the supremum of its positive
net gain from splitting into up to three admissible pieces, including
the possibility of no split. Then $\sum d_I\le\Delta_n$ by simultaneous
improvement. Any one refinement cell from §1 can be isolated in this
way by pooling its left and right neighbours on each side. In the
positive collar the gain on this one cell alone before penalty is at
least a constant times $nw(u-v)^2$ by (6). Other divergence terms are
nonnegative and the new penalty is bounded on $E_A$. Hence
$$
 |u-v|^2/w^2\le K(1+d_I)
 \tag{12}
$$
there. Equations (5) and (12), integrating over the missed strip
of length $O(Jw)$ and using $w\sum d_I=o(1)$ for fixed $J$, show
that $P\setminus P_n$ contributes $o_P(1)$ in scaled loss.

Cut the selected partition at all boundaries of $P_n$ and its blocks.
Where a fragment shorter than $w$ occurs on either side, combine
it with just enough of the next piece to reach $w$, taking that whole
piece if its remainder would be shorter than $w$. The modified bins
are within $2w$ of that boundary and the repairs at different boundaries
cannot interfere. This gives an admissible fit $g^*$ with all boundaries
present. Call the new bins made by combining pieces repairs. Every
other resulting bin is contained in one original parent.

We claim that the scaled score deficit and the scaled squared distance
are both negligible in the double limit:
$$
 w[\sup S-S(g^*)]+nw\int(g^*-g)^2=o_P(1)
 \qquad(n\to\infty\text{ first, then }J\to\infty).
 \tag{13}
$$
Here $S(g^*)$ denotes the score of its specified partition. For a
deterministic inserted boundary $z$ let $D_z$ be its $6w$ neighbourhood
in the support, and set
$$
 R_z=1+w^{-1}\int_{D_z}|f'|^2+
 \frac{\sup_{I\subset D_z}|(N-nP_f)(I)|^2}{nw},
$$
where $P_f$ denotes the sampling law. The noise term has bounded
expectation by the interval estimate of §1. Thus
$$
 \limsup_n E\,w\sum_z R_z\le K/J+K\omega_{|f'|^2}(K/J)\to0,
$$
where $\omega_h(t)=\sup_{|D|\le t}\int_D |h|$. The windows are
disjoint and their union has length $O(1/J)$.

For the comparison use the additive tangent score on a piece $B$ at
a specified height $v$,
$$
 T_B(v)=n|B|\phi_\alpha(v)+\phi'_\alpha(v)(N_B-n|B|v).
$$
This exactly represents the original unpenalised score after splitting
the integral and counts, even on arbitrarily short fragments. On an
unchanged-parent piece of admissible length, refitting increases this
score by $n|B|d_\alpha(g_B^*,v)$. When the height changes, the parent
meets the positive collar and has been cut or trimmed. The new piece either
meets the positive collar or extends from it, so the gain controls
$n|B|(g_B^*-v)^2$. Unaffected exterior bins need no estimate.

For a repair at $z$, its new height differs from $f(z)$ by at most
$K w\sqrt{R_z}$. Each contributing old parent has an endpoint within
$2w$ of $z$. Its refinement cell adjoining a point in the repair lies
in $D_z$. By (12) its old height differs from $f(z)$ by at most
$K w\sqrt{R_z+d_I}$. On each overlap $B$ inside the repair, compare
both tangent scores to $T_B(f(z))$. For either height $v$ the absolute
difference is bounded by
$$
 K n|B| (v-f(z))^2 + K|v-f(z)|\,\left|N_B-n\,|B|f(z)\right|
 \le K(R_z+d_I).
$$
Here we use $|B|\le2w$, the local oscillation bound
and $nw^3\asymp1$. This comparison avoids dividing by the length of
a tiny clipped piece. The same bound controls the integrated squared
change on the overlap times $n$. Each repair involves a bounded
number of parents. A parent can be charged at most a bounded number
of times, as an endpoint must be nearby. The change of penalty is at
most a constant per boundary since only $O(1)$ pieces per cut are
added or changed and empirical heights are bounded. Summing and
writing $D^*=\sup S-S(g^*)$, we obtain on $E_A$
$$
 D^*+k n\int(g^*-g)^2
 \le \Delta_n+K\sum_z R_z+K\sum_I d_I .
$$
Here $k>0$ is chosen below the nonrepair curvature bound, and the
repair distance is included on the right using the overlap estimate.
Multiplication by $w$ proves (13). All these comparisons
hold on $E_A$, sufficient for the double probability limit.

By Cauchy–Schwarz, (13) and the global moment bound, the scaled
integrated losses of $g^*$ and $g$ on $P_n$ differ by $o_P(1)$ in
the same double limit. The sum of blockwise score deficits of $g^*$
is at most its global deficit because we can replace all block fits
independently, leaving exterior bins fixed.

## 4. Brownian approximation with only a square-integrable derivative

Take $J$ fixed until the last step. In block $B=[x_B,x_B+Jw]$ put
$F_B=f(x_B)$, $r_B=|B|^{-1}\int_B f'$ and
$\theta_B=\sqrt{nw^3}\,r_B/\sqrt{F_B}$. For $0\le y\le J$ let
$$
 a_B(y)=\sqrt{nw/F_B}\,[f(x_B+wy)-F_B],\qquad
 Y_B(y)=\frac{N([x_B,x_B+wy))-nwF_B y}{\sqrt{nwF_B}}.
$$
The deterministic drift of this process is $\int_0^y a_B$. On a rescaled bin $I$ its
empirical slope $h_I=Y_B(I)/|I|$ satisfies
$g_I=F_B+\sqrt{F_B/(nw)}\,h_I$. In particular the block squared
loss times $n$ is exactly $F_B\int_0^J(h-a_B)^2$.

The functions of physical position equal to $r_B$ on each block
converge to $f'$ in $L^2(P)$, with a negligible omitted strip. This
follows by approximation by continuous functions and contraction of
averaging in $L^2$. Absolute continuity now gives
$$
 w\sum_B\|a_B-\theta_B y\|_\infty^2
 \le K_J\int_{P_n}|f'-r_B|^2=o(1),\qquad
 w\sum_B\|a_B\|_\infty^2=O_J(1).                 \tag{14}
$$
The sums here and below are over complete blocks of this patch.
The square error is averaged **before** taking $J$ large. There
is no assumption on the rate of approximation of $f'$.

Couple the counts with independent standard Brownian motions $W_B$
on the blocks so that
$$
 w\sum_B\|Y_B-(W_B+\theta_B y^2/2)\|_\infty^2=o_P(1).  \tag{15}
$$
Indeed apply the Komlós–Major–Tusnády empirical CDF approximation
to iid uniforms mapped by the generalised inverse of the CDF. Flat
parts of that CDF cause no problem. In count units the uniform error
is $O_P(\log n)$, including the convention at a jump. Replace the
bridge by a Brownian motion minus its linear endpoint correction.
The latter costs $O_P(\sqrt{J^2 w})$ per block after normalisation.
Represent the motion at the distribution time as
$\int\sqrt f\,dW$ in physical coordinates, extending the space on
the zero set if necessary. Freezing $\sqrt f$ at $\sqrt{F_B}$ costs
at most $K_J\sup_{x\in B}|\sqrt f(x)-\sqrt{F_B}|^2$ in expected
squared normalised supremum by the martingale maximal inequality.
The resulting motions use disjoint increments. Combine with (14)
to get (15).

Subtract the tangent at $F_B$ from the empirical score on each block,
negate to obtain a cost and add $t n$ times the integrated squared
error there. Take the infimum over all within-block partitions. Empirical
minima below always mean infima, since a cut at a jump can prevent
attainment. Uniformly over
those partitions the cost, up to a total error $o_P(1)$ after multiplying
the sum by $w$, becomes
$$
 F_B^\alpha\left[-\sum_I |I|h_I^2+\lambda m_B\right]
 +t F_B\int_0^J(h-a_B)^2 .
 \tag{16}
$$
For the Taylor error, the largest physical height deviation from $F_B$
tends to zero by continuity and the interval bound. The weighted sum
of the quadratic terms is tight since each rescaled length is at
least one, $m_B\le J$, and $w\sum_B\|Y_B\|_\infty^2=O_P(1)$.
The empirical-mass subtraction in the penalty is bounded in total
before multiplication by $w$. Replace the signal and observations
in (16) by $\theta_B y$ and $W_B+\theta_B y^2/2$ using (14)–(15).
The change in each fitted slope is at most twice the path supremum
error. The difference of squares bound and Cauchy–Schwarz make the
aggregate error $o_P(1)$, uniformly before minimising.

Add to each Brownian block cost the same random constant
$$
 F_B^\alpha\left[\int_0^J(\theta_B y)^2dy+
                  2\int_0^J\theta_B y\,dW_B(y)\right]
$$
for all partitions and tilts. It cancels in all secants.
The resulting Brownian minimum has the form $F_B^\alpha$ times
the length-$J$ minimum defining $H(\theta_B,\lambda,tF_B^{1-\alpha})$
in [the local note](fixed-relative-width.md). Let $H_J$ denote the
expectation of that minimum divided by $J$. Choose $|t|$ small enough
on this positive patch to keep the last argument within $[-1/4,1/4]$.

For fixed $J$ the centred independent minima have variances at most
$K_J(1+|\theta_B|^4)$, directly by minimum length one and Brownian
moments. Their sum times $w$ has vanishing variance since
$w\sum_B(1+\theta_B^2)=O_J(1)$ and
$\max_B w\theta_B^2\le K_J\max_B\int_B|f'|^2\to0$.
The expectations are continuous in parameters by compactness for
fixed $J$. Also $|H_J|\le K(1+\theta^2)$ uniformly in $J$ by the
Brownian estimates behind (3). Strong $L^2$ convergence of the block
slopes gives uniform integrability of their squares. Thus the scaled
sum of minima converges in probability, first at fixed $J$, to
$$
 \int_P f^\alpha H_J(\theta(x),\lambda,t f^{1-\alpha})\,dx,
 \qquad \theta(x)=c^{3/2} f'(x)/\sqrt f(x).
$$
As $J\to\infty$ this tends by domination to the same integral with
$H$ in place of $H_J$, denoted by $F_P(t)$.

By (13) the repaired fit is within $o_P(1)$ of the scaled zero-tilt
minimum in the double limit. Bound its scaled squared loss using
the right and left secants at any small fixed $t>0$, with additive
error at most its scaled deficit divided by $t$. Take $n\to\infty$,
then $J\to\infty$, then $t\downarrow0$. By the [local derivative
argument](fixed-width-constant.md) and dominated differentiation,
$$
 nw\int_P(g-f)^2\ \longrightarrow_P\ F_P'(0)
   =\int_P f C(\theta(x),\lambda)\,dx .                \tag{17}
$$
For domination use concavity and the bounds on two fixed outer
secants by $K_P(1+|f'|^2)$. The original left side does not depend
on $J$, so this is ordinary convergence in probability.

## 5. Global limit and expectation

For $b>0$, compactness gives a finite union $U_b$ of closed intervals
inside $\{f>0\}$ covering $\{f\ge b\}$. Take relative neighbourhoods
at the endpoints and merge overlaps. Apply (17) to the finitely many
components and add. The omitted sample loss is negligible in the
successive limits by (11) and Markov's inequality. The omitted
limiting integral is bounded by
$$
 K\int_{\{0<f\le b\}} (f+|f'|^2)\,dx\longrightarrow0 .
$$
This gives convergence in probability in (2) since
$nw/n^{2/3}\to c$. For any fixed $p\ge1$, §2 bounds the moment of
order $2p$ of the scaled loss uniformly in $n$. Hence its $p$th
powers are uniformly integrable. This proves convergence in $L^p$
and in particular
$$
 E\|g-f\|_2^2 =
 \frac{n^{-2/3}}{c}\int_{\{f>0\}} f C(\theta(x),\lambda)\,dx
 +o(n^{-2/3}).
$$
This completes the reduction to the two local Brownian results.

## 6. Why optimisation accuracy enters for high powers

**Lean:** [`one_unit_fails`](../lean/NearZero/HighPower.lean) for the first construction below, with an integer
$p=m\ge1/(\alpha-2)$. The Lean proof is simpler in three places. It merges all bins that end before the bin containing $r$,
so that one bin covers half of $[0,r)$. It takes $r=n^{-4/(12m+7)}$. It bounds the counts in cells of width $w$ by Chebyshev's
inequality, which is enough here, because a chance of one half for the merge already sends the mean to infinity.

For every $\alpha>2$ even a deterministic total score tolerance of
one can fail. Fix $p>\max\{1/2,1/[2(\alpha-2)]\}$ and set
$$
 f(x)=(p+1)x^p,\qquad
 r=n^{-2/[3(2p+1)]}\log n.
$$
This is an $H^1$ density with only one zero. Start with any measurable
fit within $1/4$ of the supremum. Merge all bins entirely contained in
$[r/2,r]$ into one bin if there are at least two and the net score
loss is at most $1/2$. Otherwise keep the fit. This is always within
one of the supremum.

Indeed $w=o(r)$ and $w\sqrt{\log n}=o(r^p)$. On $E_A$, the contained
bins and their union have heights at most $K r^p$. The linear terms
cancel by conservation of mass, so the unpenalised score loss is at
most
$$
 K n r^{1+(1+\alpha)p}=o(1)
$$
by $2(\alpha-2)p>1$. The increase in the penalty is at most
$K\lambda r^{\alpha p}$ from the single new bin. Thus with probability
tending to one the resulting fit has at most three constant pieces
on the interval, counting the two possible crossing bins. One piece
has length at least $r/6$. Since $f'\ge k_p r^{p-1}$ there, its
squared error against any constant is at least $k'_p r^{2p+1}$
by the pairwise variance identity. The scaled loss therefore diverges
in probability at least as fast as $(\log n)^{2p+1}$. This separates
fixed tolerance from exact optimisation. The following construction
settles the general tolerance question.

### Sharpness for guarantees covering all near-maximisers

For fixed $w_n\sim c n^{-1/3}$, $\lambda,\alpha\ge0$, consider
**positive deterministic** tolerances $\Delta_n$. Condition (1) is
necessary and sufficient for (2) to hold for **each** fixed $H^1$
density and **every** measurable fit within that tolerance. Necessity
here allows an adversarial choice among approximate fits. It makes
no assertion about a particular numerical algorithm.

In both constructions start with a measurable fit of shortfall at most
$\min(\Delta_n/4,w^{\alpha+2})$, so the theorem already applies to
it. At the indicated sample sizes merge the consecutive bins wholly
contained in a deterministic interval into a single bin if there
are at least two and the net score loss is at most $\Delta_n/2$.
Otherwise keep the starting fit. All comparisons are measurable.
The increase in the penalty is at most the penalty of the merged bin.

**Case $0\le\alpha\le1$.** If (1) fails, pass to a subsequence with
$w\Delta_n\ge d>0$. Take $f=1$ and a fixed interval of small length
$s>0$. By (17) the starting loss on this interval multiplied by $nw$
tends in probability to $s C(0,\lambda)>0$. With probability tending
to one, uniformly over bins of length at least $w$,
$$
 n|I|(g_I-1)^2\le K\log n .
$$
This follows by the same Bernstein bracketing as in §1, retaining the
length in the variance. Thus at most two edge-crossing bins contribute
$o_P(1)$ after scaling, and the merged bin also contributes $o_P(1)$.
In particular there must be at least two complete bins with high
probability. Subtracting the tangent at one, the raw score decrease
times $w$ is at most $K nw\int_{\rm interval}(g-1)^2$ for the starting
fit by bounded curvature near one. The scaled penalty increase is
$O_P(w)$. Choose $s$ with $KsC(0,\lambda)<d/2$. The merge then
occurs with probability tending to one and removes a strictly
positive limiting loss, leaving the rest of the fit unchanged.
The claimed constant fails along this subsequence.

**Case $\alpha>1$.** Suppose $D_n=\Delta_n/w^{\alpha-2}$ is unbounded.
Choose disjoint intervals of lengths $s_k=2^{-k-3}$ in $[0,1/2]$,
$k\ge1$. Select increasing $n_k$ with $w_k=w_{n_k}$ so that
$$
 D_{n_k}\ge k^{\alpha+2}s_k^{(1-\alpha)/2},\qquad
 h_k=k w_k/\sqrt{s_k}\le s_k^2 .
$$
Both conditions are possible since every tail of $D_n$ is unbounded.
On interval $k$ place a symmetric triangular tent of height $h_k$
vanishing at both ends. Put the remaining mass on a single tent in
$[1/2,1]$, and use zero elsewhere. The density is fixed once the
subsequence is chosen. The small tents have total mass below one
and total derivative energy $\sum_k4h_k^2/s_k<\infty$, so their
sum converges in $H^1$.

At $n_k$ use the rising half of tent $k$ for the merge. With probability
tending to one every admissible bin contained there has empirical
height at most $2h_k$. Indeed bracket from outside on the mesh
$n_k^{-3}$, adding at most $2\|f\|_\infty n_k^{-3}$ in probability
mass. Bernstein and a polynomial union bound suffice since
$n_k w_k h_k/\log n_k\to\infty$. The merged height obeys the same
bound. The raw score loss is at most
$$
 K n_k s_k h_k^{1+\alpha}
 \le K' w_k^{\alpha-2} k^{1+\alpha}s_k^{(1-\alpha)/2}
 \le K'\Delta_{n_k}/k .
$$
The extra penalty is at most $K h_k^\alpha$, negligible even
relative to $n_k s_k h_k^{1+\alpha}$ since $n_k s_k h_k\to\infty$.
Thus with probability tending to one the resulting fit is constant
on at most three pieces of the rising half. On one piece of length
at least $s_k/6$, the deterministic slope $2h_k/s_k$ forces squared
error at least $K_0 s_k h_k^2$ with $K_0>0$. Multiplication by
$n_k^{2/3}$ gives a lower bound of order $k^2$. This contradicts
even tightness along the subsequence.

## 7. Numerical checks

[Code](../sim/h1_width/samples.cpp) and [results](../sim/h1_width/samples.csv)
use 96 replications, $c=1$, $\lambda=2$, multinomial counts and
analytic integration of the loss. The two densities are $1.6x^{0.6}$
and $4(1-4x)_++4(4x-3)_+$. The first has unbounded derivative.
The second vanishes on $[1/4,3/4]$.

For the second density, mean $n^{2/3}\int_{1/4}^{3/4}g^2$ on the
finer grid was

| $n$ | $\alpha=0$ | $1$ | $2$ | $3$ |
|---:|---:|---:|---:|---:|
| 4096 | 0.0861 | 0.3366 | 0.3969 | 0.4137 |
| 32768 | 0.0112 | 0.0996 | 0.1168 | 0.1379 |
| 262144 | 0.0026 | 0.0551 | 0.0625 | 0.0632 |

These are checks of the zero-set mechanism. The grids have spacing
$w/8$ and $w/16$, fixed in local units, so these runs cannot verify
the continuous-cut constant. Finite-sample differences across powers
are visible in the paired results.

## 8. The proof in Lean

**Lean**, [`power_mise_limit`](../lean/WidthPower/Mean.lean), stated as [Theorem 1 of the entry](../entries/width-and-price.md#1-width-of-order-n-13). The score is
tilted by a small multiple of the loss, whose mean is the derivative of the optimal score. Long blocks share cuts with high
probability, so the score is a sum of nearly independent terms, and a coupling replaces the sample by Brownian motion.
Crude interval bounds handle the edges and zeros of $f$. Other fitting powers are compared with least squares.
Where $f$ is nearly constant, the score with power $\alpha$ is nearly $f^{\alpha-1}$ times the least squares score, price included.
So on a fine mesh the bins of a fit with power $\alpha$ can replace those of a least squares fit at a small cost in score,
and the limit for least squares applies to them.

* **Rules that see only the sample.** [`powerEstimator_mise_limit`](../lean/WidthPower/Mean.lean) allows a tolerance of one unit, and
  [`estimator_mise_limit`](../lean/Penalised/EdgeLimit.lean) any fixed tolerance for $\alpha=1$.
* **The constant as one curve.** [`width_constant`](../lean/OneFormula/Main.lean) rewrites it with $R(\delta,\lambda)$, and [`least_width`](../lean/OneFormula/Main.lean) is the limit in that form.
  [`width_loss`](../lean/SmallClaims/WidthLoss.lean) says that $R$ is the loss per unit of length at slope one, in the mean over long intervals and for all near best fits.

| Step | Files |
|:--|:--|
| Theorem 1: finite-sample bound, and a rate from both sides | [Rate](../lean/Penalised/Rate.lean), [Order](../lean/Penalised/Order.lean) |
| Theorem 1: the limit for Brownian motion exists and has a derivative at tilt 0 | [Tilt](../lean/Penalised/Tilt.lean), [BrownianPeak](../lean/Penalised/BrownianPeak.lean) |
| Theorem 1: blocks can share cuts at a small cost | [BoundaryInsert](../lean/Penalised/BoundaryInsert.lean), [BoundaryBlocks](../lean/Penalised/BoundaryBlocks.lean) |
| Theorem 1: from the sample to Brownian motion | [ClockLimit](../lean/Penalised/ClockLimit.lean), [SumCoupled](../lean/Penalised/SumCoupled.lean), [ErrorGrid](../lean/Penalised/ErrorGrid.lean) |
| Theorem 1: any interval where $f>0$, then all of $[0,1]$ | [GlueExpected](../lean/Penalised/GlueExpected.lean), [EdgeLimit](../lean/Penalised/EdgeLimit.lean) |
| Theorem 1: other fitting powers, by exchange with least squares, zeros of $f$, and the mean | [Splice](../lean/WidthPower/Splice.lean), [Good](../lean/WidthPower/Good.lean), [LowZone](../lean/WidthPower/LowZone.lean), [Mean](../lean/WidthPower/Mean.lean) |
| Section 1, order of the best constant | [bounds for all tilings](../lean/WidthLog/Bounds.lean), [score, price and loss](../lean/WidthLog/Key.lean), [cost of price and noise](../lean/WidthLog/Profile.lean), [theorem](../lean/WidthLog/Order.lean) |
