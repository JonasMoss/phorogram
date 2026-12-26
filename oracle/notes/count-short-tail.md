# Tightness and the two ends of the microscopic count profile

**Paper argument.** See the [independent AI review](../reviews/count-tail-ref.md).
This concerns the two auxiliary models
in [constant bridge](constant-bridge.md) (CB). It uses the paper inputs
there, including [limit constants](limit-constants.md) (LC) and the
identification of $\kappa$. The return estimates use
[renewal fifth](renewal-fifth.md) (RF). No Lean proof is claimed.

**Follow-up on the common constant.** The [pinned bridge argument](micro-bridge.md)
reduces the comparison at fixed cutoffs to a concentration question.
Its equation (13) uses two independent marked Brownian bridges and
averages over durations. The [excursion argument](micro-excursions.md)
reduces the sufficient decay rate to an inverse logarithmic power.
The [path stability argument](micro-locality.md)
bounds changes in the selected marks for price differences $h$ with
$hL^3\to0$ on local-time intervals of length $L$. This leaves the
large-length limit at fixed price open. These follow-ups are paper
arguments and the concentration estimate remains unproved.

Write $\mu_u$ for the Gaussian mean bin intensity per unit natural time,
multiplied by $\sqrt w$ and pushed to durations $x=l/w$, $w=u^{2/5}$.
Write $\nu_z$ for the return mean edge intensity per elementary gap,
multiplied by $h$ and pushed to $x=k/H$, $h=z^{-1/5}$, $H=h^2$.
Always take the long interval limit first. Use CB's tie convention
(least count for returns, with remaining ties resolved within cycles).
The total masses are $\psi(u^3)/u^{4/5}$ and $h q(z)$ respectively.
For either measure $\lambda$ put
$$
P_\lambda(D)=\int\min(1,x/D)\,d\lambda(x).
$$

**Claims.** Uniformly for small parameters,
$$
\int(1+\log_+(1/x))\,d\lambda(x)\le C,\qquad
\lambda([D,\infty))\le C/\sqrt D\quad(D\ge1).                  \tag{1}
$$
Also, with $c=\sqrt{2/\pi}$,
$$
\sqrt D\,P_{\mu_u}(D)\to2c\kappa,\qquad
\sqrt D\,P_{\nu_z}(D)\to2c                                      \tag{2}
$$
whenever $D\to\infty$, $u\to0$, $Dw\to0$ on the Gaussian side,
and $D\to\infty$, $z\to0$ on the return side. Replacing $P$ by
$\lambda((D,\infty))$ halves both limits, by taking secants of the
concave function $D P(D)$ at $(1\pm\epsilon)D$ as in CB §4.
In particular (2) removes the logarithmic and power restrictions
on the growing cutoffs in CB. It describes the large-duration tails
of **every** subsequential weak limit. The missing comparison at
bounded microscopic durations is discussed below.

## 1. A bound on the sum of logarithms

Work first with finite chains, of Gaussian length $\ell=nu$ or
$M$ elementary gaps. Write $J=\ell/\sqrt w$ or $M/h$, and $L=w$ or
$H$, respectively. For successive lengths $k,l$ in the original units
let $b$ be the least nonnegative integer such that $k+l\le 2^b L$.
Write $S$ for the sum of these levels over the chain.

The optimizing chains satisfy
$$
\mathbb E S\le C J+o(J),\qquad
\mathbb E\#\{l\ge DL\}\le C J/\sqrt D+o(J)                    \tag{3}
$$
at fixed resolution and fixed $D\ge1$. For returns this follows from
RF (4) and $\mathbb E\min(1,K/t)\le C/\sqrt t$ for $t\ge1$.
For Gaussian chains the expected count of bins of length at least
$t\le1$ is at most $C(\ell+1)/\sqrt t+o(\ell)$ for fixed $u,t$.
Their left ends are $t$-separated zeros of the residual. Apply LC
Lemma 5 with block size a power of four in $[t/4,t]$, extending the
chord constantly to the next integer. The event of energy above
$4\ell$ has probability tending to zero by the regular comparator
with bins of length near one, and the count is at most $n$. For
$t>1$ use $\ell/t$ deterministically. Each transition above $2^a L$
has a neighbor length above $2^{a-1}L$, with multiplicity at most two.
Sum over $a\ge0$ (only finitely many scales below one at fixed mesh).

Here is the estimate that will also pay for the simultaneous split
tests in §§2–3. For each candidate chain satisfying the merge tests,
with $m$ edges of scaled lengths $x_i$, assign the weight
$$
B=\rho^{m-1}2^{-4S}\prod_{i=2}^m\max(1,x_i^{-1/4}).
$$
For an absolute $0<\rho<1$ sufficiently small, the **expected sum**
of $B$ over all candidates is at most polynomial in $n$ or $M$.
Candidates for returns are as in RF §2, with ranks bounded by $M^4$,
prescribed integer increments satisfying free rounding, and all
prescribed ranks required to be returns. The terminal renewal index
is unrestricted. For Gaussian chains prescribe just the knot times,
and require the merge inequalities for their observed slopes.

Indeed, put $R=2^b L$. Given the previous Gaussian edge and the past
up to its end, the next slope has density bounded by $C\sqrt l$.
The merge test requires the slopes to differ by at most $(k+l)/2$,
by subtracting the merged cost. Thus at level $b$ the sum including
the length weight is bounded by
$$
C R\sum_{l\in u\mathbb N,\ 0<l\le R}\sqrt l(R/l)^{1/4}
\le C R^{5/2}/u=C2^{5b/2}.
$$
For returns fix $U$. The probability of prescribed ranks is the
product of renewal probabilities. In RF (5) the contribution of
$T/2<l\le T$, $T=R,R/2,\ldots$, $T\ge1$, is at most
$CzR^2\sqrt T$. The extra factor is at most $(2R/T)^{1/4}$.
The geometric sum is $O(zR^{5/2})=O(2^{5b/2})$. This step uses
strict exclusion of equal rational slopes. In both cases summing
against $\rho 2^{-4b}$ gives at most $1/2$. Iterate over extensions
and sum over chain lengths. There are only polynomially many first
edges by the horizon bounds and free rounding.

For the optimum, $\log B$ is bounded above by the log of one plus
the candidate sum. Its expected positive part is $O(\log(n+1))$ or
$O(\log(M+1))$ by Jensen, restricting in the latter case to
$T_M\le M^4$. The omitted event has probability $o(1)$ by RF §2,
and costs $o(J)$ for counts and short logarithms at fixed $z$ since
$m\le M$, $x_i\ge1/H$. To absorb the negative multiple of $m$ in
$\log B$, one may use the known count bounds. Alternatively repeat
the candidate estimate with base $L'=\epsilon L$, levels relative
to $L'$, no length weights, and $\rho=2$. The extension sum is then
$O(\epsilon^{5/2})$, and (3) for these levels holds with constant
$C/\sqrt\epsilon$ for small parameters. This gives $\mathbb E m=O(J)$
in the long interval limit. The first edge has bounded short logarithm
at fixed resolution. Taking expectations in the original weight
therefore proves (1).

We use the following consequence. Suppose for each candidate a
nonnegative statistic $Y$ satisfies
$$
\Pr(\text{survives all splits and }Y>t\mid\text{candidate data})
\le C_0 e^{-t},\qquad t\ge0.
$$
Condition on the prescribed Gaussian knot values or on the prescribed
ranks being returns at fixed $U$. The merge tests and $B$ are then
known. On multiplying $B$ by $e^{Y/2}$ and restricting to survivors,
its expected sum still has a polynomial bound by tail integration.
Apply Jensen again, using $\log B\ge-C(S+m)$, to obtain
$$
\limsup_{J\to\infty}\mathbb E Y_{\rm opt}/J\le C.              \tag{4}
$$
For returns this is on $T_M\le M^4$. No optimality or terminal
renewal index is imposed in the conditional distribution.

## 2. Gaussian windows with many trials

Set $A=Dw$. As in CB §§3–4, $\sqrt D P_{\mu_u}(D)$ is the limiting
expected measure of starts whose $A$-window meets a knot, divided by
$\ell\sqrt A$. We use CB's upper bound unchanged. For the lower bound
retain **only the coarse skeleton part** of CB §2 and use (4) in
place of its uniform fine test.

More precisely, fix large $R$, take $\tau=4^{-j}\in[RA,4RA)$ and
$r=A/\tau$. Consider windows within one $\tau$-block. In block
coordinates (unit time and height $\sqrt\tau$), take the middle
interval $I=[s+\eta r,s+(1-\eta)r]$, $0<\eta<1/4$, and the global
coarse grid of every fourth mesh point, of scaled spacing $4v=4u/\tau$.
For a level $y$ subtracted before scaling, record a positive test if
**every** affine line of supremum norm at most $\delta$ on $I$ has at
least $a/\sqrt v$ whole coarse cells within $I$ with both endpoint
values of the scaled path within $K\sqrt v$ of the line. Here $a>0$
and $K<\infty$ are fixed at given $R,\eta$ and error tolerance. The
test is measurable by maximizing an order statistic of continuous
distances over the compact line parameters.

The conditional probability of this test from scaled start $x$
is bounded below by the probability of a zero in $I$ minus
$\epsilon e^{-|x|}$, for any prescribed $\epsilon>0$, on taking
$\delta$ small and then $v$ small with suitable $a,K$. This is the
coarse conclusion of CB §2. For clarity, its local-time sums yield
$a'/\sqrt v$ close left endpoints uniformly on small lines on a hit
outside small probability, by first choosing a small local-time
threshold. Discard large increments on at most half these cells
using predictability on a line net of mesh $v$, with exponentially
small failure in $1/\sqrt v$ against polynomial net size. Enlarge
the endpoint tolerance to pass back to all lines. This part requires
only $v\to0$. Compactness gives uniformity in $s,r$ and bounded $x$,
and the zero probability has Gaussian tails in $x$.

Consequently CB §§3–4 give the same lower bound for the integrated
test on good blocks as for their integrated fine test. In detail,
use the rounded level of the chord with rounding tolerance $\delta/2$
as there. A positive test requires a visit near that level (use
the zero line), so the centered integral divided by $\sqrt r$ and
multiplied by $\sqrt\tau$ satisfies LC Lemma 2 with constant $C_R$
for $K\sqrt v\le1$. Its mean has the required **lower** bound by
integrating the preceding estimate. For the subdivision argument
one needs a crude fourth moment bound at arbitrary subdivision depth.
On good blocks positivity implies a visit within $2\sqrt\tau$ of
the chord. Such block counts obey LC Lemma 3(c) with the same
normalization, by its proof enlarging the rounded strip from one to
three. Equivalently one can bound only the negative part of the
deviation from the target by the target itself on deep subdivisions.
Bad leaves are omitted as in CB. Thus after division by
$\ell\sqrt A$ the limiting lower bound tends to $2c\kappa$ as
$\epsilon,\eta\downarrow0$ at fixed $R$ and then $R\to\infty$,
using the same energy localization, kernel and local limit as CB.
Here $v\to0$ and $A\to0$ suffice for those steps.

Subtract starts with a positive test on a good block but no selected
knot in the window. In such a window the chord itself is an eligible
line. For a prescribed candidate let $N$ count all whole coarse
cells inside one edge with both endpoint residuals bounded by
$K\sqrt u$ and midpoint at least $\eta A$ from both edge ends.
Conditional on candidate values and all coarse grid values these
midpoints are independent normals of variance $u$ with mean within
$K\sqrt u$ of the chord. Each gives a strict split with probability
at least
$$
p=c_{K,\eta}\min(1,A^2/\sqrt u)
$$
by the split strip of half-width at least $\eta^2 A^2/2$.
Only cells with no candidate knot in their interior are used.
Thus $Y=pN$ satisfies (4), even though the rounded level and good
blocks need not be measurable on the coarse skeleton.

Each subtracted start uses at least $a\sqrt{\tau/u}$ counted cells,
and one cell covers at most $A$ starts in measure. The normalized
expected subtraction is therefore at most, in the long interval limit,
$$
\frac{CAJ}{\ell\sqrt A\,p a\sqrt{\tau/u}}
\le C_{R,\eta,\epsilon}\big(\sqrt{u/w}+D^{-2}\big).
$$
Here $u=w^{5/2}$. This tends to zero before the auxiliary tolerances
are removed, proving the first limit in (2).

## 3. Return windows with many trials

Set $A=DH$. The corresponding normalization of window measure is
$M\sqrt A$. Counting all returns instead of selected knots gives
$\mathbb E\min(A,K)/\sqrt A\to2c$ by the Borel tail. We show that
windows containing a return but no selected knot cost $o(M\sqrt A)$
in expectation in the stated limits.

Fix $0<\eta<1/6$. Outside expected measure $O(\sqrt\eta M\sqrt A)$
we may require a return in the relative interval
$[\eta A,(1-2\eta)A]$ of the window. Indeed the starts seeing a
return in either end strip have measure bounded by sums of
$\min(2\eta A,K_i)$ plus boundary strips of length $O(A)$, negligible
as $M\to\infty$. Take the first such middle return and ask for
$b=\lceil\gamma\sqrt A\rceil$ further returns within $\eta A$.
Failure costs at most
$$
M\mathbb E\min(A,K)\Pr(T_b>\eta A)+O((b+1)A).
$$
For a specified first return the possible starts have measure at
most the preceding gap truncated at $A$, independent of the next
$b$ gaps. The last $b$ returns can be discarded. By truncation
$\Pr(T_b>\eta A)\le Cb/\sqrt{\eta A}$. For fixed $\eta$ this error
can be made small with $\gamma$.

It remains to bound the number $Z$ of returns at distance at least
$\eta A$ from both ends of their selected edge. Every remaining missed
window contributes at least $b$ such returns, each used on a set of
measure at most $A$. It suffices to show $\mathbb E Z=o(M)$.

Put $d=\min(D,\sqrt h)$, $h'=h/d$, $H'=(h')^2$. Apply the rotation
lemma RF (7) at $H'$, with exceptional phase measure at most any
fixed $\xi>0$. This follows from its proof by shrinking its rational
exclusion parameter and then increasing its strip constant $B$.
The expected number of exceptional returns is at most $\xi(M+1)$
by uniformity of $U$ given the gaps. No conditioning on selection
is used for this bound.

For a candidate surviving all splits, at a nonexceptional such
return $t$ its edge length $k$ must satisfy $k\le2/(z\eta A)$,
since otherwise the split strip there has width above one. Hence
by RF (1) its rational slope satisfies
$$
|\alpha-(U-zt)|\le1/(2k)+zk/2\le3/H'
$$
for large $D$. For $1\le l\le\lfloor H'\rfloor$, the strip at $t+l$
has width at least $z(\eta A-H')^2>2B/h'$ eventually, since
$zA^2=D^2/h$ and $d\le D$. Thus RF §4 applies with $h',H'$:
a profitable split occurs with probability at least $p_\xi>0$
within the next $r'=\lceil C_\xi h'\rceil$ gaps and rank distance
$H'$, also conditional on the prescribed returns. Indeed the first
hit prefix is multiplied by $u_{j-t-l}/u_{j-t}\ge1$ for right end
$j$, with $u_i$ the renewal probabilities. Edges violating the
length condition fail immediately at such a return.

For each candidate scan as in RF §5, starting tests at nonexceptional
returns with the required margins, skipping the tested gaps and
stopping at the edge end if earlier. Each test accounts for at most
$r'+1$ eligible returns. Conditional survival with at least $n$ such
returns therefore has probability at most
$(1-p_\xi)^{\lfloor n/(r'+1)\rfloor}$. This uses stopping returns
inside each prescribed renewal bridge, without conditioning on the
number of gaps. By (4) the expected eligible count is at most
$C_\xi(r'+1)M/h+o(M)$, including the discarded rank event since
$Z\le M+1$. Divide by $M$, let $d\to\infty$, and then $\xi\to0$.
This gives the asserted bound on $Z$. Now send $\gamma$ and then
$\eta$ to zero, proving (2).

## 4. The remaining comparison

By (1) both families are tight on $(0,\infty)$ with bounded mass.
For any weak subsequential limit, (2) holds for its profile as
$D\to\infty$ by diagonal selection at each fixed $D$, choosing the
mesh small enough also for $Dw\to0$. Secants then give the stated
tail asymptotics for the limit, irrespective of possible atoms.

At the other end, for $0<D<1$,
$$
0\le\lambda((0,\infty))-P_\lambda(D)
\le C/(1+\log(1/D)).
$$
Thus it would suffice to match $P_{\mu_u}(D)$ and
$\kappa P_{\nu_z}(D)$ in the limit along independent $u,z\downarrow0$
for a sequence of fixed $D\downarrow0$. The triangle inequality gives
the same comparison for the totals, and independence of the two
parameters then gives convergence of each by the Cauchy criterion.
No differentiation at zero is needed. The long-duration formula (2)
alone cannot give this matching. Adding a smooth density on $(1,2)$
preserves both tail conclusions and changes the total. The selection law at
bounded microscopic durations remains open.

## 5. Absolute continuity on bounded duration intervals

One can also exclude atoms and singular parts of any weak limit in
§4. This allows testing ordinary tails at **every** fixed positive
duration in a subsequence. The point requiring care is concentration
of the return rotation near rational slopes.

Fix $0<a<F<\infty$ and a finite union $E$ of open intervals in
$(a,F)$ of total length $e<1$ and $N$ components. Count transitions
with previous scaled duration in $[a,F]$ and next duration in $E$.
In the Gaussian extension estimate of §1, the sum over these next
edges, including all factors of the weight, is at most
$C_{a,F}(e+Nu/w)$ by counting mesh points.

For returns let $i$ be the starting rank of the previous edge,
$V=U-zi$ modulo one, and $\alpha$ its rational slope. By free rounding
$$
\|V-\alpha\|_{\mathbb Z}\le C_{a,F}/H.
$$
Fix $0<\delta<1$. Exclude $V$ within
$C_{a,F}/H+2/(qh)$ of any rational $p/q$ with $1\le q<\delta h$.
Even enlarging these neighborhoods by $zaH$ on either side, their
total circle measure is $O_{a,F}(\delta)$ by summing over denominators.
Outside the exclusion, Dirichlet approximation with bound
$\lfloor h\rfloor$ yields a reduced $p/q$ approximating $\alpha$
within $2/(qh)$ with $\delta h\le q\le h$. A possible next length $l$
must have $\|l\alpha\|_{\mathbb Z}\le 2F^2/h$ by RF (2). In any
consecutive $q$ indices there are only $O_F(1)$ such hits by comparison
to a translated $q$-grid within $2/h$. Each hit allows at most one
increment for large $h$. Since $u_l\le C_a/h$, the weighted extension
sum for $l/H\in E$ is at most
$$
C_{a,F}(e/\delta+N/h).
$$

The expected number of excluded previous starts in the optimum is
$O_{a,F}(\delta)(1+M/h)$. Indeed these starts are separated by
$aH$, so count half-open boxes of length $aH$ containing a return
and having phase at the box origin in the enlarged exclusion.
Given the gaps each occupied box meets the phase test with probability
$O_{a,F}(\delta)$. The expected number of occupied boxes is
$O_a(1+M/h)$. The number of gaps above $aH$ has mean $O_a(M/h)$,
and between these gaps each run visits at most two plus its total
length divided by $aH$ boxes. Use the truncated first moment.
This argument allows selection depending on the phase.

Now multiply the candidate weight of §1 by $1/\sqrt e$ **per counted transition**
with nonexcluded start. For fixed $\delta$ and sufficiently
small $e$ depending on $a,F,\delta$, then sufficiently fine resolution
depending also on $N,e$, the extension sum remains at most $3/4$.
Jensen as in §1 bounds the normalized expected number of these
transitions by $C/\log(1/e)$. To avoid any issue with the first
edge or preceding durations outside $[a,F]$, count the former once
and charge the latter to their own tails in (1). Consequently for
any fixed open finite union $E$ as above every weak limit $\lambda_*$
satisfies, for $a<1<F$,
$$
\lambda_*(E)\le C/\log(1/e)+C_{a,F}\delta+
 C/(1+\log(1/a))+C/\sqrt F
$$
by the open set inequality. A compact Lebesgue null set in $(a,F)$
has such covers of arbitrarily small length. Let $e$ and then
$\delta$ decrease to zero, then expand $(a,F)$ to $(0,\infty)$.
Inner regularity proves absolute continuity.
