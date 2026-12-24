# Finite certificates for the AMISE profile and a strict efficiency gap

Paper arguments for **unrestricted** greedy splitting. Use standard Brownian motion and [the linear risk draft](greedy-risk.md). Let $C(T)$ denote expected final cost per length and $C_*$ the [free-knot oracle constant](brownian-constant.md).

* The enclosures below hold for every dyadic enlargement without assuming a limit. With the [entrance proof](greedy-entrance-audit.md) they can be made arbitrarily tight, uniformly in phase. This gives a terminating search for a proof of nonconstancy **if** there is any ripple. The computation can be enormous.
* Independently of the entrance proof, $\liminf_{T\to\infty} C(T)>C_*$. Every phase pays a positive price for an early commitment. The proof gives no useful numerical size for that price.

We have not separated two phases or proved equality.

## 1. Deterministic truncation

On a continuous path $W$ write
$$
V(I)=l^3/12+(\Delta_I W)^2/l,\qquad
D_I(u)=lu(l-u)/4-lR(u)^2/[u(l-u)],
$$
where $l=|I|$ and $R$ is the path minus its chord. Let $V_d$ be the sum after $d$ generations and $V_\infty$ its decreasing limit. Allow staying put or taking any tied interior cut at zero best gain. By the [factor two lemma](greedy-refinement.md), all possible further gain in a generation-$d$ leaf is at most twice the next greedy gain there. Apply this to every finite later generation and pass to the limit. Thus
$$
0\le V_d-V_\infty\le 2(V_d-V_{d+1}),\qquad
\boxed{V_d-V_\infty\le 2^{-d}l_{\rm root}^3/12}.
$$
Indeed each generation halves the remaining gain, initially bounded by the root bias since mass energy never decreases. A zero-gain tie cannot alter final total cost.

## 2. Brownian bounds

Extend the path to the whole line. Put
$$
H_x=\sup_{y\ne x}\frac{|W(y)-W(x)|}{1\vee|y-x|},\qquad B_x=(4+24H_x)^2.
$$
Reflection on $[0,1]$ and time inversion on $[1,\infty)$ on both sides give $\Pr(H_x>u)\le 8 e^{-u^2/2}$ (use $4\bar\Phi(u)\le2e^{-u^2/2}$ on each piece). Thus $EH_x^4\le64$ and $\|B_x\|_2\le K=6000$.

For **every** root of length at least one containing $x$, the final marked cost $Y(x)$, the limit of $l^2/12+(\Delta W/l)^2$ on its nested bins, is at most $B_x$. A parent of length $l\ge1$ containing $x$ has slope bounded by $2H_x$ and oscillation $O\le 2lH_x$. Comparing with the midpoint, if $l>32H_x$ the best gain is positive and the best cut lies within $4O/l\le 8H_x<l/4$ of the midpoint. Once a parent has length between 1 and $4+32H_x$, subsequent slopes have magnitude at most $2H_x+(4+32H_x)/2$ by the sibling-length bound in the draft. Such a parent is reached by balance. These estimates give the majorant. The integral of $Y$ is $V_\infty$ by dominated convergence on each fixed root, using the initial slope plus half the root length. The majorant concerns final cost, not early generations.

For a fixed nominal dyadic subinterval of length $L\ge512$ in a root $T=2^j L$, follow its prescribed left/right word. Put
$$
\delta(l)=256\sqrt{\log(l)/l},\qquad p_L=4L^{-6}/63 .
$$
Except on an event of probability at most $p_L$, this word exists and both actual endpoints are within $\delta(L)$ of the nominal endpoints. Require at every nominal ancestor of length $l=2^i L$, $1\le i\le j$, oscillation at most $8\sqrt{l\log l}$ on that ancestor enlarged at each end by $\delta(l)$. The window length is at most $4l/3$. Reflection from its left end gives failure probability at most $4l^{-6}$ since oscillation is at most twice the maximum absolute increment. Sum along the word only.

Induct from zero initial errors. The actual length $r$ satisfies $r\ge2l/3$. Its midpoint has positive gain since $O<r^2/8$. Every maximizing cut lies within $4O/r$ of that midpoint by comparing the lost bias gain $r\,(\text{displacement})^2/4$ to $4O^2/r$. Hence the error of the new endpoint from the nominal midpoint is bounded by
$$
\delta(l)+48\sqrt{\log l/l}<\delta(l/2).
$$
Use $\sqrt{2(1-\log 2/\log l)}>1+48/256$ for $l\ge1024$. No independence of the word's actual path and its selection was invoked.

## 3. A bracket for arbitrarily large roots

On a nominal cell $[0,L]$ allow **all** starting intervals $[a,b]$ with $|a|,|b-L|\le h$, where $\delta(L)\le h\le L/8$. Use a single Brownian path on the enlarged window. Let $A_d,U_d$ be the minimum and maximum of $V_d$ over starting intervals and greedy ties. Put $e_d=2^{-d}(L+2h)^3/12$. Then for all integers $j\ge0$,
$$
\boxed{
\frac{E A_d-e_d}{L}-K\sqrt{p_L}
\ \le\ C(2^j L)\ \le\
\frac{E U_d}{L}+K\big(2h/L+\sqrt{p_L}\big).
} \tag{1}
$$
For the lower bound sum the full terminal costs of the successful cells. These are disjoint subtrees. On a failed cell the lost lower bound $(A_d-e_d)_+$ is bounded by the final cost on its *nominal* interval, hence by the integral of $B_x$ there. Apply Cauchy–Schwarz. For the upper bound charge the successful cells at most $U_d$ each. All missing positions lie in failed nominal cells or within the inside edge strips of width $h$ in successful nominal cells. Use $B_x$ again and integrate. Stationary increments suffice for taking expectations.

### Why the width tends to zero

Take $L=2^m z$ for $1\le z\le2$, $h=256(m+1)2^{-\lfloor m/2\rfloor}$ for sufficiently large $m$, and $d=4m$. The width in (1) tends to zero uniformly in $z$.

Mark a uniform point on the **nominal** interval independently. Missing or extra strips contribute $O(Kh/L)$ by Section 2. Use the nominal grid and the same Brownian motion for both trees. In the scaled error recursion (5) of the risk draft replace $3/4$ by $q=9/16$ by enlarging the constant. Indeed $d_{\rm cut}^2\le C M_k^2(1+e_k+d_{\rm cut})$ implies $d_{\rm cut}\le e_k/8+C'M_k^2$ for $M_k\ge1$. The initial error $Lh=O((m+1)2^{m/2})$ contributes at level $k$ at most
$$
C(m+1)2^{m/2} q^{m-k}\le C'(k+1)2^{k/2}.
$$
At every high level use this bound plus the original geometric random envelope. Physical errors are $O((k+1)2^{-k/2})$ except on a summable tail of exceptions. The chance of a wrong half choice at the mark is bounded by a summable $O((k+1)2^{-3k/2})$ plus those exceptions. The induction in Section 4 of the draft applies since the allowed error there for the deterministic recursion is a tenth of squared nominal length.

Take $k_0=\lfloor m/10\rfloor$. Throughout $k_0\le k\le 2k_0$ the initial contribution tends to zero exponentially, by the **left** side of the bound above. The original random envelope has all fixed moments uniformly bounded. Thus except with probability tending to zero both branches follow the nominal bits with scaled errors at most $(2^{k_0}z)^{1/100}$ throughout the block. The [coupling of Sections 2–4](greedy-entrance-audit.md) gives exact common endpoints at the bottom with probability tending to one. Even if the perturbed root is chosen using the whole path, after agreement the nominal tree has unique positive splits almost surely. Use strict stopping for both trees, which costs nothing in total at ties. The expected marked costs coalesce by $B_x$. Apply this to both extremizing choices at depth $d$, continuing greedily thereafter. Their depth errors divided by $L$ vanish by Section 1. This proves the width assertion.

## 4. Turning (1) into finite arithmetic

This section specifies one exhaustive algorithm, not a recommended numerical implementation. For fixed $m$ cover $1\le z\le2$ by closed rational intervals. For each such interval use the minimum and maximum of $V_d/L$ also over $z$ in that interval, **before** expectation. Use worst-case deterministic pads in (1). All paths may be realized on the same fixed window $[-h,2^{m+1}+h]$.

A full binary depth-$d$ tree can encode stopping by repeating one interval and giving the other length zero. Carry endpoint heights and assign zero gain to a degenerate split. Require each gain to be nonnegative and at least every interior candidate gain. For an interior chosen cut require the exact gain formula. Require coincident endpoints to have identical heights. Use root cost minus the sum of gains as output. For a fixed continuous path this is a compact feasible graph in the tree coordinates, also under uniform path convergence. Indeed nonnegative gains are bounded by the bias gain which vanishes at degenerate cuts. Every fixed interior competitor persists along convergence. This proves attainment and permits measurable choices (compact sections of a Borel graph, or successive coordinate minimization). Hence for fixed $m$, as the parameter intervals shrink to a single point the extrema converge to those at the point. Dominated convergence applies by the unsplit bound below. By compactness, once all pointwise widths at this $m$ are below a tolerance with strict uniform slack, sufficiently small parameter intervals work too.

Here are explicit outer approximations to each expectation.

1. Anchor the Brownian path at the left end of the fixed window of length $D$. On a regular mesh of $N$ cells round each nodal height into bins of width $\le N^{-1}$ within $[-N,N]$. Use rational representatives and their interpolant $w$. All finite box probabilities are computable by Gaussian integration to arbitrary absolute precision, for example by interval subdivision on each compact box. The probability of overflow or of deviation from $w$ by more than $\eta=N^{-1}+N^{-1/4}$ is at most
$$
p=4 e^{-N^2/(2D)} + 2N e^{-2\sqrt{N}/D}
$$
by reflection and the Brownian bridge maximum law. Take fourth-power $N$ for rational $\eta$.
2. On each box allow any knot heights within $\eta$ of $w$. For each potential interior competitor require the chosen gain to be at least the gain for **some** height within its band, using the proposed endpoint heights. This necessary condition is enough. Keep outputs nonnegative. All constraints use only real polynomial inequalities after splitting cases and clearing positive denominators. Quantifier elimination gives certified bounds on infima and suprema, including when only approached. If infeasible, use zero for that box. The true path is covered whenever there is no exception.
3. For fixed $m$, $0\le V_d/L\le c(1+\sup|W|^2)$ for a computable $c$ by the unsplit bound, since root length is between $L/2$ and $2L$. For instance take $c=10(2^{2m+2}+1)$. On exceptional paths add $c(1+\sqrt{E\sup |W|^4})\sqrt p$ to the upper expectation, using $E\sup|W|^4\le32 D^2$ by reflection. Subtract $c(1+(N+2)^2)p$ from the lower expectation to cover spurious box contributions. Round all arithmetic outwards.
4. Along any path eventually covered, compactness gives convergence of these box extrema to the exact extrema for that parameter interval. Indeed every converging sequence of candidate trees has in the limit the true heights by uniform approximation. At a fixed interior competitor the existential height converges to the true height too. Conversely each exact tree remains feasible. Borel–Cantelli and dominated convergence apply, since even on the rounded boxes the height bound can use $\sup|W|+3$. Vanishing arithmetic tolerances can be imposed on the final sum.

Enumerate all resolutions, interval refinements and $m$ by dovetailing, without waiting for any single $m$ to work. There will be finite covers with maximum width below any prescribed positive tolerance. The largest lower endpoint minus the smallest upper endpoint gives a lower bound for the range (truncate at zero). The largest upper minus smallest lower gives an upper bound. Hence the oscillation of $P$ is a computable real. Testing for strictly positive range terminates if it is positive. An arbitrarily small upper bound alone cannot certify zero. For the linear density the Fourier multipliers in Section 1 of the risk draft never vanish, so this is also a test for failure of a unique AMISE constant.

## 5. Strict inefficiency at every phase

Here is a consequence requiring neither a phase theorem nor computation of the enclosures. On a unit root draw the continuous trapezoid $w$ equal to zero outside $[1/4,3/4]$, equal to $0.06$ on $[0.254,0.746]$, with linear ramps. At the midpoint the gain is
$$
1/16-4(0.06)^2=0.0481.
$$
Outside the plateau even the bias gain is at most $0.254(1-0.254)/4<0.0474$. Any greedy first cut therefore incurs **mass energy alone** of at least $4(0.06)^2=0.0144$. This energy cannot decrease under any further subdivision. Yet the partition cutting at the two quarters costs only
$$
(2/4^3+1/2^3)/12=5/384<0.0131
$$
including both terms. These are strict inequalities. By uniform continuity away from zero denominators there is a fixed $\eta>0$ such that on any interval whose endpoints differ from 0 and 1 by at most $\eta$, and any path within $\eta$ of the template (extended by zero), the same two fixed cuts beat every refinement of the first greedy cut by at least $0.0005$. Indeed the bias-only exclusion outside the plateau is uniform up to the endpoints. On the plateau the chord changes by at most the uniform path error. The [rational arithmetic check](../sim/greedy/check_amise.py) verifies these inequalities for $\eta=10^{-5}$.

A positive probability at one root is insufficient. We show this pattern occurs with probability bounded below at **each nominal cell** of a suitable fixed large scale, however many ancestors it has. Choose $L_0$ large and write $T=2^j L$, $L_0\le L<2L_0$. Translate the nominal cell to $[0,L]$. Scale positions by $L$ and heights relative to $W(0)$ by $L^2$, multiplying all unit costs by $L^3$ when returning to physical units.

Remove the open interval $J=(L/8,7L/8)$. Use only exterior information, including both values at its ends. Require the oscillation bounds of Section 2 on the enlarged ancestor windows **restricted to the exterior**, and
$$
\sup_{[-\delta(L),L+\delta(L)]\setminus J}|W(x)-W(0)|<\eta L^2/4 .
$$
This has probability at least $1/2$ uniformly for $L_0$ sufficiently large by the same union bound and reflection. Require also $\delta(L)/L<\min(\eta,1/16)$.

Crucially, the endpoint conclusion of Section 2 still holds for **every filling** of $J$. All nominal ancestor endpoints and midpoints are outside the interior of the nominal cell. Their actual perturbations, including the perturbation of each actual midpoint before optimizing, are within $\delta(L)$. Thus the three path values controlling the midpoint penalty are exterior. The bias-only bound on every competing cut then gives exactly the same induction even if the interior heights are enormous.

Conditionally on the exterior, fill $J$ by its Brownian bridge. After scaling, the bridge about its chord has fixed duration $3/4$ and noise multiplier $L^{-3/2}$. Its chance of lying within $\eta/2$ of $w$ is bounded below by a common $p_0>0$ because the target vanishes at the bridge endpoints, Brownian bridges have full support there, and the scale parameter ranges in a compact subset of $(0,\infty)$ (use a finite subcover of open smaller balls). The chord itself is within $\eta/4$ of zero. Thus with probability at least $p_0/2$ the **actual** interval satisfies the robust example.

For each realized tree at any depth at least $j+1$, replace all witnessing subtrees by the alternative cuts. These subtrees are disjoint. Taking the oracle infimum, passing to infinite greedy depth and taking expectations gives
$$
C(T)-\frac{E\inf_{\mathcal P}\sum_{I\in\mathcal P} V(I)}{T}
\ge 0.0005\,(p_0/2)L_0^2>0 .
$$
Linearity of expectation suffices, without independence between witnesses. The oracle term tends to $C_*$, proving the claim. In particular if the [empirical phase transfer](greedy-transfer-audit.md) holds, both true-slope and fitted-slope greedy have a strict first-order efficiency gap from the oracle on the linear density, whether or not their AMISE coefficient is constant.
