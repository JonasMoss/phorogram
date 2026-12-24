# Exact results for the continuous greedy tree on a finite root

These are paper arguments for the actual best-cut rule. They give a small-root asymptotic, a finite-depth error bound and a deterministic integral representation at every root length. They do not decide constancy of the large-root limit. No large-scale entrance assumption is needed until the last paragraph.

Use $C(L)$ from the [periodicity study](greedy-period.md), expected loss per unit length for standard Brownian motion on $[0,L]$. Write $C_d(L)$ for the same quantity when only $d$ generations are allowed. The unsplit bin has depth zero.

## Geometric error bound for all paths

For an affine target let $R_d$ be the total remaining greedy improvement after depth $d$, measured in total cost units. The [factor-two lemma](greedy-refinement.md) on each current bin gives
$$
 R_d\le 2(R_d-R_{d+1}).
$$
Indeed each further finite tree refines those bins, and the bound passes to the limit since the costs decrease. Thus $R_{d+1}\le R_d/2$. Root mass error cannot be reduced, so
$$
 0\le C_d(L)-C(L)\le 2^{-d}L^2/12.
$$
The corresponding inequality holds pathwise. In particular, for $L=2^{j+s}$ with $0\le s\le 1$, $d=2j+r$ makes this error at most $2^{-r}/3$, independently of $j$.

## The small-root coefficient is exactly $1/60$

For the continuous Brownian greedy tree,
$$
 \boxed{\displaystyle C(L)=1/L+L^2/60+o(L^2)\quad (L\downarrow0).}
$$
The $1/L$ term is the unavoidable mass error. Of the remaining unsplit cost $L^2/12$, four fifths disappears in the limit, even though the relative noise becomes arbitrarily large.

**Rescaling.** Subtract the root chord, which leaves all decisions unchanged. After dividing the remaining total cost by $L^3$, the problem on $[0,1]$ has bin cost
$$
 \ell^3/12 + \alpha^2(\Delta B)^2/\ell,\qquad \alpha=L^{-3/2},
$$
where $B$ is a standard Brownian bridge. Fix the same continuous bridge path as $\alpha\to\infty$. Let $U_\alpha$ denote the limiting total cost in these units. Then $0\le U_\alpha\le1/12$ and $C(L)=1/L+L^2 E U_\alpha$.

**Pathwise limit.** For every continuous bridge for which the indicated maximizing splits are taken,
$$
 \lim_{\alpha\to\infty} U_\alpha=\frac1{12}\sum_{J}|J|^3 ,
$$
where $J$ runs over the components of $\{B\ne0\}$. Here are details addressing the residual passed to child intervals.

From any sequence $\alpha\to\infty$, extract a subsequence on which all finite-depth endpoints, split indicators and scaled endpoint heights $\alpha B(x)$ converge. After stopping, carry the same bin forward with an empty sibling. The heights are bounded because the cost never exceeds $1/12$, hence $\sum(\Delta(\alpha B))^2/\ell\le1/12$ at every generation and Cauchy–Schwarz controls the height from the left endpoint. All limiting endpoints are zeros of $B$.

Claim by induction that **even the scaled heights converge to zero**. This holds at the root. On a bin $[a,b]$ of length $\ell$, at a candidate $x$ the gain is
$$
 A(x)-N(x)=\ell (x-a)(b-x)/4-
 \frac{\ell}{(x-a)(b-x)}\big(\alpha B(x)-\operatorname{chord}_{[a,b]}(\alpha B)(x)\big)^2.
$$
Suppose the limiting bin has positive length and an interior zero $z$. Testing at that same $z$ on all sufficiently late bins gives $N(z)\to0$ by induction. Hence the limiting best gain is at least the maximum limiting $A$ over zeros. The selected point converges to a zero, so its limiting $A$ cannot exceed that maximum. This forces both equality and $N\to0$. The scaled height there tends to zero. When there is no interior zero or the limiting bin collapses, any selected split has $A\to0$ and $0\le N\le A$, giving the same conclusion. A carried bin introduces no new height.

Thus at any fixed depth the scaled mass penalties disappear, by summing the $N$'s over the finitely many splits, including those with shrinking children. The limiting partition simply splits at a zero maximizing $A$ whenever an interior zero exists. Its limiting sum of cubed lengths as depth increases is $\sum_J|J|^3$. Indeed
$$
 \sum_I|I|^3=6\int_{0<s<t<1}(t-s)\mathbf1\{s,t\text{ in the same bin}\}\,ds\,dt.
$$
Almost every pair with an intermediate zero $z$ is eventually separated. Otherwise every generation on that branch would remove bias at least $(t-s)(z-s)(t-z)/4>0$. Pairs in the same excursion remain together. The geometric bound above in rescaled units, $2^{-d}/12$, permits passage to infinite depth uniformly in $\alpha$. Every extracted subsequence gives the same result.

**Mean.** A standard bridge has the law of $(1-t)W(t/(1-t))$. Reflection for Brownian motion gives the probability of no zero between $s$ and $t$ as
$$
 p(s,t)=\frac2\pi\arcsin\sqrt{\frac{s(1-t)}{t(1-s)}} .
$$
Indeed, conditioning at $u=s/(1-s)$, survival to $v=t/(1-t)$ is $2\Phi(|W(u)|/\sqrt{v-u})-1$. Averaging is the angular probability $\Pr(|Z_1|\sqrt u>|Z_2|\sqrt{v-u})$ for independent standard normals. Integrating by parts in $s$ gives
$$
 E\sum_J |J|^3=6\int_{s<t}(t-s)p(s,t)\,ds\,dt
 =\frac3\pi\int_0^1\frac{ds}{(1-s)\sqrt s}
   \int_s^1(t-s)^{3/2}\sqrt{1-t}\,dt
 =\frac3\pi\,{\rm B}(5/2,3/2){\rm B}(1/2,3)=\frac15 .
$$
Dominated convergence now gives the stated coefficient.

The same reasoning gives the first-generation mean gain in these units as $1/(6\pi)$ in the limit. Indeed the survival probability of the best bias gain at a bridge zero above $a(1-a)/4$ is $1-p(a,1-a)$ for $0<a<1/2$. Integrating the tail by parts gives $(2\pi)^{-1}\int_0^{1/2}a/\sqrt{1-2a}\,da$. Thus one split captures $5/(2\pi)$ of the limiting total improvement.

For $g(L)=C(L)-1/L$ and $d(t)=g(2^t)-g(2^{t-1})$ this proves $d(t)\sim 4^t/80$ as $t\to-\infty$. It controls the shape of the low end of the Fourier integral but does not force the other scales to reinforce it.

## A deterministic integral for arbitrary finite roots

One can integrate the exact gain of a specified generation using only **one branch at a time**. Its ancestors impose barriers on the child bridges. Treating those bridges as independent unconstrained Brownian bridges after selecting a cut would give a different algorithm.

Return to physical length $L$ and standard Brownian increments. Use a Brownian bridge from 0 to 0, since root noise adds separately. The construction uses the fixed-root sharp contact and uniqueness properties in [section 3 of the risk draft](greedy-risk.md). Every selected cut is almost surely a strict local minimum or maximum with nonzero chord residual. Subtracting the Brownian chord preserves sharp contacts. The countable deterministic dyadic grid points are almost surely never such extrema.

### Barrier associated to one cut

Let $h$ be the chord on $[a,b]$, $\ell=b-a$, $p(x)=(x-a)(b-x)$. At a purported maximizing cut $(t,z)$ with height $z$, compute
$$
 m=\ell p(t)/4-\ell(z-h(t))^2/p(t),\qquad
 \sigma=\operatorname{sign}(z-h(t)).
$$
Keep only $0<m<\ell^3/16$, $z\ne h(t)$. The condition of no better cut on this bin is exactly
$$
 \sigma(W(x)-h(x))\ge\frac12\sqrt{p(x)\big(p(x)-4m/\ell\big)}
 \quad\text{on }\{x:p(x)>4m/\ell\}.
 \tag{1}
$$
Indeed the gain inequality gives the absolute-value version and this open set is a single interval containing $t$, where the sign cannot change. The selected point is a local minimum for $\sigma=+1$ and a local maximum for $\sigma=-1$. For a terminal test of no split use (1) at $m=0$ and sum over either sign. Those two events are disjoint. In particular a bin sharing an original Brownian endpoint never stops, by oscillations there, and a stopped bin must have both endpoints minima or both maxima, by their sharpness.

### Branch integral

Use a word $w$ of length $r-1$ in left and right. The desired variable is the gain of its node at generation $r$, taken as zero if the branch stopped earlier or at that node. Introduce $r$ candidate pairs $(t_i,z_i)$ in **ancestral order**. The first bin is $[0,L]$, and after each cut the next bin is specified by the next letter. Integrate only over interior times in these respective bins. Endpoints determine the chords, and each pair must pass the positive-gain test above. Impose (1) for every pair on the entire corresponding bin, including portions outside the branch.

Here is an integral $I_{r,N}(w)$ increasing to the desired expected gain. Divide $[0,L]$ into $2^N$ equal cells. Keep only configurations with the $r$ times in distinct cell interiors. For each occupied cell $[u,v]$, write $x,y$ for its endpoint heights and $(t,z,\sigma)$ for its candidate.

1. Integrate all $dt_i\,dz_i$, and integrate Lebesgue measure over the unknown heights of distinct occupied cell endpoints, with root endpoint heights fixed at zero.
2. A gap between occupied cells, or between such a cell and an outer endpoint, contributes the free heat kernel $p_\tau(y-x)=(2\pi\tau)^{-1/2}\exp(-(y-x)^2/(2\tau))$ for elapsed time $\tau$ and endpoint values $x,y$. Multiply by the bridge probability of satisfying all imposed barriers in that gap. Omit zero-duration gaps with shared endpoint.
3. For each occupied cell set $a'=\sigma(x-z)$, $b'=\sigma(y-z)$. Require $a',b'>0$. Insert
$$
 2\,\frac{a'}{t-u}p_{t-u}(a')\,\frac{b'}{v-t}p_{v-t}(b').
 \tag{2}
$$
Multiply by the barrier survival probabilities on both pieces of this cell. On each piece start at $(t,z)$ going outwards in time (backwards on the left), with height process $z+\sigma R$. Here $R$ is the radial part of a three-dimensional Brownian bridge from the origin to $(a',0,0)$ or $(b',0,0)$ over the corresponding duration. Use the original time coordinate when evaluating (1).
4. Multiply by the last gain $m_r$ and divide by $p_L(0)$, the density conditioning the root endpoint. Integrate the product of all factors.

All survival factors are deterministic kernels. One definition without path sampling is a decreasing limit of Gaussian integrals enforcing the inequalities on finer nested dyadic meshes within each piece. Use ordinary one-dimensional bridges for the gaps and the indicated three bridge coordinates in step 3. Continuity and the open domain of each barrier give exactly the desired probability. This also verifies measurability in the integration variables. The dimension of the outer integral grows linearly in branch depth, although evaluating the inner kernels accurately may be costly.

### Why the formula counts the selected paths exactly

For Brownian motion starting at $x$, the joint density of minimum time $t$, minimum value $z$ and endpoint $y$ on $[u,v]$ is (2) with $\sigma=1$. Conditional on these data the reversed pre-minimum and forward post-minimum pieces above $z$ are independent three-dimensional Bessel bridges. The sign-reversed statement gives maxima.

For detail, the killed kernel on the positive half line is $q_s(a,b)=p_s(b-a)-p_s(b+a)$. Its inward derivative at $b=0$ is $2a p_s(a)/s$, twice the first-passage density. Hit level $z$ for the first time at $t$, then require that the future stay above $z-\varepsilon$. This multiplies the first-passage density by $q_{v-t}(\varepsilon,y-z+\varepsilon)$. After division by $\varepsilon$ the limit gives (2). This identifies the true minimum and time by integrating against continuous test functions in $z,t,y$ with compact support away from the boundaries. On each path the relevant levels run from its minimum to that minimum plus $\varepsilon$, and first hits converge to the unique minimum time. The same calculation inserting finitely many intermediate observations gives on each side products of killed kernels, with a boundary derivative at the minimum. Dividing by the side's total derivative gives the bridge law of the radial process, whose transition density is $(b/a)q_s(a,b)$ for $a,b>0$ by radial Gaussian integration. The ratios telescope under bridge conditioning. This proves the conditional decomposition by finite-dimensional distributions. For fixed endpoints divide by the free endpoint density, applying the same calculation with bridge densities.

For each assignment of distinct cells and extremum types, condition on their boundary values. Independent Brownian bridges fill the pieces. Formula (2) enumerates the extrema of those types, with the remaining barriers imposed conditionally by the stated kernels. Summing over assignments is equivalent to integrating the pairs as above with their required signs. Although each cell has both types of extrema, at most one configuration for the word can satisfy all tests almost surely. This follows inductively from uniqueness of the positive maximum and then the prescribed child choices. Thus the integral counts precisely the gain on paths for which every selected cut along the word is the required extremum on its dyadic cell and these cells are distinct. This condition increases with $N$, and eventually holds for every finite list of selected sharp extrema off dyadic boundaries. No derivative of a moving wall is needed.

There is also a normalization check with an error bound for cell localization. Replace $m_r$ by 1 to obtain the probability for a successful $r$-split word with localized extrema. Add the probabilities of stopping after $j$ successful splits, $0\le j<r$, calculated with just those $j$ pairs, the corresponding prefix choices and one terminal no-split barrier on the next bin. Include both possible terminal signs. Call the sum $H_{r,N}(w)$. These cases are disjoint and $H_{r,N}(w)\uparrow1$. The omitted expected gain for the word is at most
$$
 (L^3/16)(1-H_{r,N}(w)).
$$
This estimate assumes exact kernel integrals. It is not a bound on an additional numerical approximation to those integrals.

### The profile

Putting the generations together yields
$$
 C_d(L)=1/L+L^2/12
 -L^{-1}\sum_{r=1}^d\ \sum_{w\in\{\mathrm{left},\mathrm{right}\}^{r-1}}
 \lim_{N\to\infty} I_{r,N}(w).
$$
Under the proposed large-root limit, $P(s)$ is therefore the limit of these deterministic quantities at $L=2^{j+s}$, $d=2j+r_j$ for any integers $r_j\to\infty$. No mesh assumption on the candidate cut locations is required. This representation does not supply a rate for finite-root convergence to $P$, nor a sign for a nonzero Fourier mode.
