# Comparing one root with three on a common Brownian path

This note addresses the [one versus three criterion](greedy-amise.md) for **unrestricted** greedy splitting. The signed asymptotic comparison is open. We can prove that the signed expectation has a definite sign at short lengths and, more importantly, that there is irreducible noise of order at least $T^{-1/2}$ in the paired cost difference, even under perfect cancellation of its expectation. The latter is a statement about the actual two trees grown on the **same** Brownian path. No phase limit is needed.

Write $V(I)$ for the final total cost on a Brownian interval, defined by decreasing limits at finite depth. At length $T$ let
$$
 X_T=V([0,T])-\sum_{j=0}^2 V([jT/3,(j+1)T/3]).
$$
Then $E X_T/T=C(T)-C(T/3)$. For small $T$ the [short-root calculation](greedy-profile-analysis.md) gives
$$
 E X_T=-2+\frac{2}{135}T^3+o(T^3).
$$
In fact $E X_T<0$ at least for $0<T\le4$. At every length, testing the first split on the best zero of the root bridge gives expected gain at least $T^3/(6\pi)$ by the same calculation. Root noise for three bins cannot be reduced, so $E X_T\le -2+T^3(1/12-1/(6\pi))<0$ on this interval.

## A lower bound on the noise in any paired comparison

There exist finite $K,T_0$ such that
$$
 \boxed{\displaystyle
 \sup_{z\in\mathbb R}\Pr\{|X_T-z|\le h\}
 \le K\,\frac{1+h}{\sqrt T},\qquad T\ge T_0,\quad h\ge0 .}
 \tag{1}
$$
Consequently $\operatorname{Var}(X_T/T)\ge c/T$ and $\inf_z E|X_T/T-z|\ge c/\sqrt T$ for a constant $c>0$. Take $h$ a sufficiently small constant times $\sqrt T$. The constants from this proof will be very small in the lower bounds.

The idea is to expose many disjoint intervals on which the two greedy trees **both** get their boundaries from the exterior. Inside each interval there are two possible Brownian configurations producing opposite signs of the local comparison. Their genuinely independent contributions survive even after coupling all the other randomness.

### Two local comparisons with strict margins

In unit coordinates compare a root nominally $[0,1]$ with three nominal roots of length $1/3$ covering it. We allow small perturbations of *all* the endpoints, including ones that do not coincide between the two trees. For this paragraph, $V$ denotes the same functional on deterministic paths. Consider two paths, extended by zero to the whole line.

* **Positive.** A trapezoid supported on $[0.335,0.665]$, constant $0.04$ on $[0.336,0.664]$ and linear on the ramps. The one-root midpoint has gain $1/16-4(0.04)^2=0.0561$. Off the plateau even bias gain is at most $0.336(1-0.336)/4<0.0561$. Thus the one-root tree incurs mass energy at least $4(0.04)^2=0.0064$ after one cut, whatever its descendants do. For thirds charge the middle root its unsplit cost $1/324$ and continue splitting the two flat outer roots three generations at midpoints. The combined upper bound is $(1+2/64)/324<0.0032$.
* **Negative.** A trapezoid supported on $[0.147,0.1865]$, constant $0.0015$ on $[1/6-0.019,1/6+0.019]$ and linear on the ramps. It lies strictly inside the depth-four dyadic bin $[1/8,3/16]$. One-root greedy therefore takes the exact first four midpoint generations. Keep this one bin unsplit in the cost bound and continue all other flat bins until depth ten. The upper bound is $1/(12\cdot16^3)+1/(12\cdot4^{10})<0.000021$. In contrast the first third's midpoint has mass penalty $12(0.0015)^2=0.000027$, less than the bias decrease $0.019^2/12$ suffered by any rival off the plateau. Thus its greedy cut incurs at least $0.000027$ in mass energy.

There is a common $\eta\in(0,10^{-5})$ such that the signed total comparisons exceed $10^{-6}$ and are below $-10^{-6}$ respectively whenever every indicated endpoint is within $\eta$ of nominal and the path is within $\eta$ uniformly of the corresponding template on $[-\eta,1+\eta]$, up to an additive constant. Indeed the midpoint exclusions have strict margins. All cuts used in the upper bounds have unique positive midpoint maximizers in the indicated templates. The finite lists of these cuts vary continuously at the templates by compactness and the bias bound near the endpoints. Continuing the trees only reduces their costs. This proof does not require continuity of the infinite tree.

### Exposing independent interiors

Choose a sufficiently large fixed $L_0$ and write $T=2^j L$ with $L_0\le L<2L_0$. There are $N=2^j$ nominal cells of length $L$ in the one-root tree at generation $j$. For the three-root tree the $3N$ nominal cells at the same generation have length $L/3$ and align in triples with the first cells. We follow **nominal words**, so every prescribed branch is labeled by its deterministic midpoint positions even if its actual ancestors moved.

In each length-$L$ cell $i$, use its own unit coordinates, dividing time by $L$ and subtracting the path's value at the nominal left endpoint before dividing heights by $L^2$. This scales costs back to physical units by $L^3$. Leave unobserved the two open intervals
$$
 (0.146,0.187),\qquad(0.334,0.666)
$$
in every cell and reveal the entire exterior. Independent Brownian bridges now fill the unobserved intervals. They contain the two supports above and avoid every nominal boundary of the $L/3$ grid.

Call a cell good if the following exterior conditions hold.

1. For the one-root word of length $L$ and the three words of length $L/3$ require the ancestor oscillation bounds of [Section 2 of the certificate](greedy-certificate.md), restricted to observed exterior points. Thus at every nominal ancestor of size $l$ the oscillation on the observed part of its $\delta(l)$-enlargement is at most $8\sqrt{l\log l}$, with $\delta(l)=256\sqrt{\log(l)/l}$. Intersect all windows with $[0,T]$.
2. On the observed part of $[-\eta,1+\eta]$ in this cell's coordinates, require absolute rescaled heights below $\eta/4$.

For sufficiently large $L_0$ the probability of goodness is at least $1/2$ uniformly in $i,T$. Indeed the ancestor failures sum to at most $4(L^{-6}+3(L/3)^{-6})/63$ by reflection as in the certificate. The second condition on the *full* extended cell already has probability tending to one by Brownian scaling. Take also $\delta(L/3)<\eta L$.

For a good cell, all four actual starting intervals exist, with endpoints within $\eta L$ of nominal, and these endpoints are **determined by the exterior**. To see the last assertion, each relevant nominal ancestor's endpoints and midpoint lie on the $L/3$ grid. Induct from the top. The actual midpoint, given the previous errors, is in the exterior. The three values there and at the actual endpoints control the midpoint penalty. The bias-only exclusion from the certificate then confines every possible maximizing cut to within $\delta(l/2)$ of the nominal midpoint regardless of the rest of the path. This entire window is exterior. Thus even the choice among these competitors uses only exterior data. Positive maxima are unique almost surely, or use a fixed leftmost rule on exceptional ties.

The four subtrees in a good cell therefore see no unobserved interval from any other cell. Conversely, the two unobserved intervals of this cell lie strictly inside its actual one-root interval and inside the union of its three actual shorter intervals. In either tree, every ancestor that could inspect their heights has already had its decision fixed by the exterior. It follows that after additionally revealing the interiors of all bad cells, the conditional total $X_T$ is a fixed remainder plus a sum of independent signed contributions $Y_i$ from the good cells. This decomposition is valid at finite depth below generation $j$ and passes to the decreasing limits for each tree separately.

In a good cell either of the templates can be approximated within $\eta$ with conditional probability at least $p>0$ uniformly. The chord over each unobserved piece has height below $\eta/4$ in absolute value. About that chord the noise is an independent standard bridge of the indicated duration multiplied by $L^{-3/2}$. Full support and compactness of the scale interval give a common positive lower bound for the two required tube probabilities. Consequently for $b=10^{-6}L_0^3$,
$$
 \Pr(Y_i>b\mid\text{revealed data})\ge p,\qquad
 \Pr(Y_i<-b\mid\text{revealed data})\ge p.
 \tag{2}
$$

### Counting good cells and controlling the signed sum

The number $M$ of good cells has variance $O(N)$. For cells $k$ indices apart with $k$ large, omit all ancestor tests on scales $l\ge kL/10$. This changes either good indicator with probability $O(k^{-6})$ by the geometric reflection bound. The truncated indicators depend on increments in disjoint deterministic windows and are independent, since each condition uses only differences of observed heights. Thus the original indicators have covariance $O(k^{-6})$. Summing proves the variance estimate, hence $\Pr(M<N/4)=O(N^{-1})$.

Given the revealed data, each good variable may be sampled with probability $2p$ by drawing one value from each of its conditional laws above $b$ and below $-b$, then using a fair coin to choose between them. Use the residual probability measure otherwise. This is a valid mixture by (2) and can be done independently across good cells. Except with probability $O(1/N)$ there are at least $pN/4$ such coins by the preceding count and a binomial variance bound.

Condition on everything except these $m$ fair coins. Each switch from low to high increases the sum by at least $2b$. For an interval of length $b$, the subsets of high coins yielding a sum in that interval form an antichain. By Sperner's theorem the probability is at most $\binom m{\lfloor m/2\rfloor}/2^m=O(m^{-1/2})$. Cover the target interval by $O(1+h/b)$ such intervals. Since $N\asymp T$ this proves (1).

## What this does and does not say about the sign

At every sufficiently large fixed scale used in this construction, both signs occur with positive density **within the same pair of trees**. The independent signed contributions cannot disappear on a path-by-path basis by aligning the two trees away from their initial cuts. The expectation can still cancel. In particular (1) supplies a noise floor for absolute-difference diagnostics even if $P$ is flat. It gives no positive lower bound on $|C(T)-C(T/3)|$ for arbitrarily large $T$. The [sample comparison](greedy-thirds.md) proves the lower bound for the sample separately. The upper bound below is confined to Brownian paths.

## Matching upper rate up to arbitrary powers

Using the [sharper entrance estimates](greedy-entrance-rates.md), the lower bound has the right exponent. For every $\epsilon>0$,
$$
 \boxed{
 \|V([0,T])/T-C(T)\|_2=O_\epsilon(T^{-1/2+\epsilon}).
 }
 \tag{3}
$$
By the triangle inequality the same centered bound applies to $X_T/T$. This step needs the Brownian rate argument, unlike (1).

Here are details of the two-mark estimate needed for (3). Couple a root of length $R$ with the two trees started on its halves, using the same path, and let $D(x)$ be the difference of limiting marked costs. We prove
$$
 \left\|\frac1R\int_0^R D(x)\,dx\right\|_2
 =O_\epsilon(R^{-1/2+\epsilon}).
 \tag{4}
$$
Take independent uniform marks $x,y$. Condition on the first binary digit at which their positions relative to the root differ being $k\ge1$. This event has probability $2^{-k}$, and each mark marginally is still uniform on the root. Their nominal cells of size $S=2^{-k}R$ are distinct siblings. Conditional on the cell indices the relative positions inside them are independent uniform marks.

For large $S$, in each cell use a comparison block as in the entrance estimates, from $S$ down to $L=2^{-r}S\asymp\sqrt S$ with $2^r\asymp L$. Write $M=L^\gamma$ with arbitrarily small fixed $\gamma>0$. Split failures into two classes.

* **Exterior or negligible errors.** Both actual branches for a mark must reach and traverse its block with nominal half choices and scaled errors at most $M$. The probability of failure is $O_\epsilon(S^{-1+\epsilon})$, conditional only on $k$. To sharpen the mark strip bound, in the [geometric envelope of Section 4](greedy-risk.md) require $B_j,M_j^2\le (M/C)(l_j/L)^\gamma$ at every scale $l_j\ge L$ up to the root, with $C$ a large fixed constant. Here $M_j$ is that section's oscillation variable, distinct from $M$. Their uniform moments and geometric summation give exceptional probability $O_q(M^{-q})$ for any fixed $q$. The induction there now gives physical displacement of the cut from the nominal midpoint at most $C'M(l_j/L)^\gamma/l_j$. The excluded **relative** mark strips sum to $O(M/L^2)$, since the mark is marginally uniform. To impose the unvarying error bound $M$ throughout the block, also require $B_j\le M$ on the $O(\log L)$ block levels, at negligible extra cost. Apply this to both starts, using uniformity within each initial half. Also assign to this class the enlarged-window oscillation and endpoint-neighborhood failures of the [block coupling](greedy-entrance-audit.md). Those probabilities decay faster than any power.
* **Local failures.** The remaining sufficient conditions for erasing both incoming errors can be tested entirely within the nominal $S$-cell, with independent auxiliary randomness. Indeed the nominal Haar coefficients, their resampled versions and the physical microscopic midpoint windows all use only increments inside the cell. Extend the microscopic processes with fresh independent increments. The lower cutoff on resampled Haar coefficients, midpoint-window conditions, unrestricted bracket innovations and eventual equality of both bracket endpoints at level zero are therefore local events. The [sharper estimates, Sections 2–3](greedy-entrance-rates.md) give failure probability $O_\epsilon(L^{-1+\epsilon})$ for this class, uniformly conditional on the cell index with a uniform relative mark. The bracketing argument works simultaneously for any incoming errors satisfying the preceding bounds. Thus no independence of actual selected intervals is required.

If neither class fails, the two starts agree on the marked interval at the bottom of the block and hence on the subsequent marked cost. The local failures for $x$ and $y$ are independent conditional on their cell indices because the nominal cells are disjoint. Therefore
$$
 \Pr\{D(x)\ne0,\ D(y)\ne0\mid k\}
 \le O_\epsilon(S^{-1+\epsilon})+
 O_\epsilon(L^{-1+\epsilon})^2
 =O_\epsilon(S^{-1+\epsilon}).
$$
This step multiplies only the local probabilities. A union bound is used for the exterior errors. The all-moment majorant in [Section 2](greedy-certificate.md) and Hölder give the same estimate for $E[|D(x)D(y)|\mid k]$ after enlarging $\epsilon$ arbitrarily little. For bounded $S$ use just the constant moment bound. Summing with weights $2^{-k}$ gives $O_\epsilon(R^{-1+\epsilon})$ for the second moment in (4), as claimed.

Finally telescope the realized normalized cost through successive equal dyadic starts down to lengths in $[1,2)$. On the level of cell length $R$, its increment is an average of $T/R$ independent copies of the variable in (4), since it uses disjoint increments. Its centered $L^2$ norm is therefore at most $C_\epsilon T^{-1/2}R^\epsilon$. The last level has centered norm $O(T^{-1/2})$ directly. Summing these geometric bounds proves (3).

In particular, let $A_T=E|X_T|/T$. The rate and the mean phase approximation together give a dichotomy
$$
 \begin{cases}
 A_T=T^{-1/2+o(1)},&P\text{ constant},\\
 \limsup_{T\to\infty} A_T>0,&P\text{ nonconstant}.
 \end{cases}
$$
For the first case combine (1), (3) and the mean rate. For the second use Jensen and irrationality of $\log_2 3$. This supplies a predicted null exponent for the paired diagnostic without assuming a central limit theorem. It does not identify the sign of the large-root mean difference.

### A strongly consistent comparison on one Brownian path

For $T_j=3^j$ let $Q_j=V([0,T_j])/T_j$. By (3), the mean approximation and Borel–Cantelli, for any $0<\beta<1/2$,
$$
 Q_j=P(j\log_2 3)+o(T_j^{-\beta})\qquad\text{almost surely}.
$$
Indeed choose $\epsilon<1/2-\beta$ and sum the Chebyshev bounds at every fixed positive multiple of the proposed error. No independence of the nested roots is needed. The same statement holds for $X_{T_j}/T_j$ with $P(s)$ replaced by $P(s)-P(s-\log_2 3)$. Consequently
$$
 \max_{m\le j\le 2m}
 \frac{|X_{T_j}|}{T_j^{1-\beta}}
 \longrightarrow
 \begin{cases}0,&P\text{ constant},\\
 +\infty,&P\text{ nonconstant}
 \end{cases}
 \quad\text{almost surely}.
$$
In the second case the limiting difference stays away from zero on an open arc. An irrational rotation visits it with bounded gaps by compactness. The same test works with $Q_j-Q_{j-1}$ in place of $X_{T_j}/T_j$, requiring only one new root per step. The deterministic depth bound in the certificate permits truncation at $\lceil3\log_2 T_j\rceil$ with negligible additional error. These statements concern continuum cuts and provide neither a finite-sample significance level nor a rate for spatial mesh error.
