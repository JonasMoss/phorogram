# One start versus three near the uniform density

There is a regime where one start has strictly smaller expected loss, including for the fitted line. For the true target, after removing the inevitable error from the three counts, the remaining comparison goes **the other way**, by an explicit nonzero amount. These paper arguments concern the empirical continuous-cut rule. They do not use Brownian entrance uniqueness or decide the [fixed-slope AMISE question](greedy-amise.md).

Take $f_b(x)=1+b(x-1/2)$ on $[0,1]$ with $0\le b\le 2$. Write $H_J$ for greedy started at $J$ equal intervals with global empirical heights and $R_J=n E\|H_J-f_b\|_2^2$. Start with splitting against the true $f_b$. Define $a=\sqrt n b$.

## The price of fixing the counts

Write $F_n$ for the empirical CDF, $F$ for the true CDF and $Z=\sqrt n(F_n-F)$. For each initial interval $D$ let $Z_D$ be $Z$ minus its chord on $D$. Orthogonality within each $D$ gives, pathwise,
$$
 n\|H_J-f_b\|_2^2 =
 \sum_D\frac{(\Delta_D Z)^2}{|D|}+
 \sum_D\sum_{I\subset D}\left[\frac{a^2 |I|^3}{12}+
 \frac{(\Delta_I Z_D)^2}{|I|}\right], \tag{1}
$$
with the inner sum over output bins. The first term is unchanged by any subsequent splits. Its expectation is
$$
 M_J=J\left(1-\sum_D p_D^2\right)
 =J-1-\frac{b^2}{12}(1-J^{-2}),\qquad p_D=\int_D f_b.
$$
The remaining terms are nonnegative and sum to at most $a^2/(12J^2)$ by greedy descent. The lower bound $R_J\ge M_J$ also holds for any pilot retaining the initial boundaries.

## Second-order sign for arbitrarily small positive slopes

For fixed $J$ and **every sequence** $b_n>0$ with $a_n=\sqrt n b_n\to0$ as $n\to\infty$,
$$
 R_J=M_J+\frac{n b_n^2}{60J^2}+o(n b_n^2).
$$
In particular
$$
 \boxed{\displaystyle R_3-R_1
 =2-\frac{2b_n^2}{27}-\frac{2n b_n^2}{135}+o(n b_n^2).}
$$
In MISE units this is $2/n-2b_n^2/135+o(b_n^2)$. At $b=0$ the exact gap is $2/n$. The negative second term measures how much of the count disadvantage is recovered by the shorter intervals.

**Proof.** Couple $Z$ to a standard bridge $B$ with uniform almost sure convergence along the sequence. This follows by the uniform empirical process theorem, the CDF transform and $F\to\mathrm{id}$ uniformly, using an almost sure representation. Both one-sided values at each jump converge uniformly to the same continuous limit. On $D$, $Z_D$ converges uniformly to $B_D$, a bridge after subtracting the chord of $B$. Its distribution after time and space rescaling is that of a standard bridge.

The key point is that a uniform coupling error need **not** be $o(a_n)$. Instead, almost surely, every interior zero $z$ of $B_D$ is approached by **exact** zeros of $Z_D$. To see this, on every closed rational subinterval of the interior a bridge has neither a minimum nor a maximum equal to zero, almost surely, by absolute continuity relative to Brownian motion with a continuous initial density. It also has no isolated interior zero, by applying the strong Markov property at first hits after rational times and the immediate sign changes of Brownian motion from zero. Thus in every neighborhood of $z$ one can choose two ordered, disjoint smaller intervals each containing a zero, a positive point in the first and a negative point in the second. For all sufficiently large $n$ these signs persist. The empirical residual has only upward jumps and is continuous between jumps, so it must hit zero exactly in between, allowing the limiting values used by the split rule. Shrinking the neighborhoods proves the claim simultaneously for every $z$.

Divide the second term in (1) by $a_n^2$. On $D$ one now minimizes with bin costs $|I|^3/12+(\Delta_I Z_D/a_n)^2/|I|$. The argument for the [small Brownian root](greedy-profile-analysis.md) applies with the preceding exact-zero replacement. Here are the details. Extract a subsequence on which all finite-depth tree endpoints and scaled endpoint values converge, carrying stopped intervals forward. The endpoints are compact, and the scaled values are bounded by Cauchy–Schwarz from the bound $|D|^3/12$ on total cost. Every limiting endpoint is therefore a zero of $B_D$.

Inductively the scaled endpoint values also tend to zero. This holds initially by chord subtraction. On a limiting interval $[u,v]$ of positive length with an interior zero, test at exact empirical zeros approaching a maximizer over zeros of
$$
 A(z)=(v-u)(z-u)(v-z)/4.
$$
The incremental squared mass penalty at these test cuts tends to zero by the induction hypothesis. Since the selected cut converges to a zero and the penalty is nonnegative, it must attain the same limiting $A$, with penalty tending to zero. This forces its scaled value to vanish. If the interval shrinks or has no interior zero, any selected cut has $A\to0$, so its penalty also tends to zero and its scaled value vanishes by comparison with the endpoint chord.

At every fixed depth the mass penalty disappears. The limiting tree splits at a zero maximizing $A$. Its sum of cubed lengths tends to the sum of cubed excursion lengths of $B_D$, since a pair of points straddling an interior zero cannot stay together through infinitely many splits of gain bounded below by a positive constant. The [factor-two refinement bound](greedy-refinement.md) controls the remaining gain beyond depth $d$ by $2^{-d}|D|^3/12$ uniformly in $n$, for the empirical paths as well. Thus every subsequence yields the same final normalized cost. The expectation of the sum of cubed excursion lengths of a standard bridge is $1/5$ by the reflection calculation in the small-root note. Bounded convergence gives $|D|^3/60$ for each $D$. Summing proves the expansion.

## A larger range of strict ordering

Even with a fixed slope, the exact bound for every $n$ is
$$
 R_3-R_1\ \ge\ 2-\frac{2b^2}{27}-
 \min\left\{\frac{nb^2}{12},\ 1-\frac{b^2}{16}+\frac{nb^2}{48}\right\}.
$$
Indeed the single-root procedure beats or ties both no split and a forced midpoint split, by maximizing the first gain and then descending. Their expected costs are the displayed alternatives. For $b=1$ this proves strict preference for one root through $n=47$.

For local alternatives $a_n\to a<\infty$ a pair of candidate cuts gives the stronger bound
$$
 \liminf (R_3-R_1)\ \ge\
 1+\frac{2\sqrt5}{3\pi}-\frac{7a^2}{300}.
$$
Use the better split at $x=2/5$ or $1-x$. Each has bias $a_n^2[x^3+(1-x)^3]/12=7a_n^2/300$. The mass errors are the squares of $Z(x)/\sqrt{x(1-x)}$ and $Z(1-x)/\sqrt{x(1-x)}$. They converge jointly to squares of standard normals with underlying correlation $r=x/(1-x)=2/3$, with uniform integrability by the fourth moments of normalized counts. For such normals $U,V$,
$$
 E\min(U^2,V^2)=1-\tfrac12 E|(U+V)(U-V)|=1-2\sqrt{1-r^2}/\pi
$$
by independence of the sum and difference. Subtract this upper bound on $R_1$ from $M_3\to2$. The bound is strictly positive for $a<7.94$.

## Same-sample fitted slope

Now split against $g=1+\widehat b(x-1/2)$ with $\widehat b$ equal to $12(\bar X-1/2)$ clipped to $[0,2]$, and score against $f_b$. Write $R_J^{\rm fit}$ for the corresponding scaled risks. For $a_n\to a<\infty$, set $t=a/\sqrt{12}$, let $\Phi,\phi$ denote the standard normal CDF and density, and put
$$
 A(t)=\Phi(t)-t\phi(t)+t^2\Phi(-t),\qquad
 D(t)=\frac{(2+t^2)\Phi(t)+t\phi(t)}4.
$$
Then
$$
 \liminf(R_3^{\rm fit}-R_1^{\rm fit})\ge
 2-\big(\sqrt{A(t)}+\sqrt{D(t)}\big)^2 .
$$
At $a=0$ this gives a strict advantage of at least $5/4-1/\sqrt2$ in units of $1/n$. The lower bound remains positive for $0\le a\le1.5$.

To prove it, write $Y_n=\sqrt{12n}(\bar X-1/2)$ and $Q_n=\sqrt n(F_n(1/2)-1/2)$. Their joint CLT has limit
$$
 Y\sim N(t,1),\qquad Q=-\sqrt{12}\,Y/8+\eta/4,
$$
with $\eta$ standard normal independent of $Y$. Indeed the limiting covariance is $-\sqrt{12}/8$ and the variance of $Q$ is $1/4$. Bounded-data moment estimates give uniform integrability of all the quadratics below. Hence $n E\|g-f_b\|^2\to E(Y_+-t)^2=A(t)$. When $Y_n\le0$ the one-root pilot error is zero. Otherwise the achieved pilot error cannot exceed that of a midpoint split. Its scaled bias is $n\widehat b^2/48$ and scaled mass error is $4(Q_n+\sqrt n\widehat b/8)^2$. Thus
$$
 \limsup n E\|H_1-g\|^2
 \le E[1_{\{Y>0\}}(Y^2+\eta^2)/4]=D(t).
$$
Minkowski in sample and space gives the stated upper bound on $R_1^{\rm fit}$, and $R_3^{\rm fit}\ge M_3$ as before. Both $A,D$ are increasing for nonnegative $t$, so the endpoint check suffices.

**At the uniform density the same gap bound holds for every $n$.** Write $u=\sqrt{n/12}\widehat b$, so $u$ is $Y_n$ clipped to $[0,\sqrt{n/3}]$. On $Y_n\le0$ the loss is zero. Otherwise Young's inequality applied to $H_1-1=(g-1)+(H_1-g)$ and the same midpoint comparison give, with $\lambda=1/\sqrt2$,
$$
 n\|H_1-1\|^2
 \le (1+1/\lambda)[(1+\lambda)u^2+\sqrt{12}\,uQ_n+4Q_n^2].
$$
The bracket is increasing for $u\ge\sqrt{n/3}$ since $Q_n\ge-\sqrt n/2$ and $2(1+\lambda)>3$. Replacing the clipped $u$ by $Y_n$ on this event is thus an upper bound. By joint sign symmetry the expectation of the resulting quadratic on $Y_n>0$ is half its unconditional expectation. The moments $E Y_n^2=1$, $E Q_n^2=1/4$, $E Y_nQ_n=-\sqrt{12}/8$ hold exactly. Consequently
$R_1^{\rm fit}\le (1+1/\lambda)(\lambda+1/2)/2=3/4+1/\sqrt2$, whereas $R_3^{\rm fit}\ge2$.

All these strict orderings concern bounded or vanishing $n b^2$, or a finite range of $n$. The one-versus-three criterion for a unique AMISE constant instead requires control when $n b^2$ diverges. The compulsory count penalty alone is of lower order there.
