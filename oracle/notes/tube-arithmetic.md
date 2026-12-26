# Tube mass on the surviving spans

**Paper argument, no Lean proof.** Use [pilot intermediate](pilot-intermediate.md)
(PI) and [pilot second](pilot-second.md) (PS) for the modified fit and
[mean constant](mean-constant.md) (MC) for its crossing measure.
Let $T=n^{1/3}$, $\varepsilon=1/T$, $t=TF(x)$, $Z=\varepsilon N-t/\varepsilon$
and $u=(nA-nF)/T$ for the modified fitted cumulative distribution $A$.
Use deterministic uniform grids with $G/T\to\infty$ and
$h=(n^2/G)^{1/5}\to\infty$. Write $X=Z-u$ and $a=h/T$.
For the frequency test alone assume also $h\le C n^{1/4}$.
Use the least-count minimizer for $f$ or the PI reflected Gaussian
pilot in its stated bandwidth interval. Take precisely the retained
spans of PS §2 with slowly growing group size, for instance
$\lceil\log n\rceil$, followed by the PI cell deletions. The PS slope
test loses $o_P(1)$ of the length by the polynomial slope bound in
[linear CV](linear-cv-grid.md). For the strip midpoint comparisons,
regular comparator and rounding on fixed local windows in PS §2,
the mesh $T/G=o(1)$ suffices. No comparison on shrinking windows
from the later sections of PS is used.
The density is positive linear as in PI. All central sets below are
expressed in $t$ unless stated otherwise.

**Claim.** With probability tending to one, the retained central
spans after PI's extra deletion with cutoff $d_n=n^{-.32}$ have
at least $c_f Ta$ time with $|X|\le a$. On these spans the original
and modified fits agree. Each of the following costs $o_P(Ta)$ of
tube time, also at any fixed multiple of the radius.

* Any random family of $o_P(T)$ roots of length comparable to one.
* A deterministic Borel set of length $o(T)$.
* Times satisfying a test $\xi_t=1$ depending only on the increments
  of $Z$ on $[t,t+w]$, with probability at most $p_n=o(1)$ in the
  unconditioned Poisson model, uniformly in deterministic $t$, where
  $w\le C h^2 n^{.01}/T^2$. The test must be specified before choosing
  the fit. The same holds for a backwards test by reversal.

The first two assertions on deletions apply even outside the surviving
spans. No independence between the curve and the sample is used.

## 1. A common truncation argument

The PS comparator gives $\int_0^T|u'|^2=O_P(T)$. Work first below
$\Lambda T$ for fixed $\Lambda$, then let $\Lambda$ increase. Divide
into $\lfloor T\rfloor$ equal roots and bisect while local energy
exceeds one and length is at least $2a^2$. At depth $j$ there are at
most $C_\Lambda T$ selected leaves of length $b\asymp2^{-j}$ among
$O(T/b)$ deterministic candidates. On each leaf of energy at most one
the tube time is at most $Q_I a\sqrt b$ by the rescaled
[tube lemma](../note/count-growth.tex), with bounded fourth moment
for $Q_I$. A fixed enlargement of the radius is harmless by the trivial
bound for radii larger than $\sqrt b$. For the upcrossing count $S_I$
in MC use $\varepsilon S_I\le Q_I\sqrt b$ from the jump term in
the same lemma. Hölder over all candidates therefore bounds the expected
sum at depth $j$, for tube time divided by $a$ or for $\varepsilon S$,
by
$$
 C_\Lambda\sqrt b\, T^{3/4}(T/b)^{1/4}
 \le C_\Lambda T\,2^{-j/4}.
$$
Candidate moments transfer from the Poisson model by a bounded factor
since the candidate occupies at most half the horizon. For terminal
leaves of high energy use the trivial time bound $2a^2$ per leaf.
For their crossing counts continue only those leaves down to length
below $2\varepsilon^2$, using the same estimate on the new low-energy
leaves. On the remaining leaves use the observation count, with bounded
fourth moment, in place of $Q_I$ since $\sqrt b\asymp\varepsilon$.
Thus we may verify normalized vanishing by working at **each fixed
depth** and then letting the depth cutoff grow. This also proves that
random $o_P(T)$ root families are negligible, by Hölder at each fixed
depth. Intervals of comparable lengths can be covered by boundedly
many roots.

## 2. Smoothing and survival

Let $\rho$ be the smooth density of MC supported on $[-1,1]$.
On a fixed-depth low-energy leaf MC Corollary 4 after scaling gives
$$
 \left|\varepsilon S_I-\int_I\rho_a(X)\,dt\right|
 \le R_I\sqrt b\left[(a/\sqrt b)^{1/14}+\varepsilon/a\right],
 \qquad \rho_a(x)=a^{-1}\rho(x/a).
$$
Both terms vanish, since $\varepsilon/a=1/h$. The $R_I$ have bounded
first moments on deterministic candidates. Apply §1 and sum first
over whole roots inside $[1/4,3/4]$ in $x$. The normalized smoothed
mass thus has the same positive limit as $S/T^2$ there by the
PS §2 crossing law, namely $\kappa\int_{1/4}^{3/4}(fs)^{1/3}dx$.
The two partial roots are negligible. Since
$\rho_a\le\|\rho\|_\infty{\bf1}_{[-a,a]}/a$, this yields the required
lower bound on tube time.

PS omits $o_P(T)$ original cells. The additional PI deletion still
costs $o_P(T)$ cells, since $s/T=o(d_n)$ and the persistence estimate
gives $O_P(T^{-1}d_n^{-2})=o_P(T)$ offending cells. Their bounded
enlargements and the retained-span boundaries cost $o_P(T)$ roots
as $f$ is bounded above and below. The claim follows by §1 and
mass conservation at the unchanged knots. The oracle can use this
same construction with $g=f$.

## 3. Two further deletions

At fixed depth let $E$ be the deterministic small set. On each
candidate apply [grid law](grid-law.md) Lemma 1 as in
[grid general](grid-general.md) D4 with
$\mu_I=\max(|E\cap I|/b,\varepsilon^2/b)$.
The expected cost is at most $Ca\sqrt b\sum_I\mu_I^{1/7}=o(Ta)$
by concavity and $|E|/T\to0$. Finish by §1.

For the increment test discard the final $w$ of each fixed-depth
candidate at total cost $O_b(Tw)=o(Ta)$. Apply
[tolerance](tolerance.md) Lemma 2 on the rest, with scaled radius
$a/\sqrt b$ and window $w/b$. Its upper bound requires only a
uniform probability upper bound since the predictable exponential
moment in its proof uses just that inequality. It bounds the cost
on the original leaf by
$$
 C p_n Q_I a\sqrt b+
 R_I w(a/\sqrt b)^{-2/3}(1+\log(\sqrt b/a))^4.
$$
These envelopes depend only on candidate increments, with bounded
first moments after conditioning. The normalized expected sum
at fixed depth is bounded by
$$
 C_b[p_n+w a^{-5/3}(1+\log n)^4]
 \le C'_b[p_n+n^{.01}a^{1/3}(1+\log n)^4]=o(1)
$$
since $a\le Cn^{-1/12}$. No window needs to stay inside a selected
bin to apply the bound. Reverse both path and curve with sign change
for the backwards version, disregarding jump instants for time
integrals. Finish by §1. $\square$
