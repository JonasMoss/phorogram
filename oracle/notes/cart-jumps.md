# A linear bound on jumps of the Brownian parabolic maximizer

*Paper proof draft by an AI agent, awaiting review.*

For two-sided standard Brownian motion $V$ on the line let
$$
 F(u)=\operatorname*{argmax}_x \{V(x)-(x-u)^2/4\},
$$
taking the leftmost maximizer. For deterministic $u<v$,
$$
 \Pr(F(u)\ne F(v))\le 9(v-u). \tag{1}
$$
The constant is conservative. This strengthens the estimate used in the [long-root coupling](cart-long.md#3-making-cuts-agree-exactly). The quadratic coefficient matters for the units. The proof uses a lattice solely to count possible changes of winner.

## 1. A walk surviving on one side

Let $p_n(a)$ be the probability that a walk from zero with independent $N(a,1)$ steps stays nonnegative at steps 1 through $n$. We use
$$
 p_n(0)\le (n+1)^{-1/2},\quad
 p_n(-a)\le p_n(0)e^{-na^2/2},\quad
 p_n(a)\le p_n(0)+2a(1+a),\qquad a\ge0.
$$
For the first inequality, split an undrifted walk at its unique minimum among steps 0 through $n$. Independence, reversal and symmetry give $\sum_{k=0}^n p_k(0)p_{n-k}(0)=1$, and every summand is at least $p_n(0)^2$. The second follows by the likelihood ratio at time $n$ on survival.

For the third let $\tau$ be the first negative step and $S_j$ the walk position. Changing drift from $-a$ to $a$ at $\tau\le n$ multiplies the density by $\exp(2a S_\tau)$. Under drift $-a$, given the previous height $b\ge0$ and a crossing, the overshoot $-S_\tau$ is distributed as $N(a-b,1)$ conditioned to be positive. Its mean is at most $a+1$ by monotone likelihood ratio in the mean parameter and the truncated normal formula at $b=0$. Hence
$$
 1-p_n(a)\ge 1-p_n(-a)-2a(1+a)
$$
by $e^x\ge1+x$, summing over the possible crossing times.

## 2. Counting short jumps on a lattice

Use the grid $\delta\mathbb Z$ with $\delta=1/N$, $N$ an integer. On a compact interval of centers only finitely many sites can win, by subquadratic growth. The winner $F_\delta$ is nondecreasing by adding the two optimality inequalities. A jump from $x=i\delta$ to $x+t=(i+k)\delta$, $k\ge1$, needs a tie at center
$$
 s=x+t/2-2(V(x+t)-V(x))/t.
$$
The density of $s$ is at most $\sqrt t/(2\sqrt{2\pi})$. Conditionally on this increment, the centered bridge at the interior grid points must lie below zero. Indeed the supporting quadratic is convex and lies below its chord between the two contacts. The probability is at most $1/k$. Given the sum, the $k$ steps are cyclically exchangeable and exactly one cyclic shift starts at the maximum of the centered partial sums and stays nonpositive, almost surely. This includes $k=1$.

The two exterior walks are independent of the interior and of one another. Set $y=x+t/2-s$ and restrict first to $0<t\le 1/4$. On the left the increments going outward from $x$ must satisfy
$$
 V(x-r)-V(x)\le -(x-s)r/2+r^2/4 \le (1/2-y+t/2)r/2
$$
at the first $N$ grid distances $0<r\le1$. On the right the corresponding linear bound is $(1/2+y+t/2)r/2$. With $c=5/8$ the two probabilities are bounded by $p_N((c-y)\sqrt\delta/2)$ and $p_N((c+y)\sqrt\delta/2)$ by symmetry of increments. Section 1 bounds their product by
$$
 \delta\, H_\delta(|y|),\qquad
 H_\delta(z)=
 (1+(c-z)_++(c-z)_+^2\sqrt\delta/2)
 (1+c+z+(c+z)^2\sqrt\delta/2)
 e^{-(z-c)_+^2/8}.
$$
Uniformly in the translation $t/2-s$, the upper limit as $\delta\downarrow0$ of the sum over $i$ is at most
$$
 2\int_0^\infty H_0(z)\,dz
 \le 2\big[c(1+c)(1+2c)+(1+2c)\sqrt{2\pi}+4\big]<24.
$$
These are translated Riemann sums. Convergence is uniform on compact ranges by uniform continuity, with tails bounded by a polynomial times a Gaussian. The two terms after the compact piece use $z=c+u$ and integrate $1+2c+u$ against $e^{-u^2/8}$.

Multiply by the density bound and the bridge probability, integrate over $s\in[u,v]$ and sum over $k$. The expected number of short jumps has upper limit at most
$$
 (v-u)\frac{24}{2\sqrt{2\pi}}\,
 \limsup_{\delta\downarrow0}\sum_{k\le1/(4\delta)}
                  \frac{\sqrt{k\delta}}{k}
 \le (v-u)\frac{12}{\sqrt{2\pi}}.
$$
Here $\sum_{k\le m}k^{-1/2}\le2\sqrt m$.

## 3. Long jumps and the continuum

The probability of a jump longer than $1/4$ is at most $4 E(F_\delta(v)-F_\delta(u))$ by monotonicity. At each fixed center the grid winner tends almost surely to the continuum winner by continuity, coercivity and uniqueness. For uniqueness compare two separated rational compact intervals, conditioning on the internal increments and using a Gaussian increment in the gap. The grid displacements have uniformly integrable tails by comparing with the nearest grid point and applying reflection on dyadic annuli. Indeed at distance between $a$ and $2a$ for $a\ge2$ the gain in $V$ must be at least $a^2/8$ within distance $3a$ of that grid point. This gives a bound of order $\exp(-c' a^3)$. Translation of increments gives $E(F(v)-F(u))=v-u$.

If the continuum winners differ then eventually the two grid winners differ. Fatou's lemma and the two jump estimates give (1), since $4+12/\sqrt{2\pi}<9$.
