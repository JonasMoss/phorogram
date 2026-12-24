# One rule for every density in $H^1(\mathbb R)$ and $H^1[0,\infty)$

*Plan by an AI agent.*

**Pilot.** $k$ is a symmetric probability density on $\mathbb R$ with $\int k^2<\infty$ and $\int u^2k(u)\,du<\infty$, for example the normal density or the hat $\max(0,1-|u|)$. Put $k_b(x,t)=k((x-t)/b)/b$. On $\mathbb R$ the estimate has kernel $K_b=k_b$, on $[0,\infty)$ it has the reflected kernel $K_b(x,t)=k_b(x,t)+k_b(x,-t)$. The width is $b=2^{-j}$ with $0\le j\le\log_2n$. Least-squares cross-validation on the same sample chooses $j$.

This replaces linear splines with nodes in $2^{-j}\mathbb Z$. A symmetric kernel reproduces linear functions without solving a banded infinite system, and reflection turns the half-line into the line: $x\mapsto f(|x|)$ belongs to $H^1(\mathbb R)$ for every $f\in H^1[0,\infty)$, also if $f(0)>0$.

**Steps.**

1. *Selection* (`Moment`, `Pairs`, `Expand`, `Select`). The second moment bounds for loss and score behind `cv_risk`, with a $\sigma$-finite measure $\mu$ in place of a probability measure. The old proof uses $\mu(\mathbb R)=1$ for the kernel in $L^2(\mu\otimes\mu)$ and for bounded functions in $L^2(\mu)$. The kernel is only needed in $L^2(\mu\otimes P)$, and the adjoint is in $L^2(\mu)$ by assumption.
2. *Operator norm* (`Schur`). If $K\ge0$ and $\int K(x,t)\,d\mu(t)\le1$, $\int K(x,t)\,d\mu(x)\le1$, then $\|Ku\|_2\le\|u\|_2$.
3. *Bias* (`Bias`). For $u,u'\in L^2(\mathbb R)$
$$
\int(k_b*u-u)^2\le\frac{b^2}4\int k(z)z^2\int_0^1\Omega(bz\theta)\,d\theta\,dz,\qquad \Omega(t)=\int(u'(x+t)-u'(x-t))^2dx .
$$
   $\Omega$ is bounded and tends to 0 at 0, so the bias is $o(b^2)$ by dominated convergence.
4. *Rate* (`Rate`). The risk at width $b$ is at most $b^2\rho(b)+D/(nb)$ with $\rho\to0$. Take $b\approx(M/n)^{1/3}$ and then $M\to\infty$. The number of candidates costs $O(\log n/n)$.
5. *Results* (`Line`, `Half`, `Main`). `line_any_knots` with all real knots gives the histogram on $\mathbb R$.

**Size.** The estimate was 1900 lines. The Lean files have about 2000.

**Not here.** The histogram on $[0,\infty)$. It needs the step from a pilot to a histogram there, and a measurable choice of a fit whose bins stay in $[0,\infty)$.
