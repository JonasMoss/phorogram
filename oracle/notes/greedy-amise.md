# One constant or a cycle? A statistical characterization for plain greedy splitting

**Research draft.** We have a paper argument for a leading term, including estimation of the slope and concentration of the realized error. Constancy of the leading coefficient is still open. Below we give a reduction to a **single nonnegative risk improvement** for two sample-based procedures. It detects any continuous nonconstant profile, even one whose first harmonic vanishes.

## The proposed theorem and its dependencies

Take $f(x)=1/2+x$ on $[0,1]$. At each bin choose the cut reducing integrated squared error most and stop when no cut improves. Use empirical heights, arbitrary cut locations and either limiting assignment of a point at a cut. Fit against $f$ itself or the line $g(x)=1+\widehat b(x-1/2)$ where $\widehat b$ is $12(\bar X-1/2)$ clipped to $[0,2]$. Always evaluate loss against $f$. Put $I=\int_0^1 f^{2/3}$, $T=n^{1/3}$ and let $H_{n,J}$ start from $J$ equal bins for a fixed integer $J$. Plain greedy is $J=1$.

There is one continuous, one-periodic profile $P$ such that
$$
\begin{aligned}
B(s)&=I^{-1}\int_0^1 f(x)^{2/3}P(s-\log_8 f(x))\,dx,\\
\frac{n^{2/3}}I\|H_{n,J}-f\|_2^2
&= B(\log_8 n-\log_2 J)+o_{L^2}(1).
\end{aligned} \tag{1}
$$
This includes the corresponding MISE expansion. The normalization of $B$ **includes** division by $I$, unlike the unnormalized function in the coupling note. The conjectural numerical level near 0.29 is an extrapolation from the [old simulations](greedy-risk.md), not part of the theorem.

### Proof of the phase formula (1)

1. [Linear risk draft, Sections 1–5](greedy-risk.md) gives the exact gain, moments, continuity at Brownian trees and compactness of the marked branch.
2. [Finite block coupling](greedy-entrance-audit.md) replaces Section 6. The large-scale midpoint error is trapped between two monotone Brownian minimizers. Their expected separation contracts and two common cuts can erase both inherited endpoints. This identifies each entrance conditional on the path and grid. The [sharper rate](greedy-entrance-rates.md) gives $C(R)=P(\log_2 R)+O_\epsilon(R^{-1/2+\epsilon})$ for the Brownian root and Hölder exponents below $1/4$ for $P$. The statistical conclusion only needs the basic coupling.
3. [Empirical transfer](greedy-transfer-audit.md) follows two independent marked positions in one sample, proving (1) at $J=1$ for both targets and also a result for other slopes. For fixed $J$ the same argument starts in the nominal initial bin containing the mark, of length $T/J$ in the rescaled coordinate. Conditional on the initial bin the mark is uniform. Each fixed initial boundary has a vanishing neighborhood in original units. The joint local limits, moment estimates and entrance proof apply unchanged. The root noise slope need not be zero. The bounds use local oscillation, not a zero endpoint constraint. This gives the displayed shift. The uniform version for shrinking roots is detailed below.

Here $C(R)$ denotes expected total greedy cost divided by $R$ for standard Brownian motion $W$ on $[0,R]$, scoring a bin of length $l$ by $l^3/12+(\Delta W)^2/l$. This gives $P(s)=\lim_{k\to\infty} C(2^{k+s})$.

The [finite-root calculation](greedy-profile-analysis.md) and [finite certification argument](greedy-certificate.md) are separate ways to study $P$. In particular the latter gives a strict gap $\min P>C_*$ from the free oracle and a converging, albeit costly, deterministic test for nonflatness. Neither the exact small-root coefficient $1/60$ nor closeness on a numerical mesh determines whether $P$ is constant.

## A comparison involving only the original sample and two extra cuts

Write $a=\log_2 3$. If the coefficient is constant, starting with three equal bins instead of one changes MISE by $o(n^{-2/3})$. Conversely **even a one-sided asymptotic ordering** between the two implies a unique coefficient. Otherwise each procedure must beat the other by order $n^{-2/3}$ along some subsequence.

Indeed $B(s)-B(s-a)$ is continuous with mean zero. The integer sample phases are dense in the limit (take $n$ nearest to $8^{k+s}$). A one-sided ordering at first order forces this difference to vanish identically. The irrational rotation by $a$ then forces $B$ constant. The Fourier multiplier from $P$ to $B$ at frequency $k$ is
$$
\frac{(3/2)^z-(1/2)^z}{Iz},\qquad z=5/3-2\pi i k/\log 8,
$$
which never vanishes. Hence $P$ is itself constant. By contrast, starting with **two** equal bins is always asymptotically equivalent at this order.

### Recovering the oscillation of plain greedy from two fits

A different consequence of (1) is a consistent estimator of $\max B-\min B$, using two **plain** fits of sizes $n$ and $\lfloor n/\sqrt8\rfloor$ from the same sample. The key is to use where the squared error occurs. As $x$ runs from 0 to $\sqrt 2-1/2$, the local phase $\log_8(n/f(x))$ traverses exactly half a period. The shorter prefix covers the other half. [The transfer proof](greedy-transfer-audit.md#recovering-the-whole-amise-curve-with-no-smoothing-parameter) gives the weights and a uniform convergence argument based on the spatial version of (1).

The [implementation](../sim/greedy/amise_curve.cpp) runs ordinary greedy against the known line, using the existing continuous-location cut solver. From the simulation directory run

```sh
g++ -std=c++17 -O3 -fopenmp amise_curve.cpp -o /tmp/amise_curve
/tmp/amise_curve
OMP_NUM_THREADS=4 /tmp/amise_curve 100000 40 64 3167 > /tmp/curve.csv
python check_amise.py
```

The first command after compiling checks the reconstruction against analytic profiles containing frequencies 1, 2 and 7. The next runs a smoke test with 40 independent samples of size 100,000 on 64 evaluation phases. The grid evaluates the recovered curve only. In this run the median range of a single reconstruction was 0.217, with mean level 0.274 across all phases and samples. **This is too noisy to settle the question.** It would be misleading to treat the observed ranges as the asymptotic ripple. The Python check concerns the deterministic example in the certificate and the phase weights below. These checks do not verify the limit proofs.

## A single improvement that vanishes exactly in the constant case

Set $m=\lfloor n^{1/12}\rfloor$. Divide the support into $m$ equal regions. In **each** region form $m$ consecutive blocks of lengths
$$
w_r=\frac{u_r}{m\sum_{i=0}^{m-1}u_i},\qquad
u_r=\frac{1}{1-r/(2m)},\qquad r=0,\ldots,m-1 .
$$
The ratio of largest to smallest block length tends to two. At a uniformly chosen position their log base two, modulo one, tends to uniform independently of macroscopic location. The reason for the reciprocal spacing is that a long block is sampled more often than a short one.

In each block $D$ use all data in that block and the same globally fitted line $g$. Heights are counts divided by **global** $n$ and bin width. Fit both ways, starting with the whole block or with its three equal thirds. Call the resulting histograms over the whole support $H^{(1)}$ and $H^{(3)}$. Finally form $H^{(\mathrm{pick})}$ by keeping in each block the candidate minimizing $\int_D(H-g)^2$. Each output is an empirical histogram. The only forced subdivision consists of $O(n^{1/6})=o(n^{1/3})$ initial bins. This construction is a diagnostic, not a claim about its finite-sample performance.

Put $\bar P=\int_0^1 P(s)\,ds$ and
$$
\Delta_3=\frac12\int_0^1 |P(s)-P(s-a)|\,ds.
$$
Then
$$
\begin{array}{ll}
\displaystyle n^{2/3}\|H^{(j)}-f\|_2^2/I\longrightarrow \bar P, &j=1,3,\\[3pt]
\displaystyle n^{2/3}\|H^{(\mathrm{pick})}-f\|_2^2/I\longrightarrow \bar P-\Delta_3 ,
\end{array}\qquad\text{in }L^2. \tag{2}
$$
So the two modified procedures have **ordinary single AMISE constants** regardless of the answer for plain greedy. Moreover, the observable
$$
\boxed{
D_n=\frac{n^{2/3}}{2I}\sum_D
\left|\int_D(H^{(1)}-g)^2-\int_D(H^{(3)}-g)^2\right|
\ \longrightarrow\ \Delta_3
} \tag{3}
$$
in $L^2$. The integrals are ordinary polynomial integrals on the bins. $I$ can be replaced by $\int g^{2/3}$ since this is bounded away from zero and converges in probability to $I$. By irrationality and continuity,
$$
\boxed{\ \Delta_3=0\quad\Longleftrightarrow\quad
\text{plain one-root greedy has a single AMISE constant at } f=1/2+x.\ }
$$
Absolute values preclude cancellations across phases. The finite-sample statistic can be positive from noise alone, so observing a positive number is not a test of strict positivity of the limit without a bias bound.

### Proof of (2)–(3)

First fix $j=1$ or $3$. For each block $D=[x,x+w]$, define
$$
A_{D,j}=\frac{T^2}{w}\int_D(H^{(j)}-g)^2,\qquad
p_{D,j}=f(x)^{2/3}P(\log_2(Tw/j)-\log_8 f(x)).
$$
Then $\sup_D\|A_{D,j}-p_{D,j}\|_{L^2}\to0$. Here the supremum is outside the norm. To justify this take any sequence of blocks and extract a subsequence along which $x\to x_*$ and the displayed phase converges modulo one. The root lengths $Tw/j$ tend uniformly to infinity since $w\asymp n^{-1/6}$. Draw two independent uniform marks **in the block**.

* At a fixed rescaled radius the marks have disjoint windows away from the root boundaries with probability tending to one, since their typical distance in rescaled units diverges. Although their macroscopic locations have the same limit, the two-window count covariance is still $-Tp_1p_2=O(T^{-1})$ for window probabilities $p_i=O(1/T)$. Each scaled variance tends to length times $f(x_*)$. The count CLT and independent conditional bridges in the [transfer proof](greedy-transfer-audit.md) apply along every deterministic sequence of such separated windows. This includes $x_*=0,1$ since only windows within the support are needed. The two nominal grids are independent by the independent marks and have uniform relative positions. Their common starting phase is $\log_2(Tw/j)$.
* Use the auxiliary slope $c=\max(\widehat b,1/2)$. The oscillation and slope bounds in the transfer proof are uniform conditional on the mark locations, since local restrictions only shorten the root. The marked outputs have uniformly bounded moments of every fixed order. For the exceptional event $c\ne\widehat b$, the total fitted-line error on any block is bounded by the loss on its initial bins. For $j\le3$ this is at most $2j/w+8w$ since the squared empirical masses sum to at most one and $g$ is bounded by two. Its normalized cost has polynomial growth, dominated by the exponentially small exceptional probability. Thus replacing the auxiliary slope and restoring the square of the fitted slope cause $o_{L^2}(1)$ error.
* As in the transfer proof the two limiting marked costs are functions of their respective independent environments by entrance uniqueness. Their means give the common limiting $p_{D,j}$, and their expected product tends to its square. This is exactly the second-moment calculation for $A_{D,j}$. Subsequence selection proves the claimed uniformity.

The map taking two costs to their minimum, or half their absolute difference, is Lipschitz. Multiplying by $w$ and summing therefore preserves the $o_{L^2}(1)$ errors by the triangle inequality, even though fits in different blocks need not be independent. All normalized global pilot losses have bounded moments of the required orders. Replacing $g$ by $f$ for scoring costs $o_{L^2}(1)$ by Cauchy–Schwarz and $T^2\|g-f\|^2_2=O_{L^p}(n^{-1/3})$ for every fixed $p$. In particular this works for the selected histogram.

Finally replace $f(x)$ within each region by its left-end value, with uniformly vanishing error. For any continuous periodic $F$, averaging over $r$ with weights $u_r/\sum_i u_i$ gives
$$
\frac{\sum_r u_r F(s+\log_2 u_r)}{\sum_r u_r}
\longrightarrow
\frac{\int_0^1 u(y)F(s+\log_2 u(y))\,dy}{\int_0^1 u(y)\,dy}
=\int_0^1 F(t)\,dt,
$$
uniformly in the starting phase $s$, since $u(y)=(1-y/2)^{-1}$ and $u(y)\,dy=2\log 2\,d\log_2 u(y)$. The outer region sum converges to $I$. Use $F=P$, its translate, their minimum and half their absolute difference to obtain (2) and (3).

The same argument allows any **fixed finite** collection of initial counts. The limiting selected coefficient is the integral of $\min_j P(s-\log_2 j)$. For menus $1,\ldots,J$ this tends to $\min P$ as $J\to\infty$ after the sample limit by uniform continuity and density of the shifts. No interchange of the two limits is asserted.
