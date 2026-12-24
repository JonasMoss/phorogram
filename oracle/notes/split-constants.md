# What a fixed set of split fractions costs

*By an AI agent. The proofs in sections 2 and 3 are on paper, with a computed bound in section 3. They are not refereed and not in Lean. Section 4 is a simulation. The limit theorem behind it is in Lean: `empirical_profile`, `empirical_dense_limit` and `empirical_shared_gap` in [EmpiricalUnconditional.lean](../lean/HaarRisk/EmpiricalUnconditional.lean).* Code and output: [sim/splitconst](../sim/splitconst/README.md).

## 1. Setting and results

$S\subset(0,1)$ is a finite set of split fractions. An oracle starts with $[0,1]$. At each interval $[l,r]$ it stops or cuts at $l+p(r-l)$ with $p\in S$. It knows the sample and $f$ and minimizes integrated squared error with empirical heights. By the Lean theorems its risk is, for each fixed $f\in H^1[0,1]$,
$$n^{2/3}\,\mathbb E L_n^*=\int_0^1(f|f'|)^{2/3}\,P_S\!\Bigl(\tfrac13\log n+\tfrac13\log\tfrac{f'^2}f\Bigr)dx+o(1),\tag{1}$$
and $P_S$ is one number $C_S$ if the numbers $-\log p,-\log(1-p)$, $p\in S$, generate a dense group. In the Brownian model of [recursive-phase.md](recursive-phase.md),
$$P_S(x)=\lim_k g(x+x_k),\qquad g(\log h)=\frac1h\,\mathbb E\min_T\sum_{I\in T}\Bigl(\frac{|I|^3}{12}+\frac{W(I)^2}{|I|}\Bigr),$$
where $T$ runs over the trees on $[0,h]$ and $x_k\to\infty$ in the group. Free knots have $C\approx0.2197$.

| Allowed cuts | $q$ | $C_S$ | $C_S/C$ | Basis |
|---|--:|--:|--:|---|
| free knots | | 0.2197 | 1 | earlier simulation |
| 50 | 1 | 0.7217 on average, 0.7197 to 0.7238 | 3.29 | numerical, no simulation |
| 40 | 1 | 0.7358 | 3.35 | numerical, no simulation |
| 40–60 | 2 | 0.440(6) | 2.0 | simulation |
| 35–65 | 2 | 0.434(6) | 2.0 | simulation |
| 30–50–70 | 3 | 0.365(4) | 1.66 | simulation |
| $\frac16,\dots,\frac56$ | 5 | 0.315(2) | 1.43 | simulation |
| $\frac18,\dots,\frac78$ | 7 | 0.288(2) | 1.31 | simulation |
| $\frac1{10},\dots,\frac9{10}$ | 9 | 0.275(1) | 1.25 | simulation |
| 15 equally spaced | 15 | 0.256(1) | 1.16 | simulation |
| 19 equally spaced | 19 | 0.249(1) | 1.13 | simulation |
| 31 equally spaced | 31 | 0.239(2) | 1.09 | simulation |

In brackets is a range in units of the last digit, with a judgement on the extrapolations (section 4).

* The price of few fractions is large in the limit. Halving more than triples the leading risk, and 40–60 doubles it.
* For $q$ equally spaced fractions $C_S-C$ is about $0.5/q$ in the range computed. So a loss of 10 percent takes about 30 fractions.
* With one fraction the oracle does not gain from an uneven cut. With two, the exact place hardly matters between 30–70 and 40–60.
* The halving oracle has a risk that oscillates forever in $\log n$ (section 3, proved with a computed bound).

## 2. One fraction: a recursion for the law

Let $S=\{p\}$, $q=1-p$.

**Proposition 1.** Let $G(h)$ be the largest gain that cutting can give over leaving $[0,h]$ whole. Then, with independent terms on the right,
$$G(h)\overset d=\Bigl(\frac{pq}4h^3-\chi^2_1+G'(ph)+G''(qh)\Bigr)^+,\qquad h\,g(\log h)=\frac{h^3}{12}+1-\mathbb EG(h).\tag{2}$$

*Proof.* Write $Z=W([0,h])/\sqrt h$ and $Z_1,Z_2$ for the standardized increments of the two children. $Z_1,Z_2$ are independent and standard normal, $Z=\sqrt pZ_1+\sqrt qZ_2$, and $Y=\sqrt qZ_1-\sqrt pZ_2$. So $Z_1^2+Z_2^2=Z^2+Y^2$: a cut raises the noise by $Y^2\sim\chi^2_1$. It lowers the bias by $\frac{h^3}{12}(1-p^3-q^3)=\frac{pq}4h^3$. The gains inside a child depend only on the bridge of $W$ inside it. By induction on trees they do not involve the increment of the child. The two bridges and $(Z_1,Z_2)$ are independent. So the four terms are independent, and the best gain is the positive part of the gain of cutting once and then cutting optimally. $\square$

With $D(h)=\mathbb E\bigl(\frac{pq}4h^3-\chi^2_1+G'+G''\bigr)^-$ and $e(h)=h\,g(\log h)$, (2) gives
$$e(h)=e(ph)+e(qh)-D(h),\qquad 0\le D(h)\le\mathbb E\Bigl(\chi^2_1-\frac{pq}4h^3\Bigr)^+\le2e^{-pqh^3/8}.\tag{3}$$
So long intervals are always cut, and the recursion is linear up to an error that is smaller than any exponential.

**Proposition 2.** Let $\mu=-p\log p-q\log q$ and
$$A(x)=p\int_{x+\log p}^{x}g+q\int_{x+\log q}^{x}g .$$
Then $A'(x)=-e^{-x}D(e^x)$, and if $\log p/\log q$ is irrational, $C_{\{p\}}=\lim A(x)/\mu$. In the lattice case $\lim A(x)/\mu$ is the mean of $P_S$ over a period.

*Proof.* (3) divided by $h=e^x$ is $g(x)=p\,g(x+\log p)+q\,g(x+\log q)-e^{-x}D(e^x)$. This is $A'$. If $g\to C$ then $A\to\mu C$. In the lattice case with period $\tau$ integrate over $x$ in a period: both windows are multiples of $\tau$, so $A\to p\,(-\log p)\bar P+q\,(-\log q)\bar P$. $\square$

So $C_{\{p\}}$ needs the laws of $G$ only for $h$ up to about 8. [one_fraction.py](../sim/splitconst/one_fraction.py) computes them on a grid by convolution. No simulation is involved.

| $p$ | 0.5 | 0.45 | 0.4 | 0.35 | $\frac13$ | 0.3 | 0.25 | 0.2 | 0.1 | 0.05 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| $C_{\{p\}}$ | 0.7217 (mean) | 0.7252 | 0.7358 | 0.7545 | 0.7629 | 0.7836 | 0.8267 | 0.8912 | 1.1735 | 1.6009 |

A change of the grid, of the smallest width that may be cut, of the longest interval or of the number of quadrature nodes moves the entries by at most $2\cdot10^{-5}$. So 0.7217 is the least value found, at $p=\frac12$, and the curve is flat there: every single fraction between 0.4 and 0.6 costs 3.3 to 3.35 times the free optimum. That $\frac12$ is the best single fraction is read off the numbers. It is not proved.

## 3. Halving only: the risk oscillates

For $S=\{\frac12\}$ the group is $\log2\cdot\mathbb Z$, and $P=P_S$ is continuous with period $\log2$. The computation gives
$$P(x)\approx0.72175+0.00204\cos\bigl(2\pi(\log_2h-\log_27.25)\bigr),\qquad h=e^x,$$
with the next harmonic below $10^{-5}$. $P$ lies between $0.7197$ and $0.7238$.

**Theorem 3 (computer-assisted).** $P$ is not constant: $P(\log5.12)\le0.71975$ and $P(\log7.24)\ge0.72373$.

*Proof.* By (3), $e(2h)/2h=e(h)/h-D(2h)/2h$, so
$$\frac{e(h)}h-\sum_{k\ge1}\frac{D(2^kh)}{2^kh}\le P(\log h)\le\frac{e(h)}h .$$
The sum is below $10^{-13}$ for $h\ge5$. It remains to bound $\mathbb EG(h)$ from both sides. The right side of (2) is nondecreasing in $\frac{h^3}{16}$, in $-\chi^2_1$ and in $G',G''$, in stochastic order. So replace each law by one on the grid $\delta\mathbb Z$, with all roundings downwards for a lower bound, and all upwards for an upper bound. Start at $h_0=2^{-8}h$ with $0\le G(h_0)\le\frac1{12}h_0^3$, where the upper bound is the whole bias. Each step is a convolution of finite probability vectors. [certify.py](../sim/splitconst/certify.py) does this with $\delta=5\cdot10^{-5}$ and gives
$$P(\log5.12)\in[0.71966,\,0.71974],\qquad P(\log7.24)\in[0.72373,\,0.72381].\qquad\square$$

The convolutions are done in double precision with the fast Fourier transform. The totals of the laws are 1 up to $2\cdot10^{-14}$, and $10^{-6}$ is allowed for all rounding errors together. This allowance is an estimate and not interval arithmetic. The gap between the two values is $0.004$.

**Corollary 4 (no limit).** Let $f(x)=\frac12+x$ on $[0,1]$. For the oracle that may only halve, $n^{2/3}\,\mathbb EL_n^*$ has no limit. It approaches a nonconstant function of $\log n$ with period $3\log2$: the risk pattern repeats when $n$ grows by a factor of 8.

*Proof.* By (1) it is $R(\frac13\log n)+o(1)$ with $R(\theta)=\int_{1/2}^{3/2}u^{2/3}P(\theta-\frac13\log u)\,du$. Let $c_k$ be the Fourier coefficients of $P$ and $\omega=2\pi/\log2$. Those of $R$ are
$$c_k\int_{1/2}^{3/2}u^{2/3-ik\omega/3}du=c_k\,\frac{(\frac32)^{a}-(\frac12)^{a}}a,\qquad a=\tfrac53-\tfrac{ik\omega}3 .$$
The two powers have different moduli, so the factor is never zero. By Theorem 3 some $c_k$ with $k\ne0$ is not zero. So $R$ is continuous, periodic and not constant. The steps of $\frac13\log n$ tend to zero, so $\frac13\log n$ comes arbitrarily close to every phase, infinitely often. $\square$

The oscillation is tiny. For this $f$ it is $\pm0.19$ percent of the risk. For the fraction $p=(3-\sqrt5)/2$, where $p=(1-p)^2$ and the group is again discrete, the computed profile lies between $0.7406$ and $0.7423$. That case has no certified bound.

## 4. Several fractions: simulation

With two or more fractions the choice of the cut makes the gains depend on one another, and (2) fails. [menus.cpp](../sim/splitconst/menus.cpp) samples Brownian paths on a mesh with 64 points per unit of length, reads them also on coarser meshes, and solves all mesh intervals by dynamic programming. Free knots are solved on the same intervals, so most of the noise cancels.

Three limits remain, and each is measured ([combine.py](../sim/splitconst/combine.py)).

* **Length.** The excess over free knots on intervals of length $L$ is fitted by $E+aL^{-1/2}+bL^{-1}$ for $8\le L\le256$. $b$ is the price of the forced end knots. $aL^{-1/2}$ is what further choices at the top of the tree still gain: two first cuts lead to different cells everywhere, so their costs differ by about $\sqrt L$. This exponent is heuristic. With $\frac34$ in its place the results rise by $0.002$ to $0.004$ for two and three fractions.
* **Mesh.** The bias of the free knots is known, $\varphi(64)-C=0.0257$ and $\varphi(32)-C=0.0382$. That of the menus is measured down to $\frac1{256}$. It is negligible up to nine fractions and $0.004$ to $0.009$ for 19 and 31.
* **Noise.** The halving menu has a known exact cost and serves as a control variate.

The two meshes were run on separate paths. They agree within $0.003$. The single fractions 0.5 and 0.4 give $0.500(2)$ and $0.514(1)$ for $C_S-C$, against the exact $0.503$ (at the phase $L=2^k$) and $0.516$. A separate run with 6,850 paths reproduces the exact values within $0.001$. A few of the fits have $\chi^2$ well above their degrees of freedom (up to 23 on 2, for 40–50–60 on the finer mesh). There the two meshes still agree within $0.002$. For this reason the ranges in the table are 6 to 10 times the sampling errors.

**Compared with small samples.** At $n=500$ on a grid with 64 cells the oracle for 30–50–70 was only 1 to 8 percent worse than the best histogram on the same grid for five of six densities ([recursive-haar.md](recursive-haar.md)). In the limit it is 66 percent worse than free knots. The two do not contradict each other. A coarse grid also limits the free oracle, and it rounds the fractions, which adds choice. In the simulation here the excess of 30–50–70 is $0.107$ on the mesh $\frac1{32}$ and $0.145$ on none. So the small-sample numbers must not be read as estimates of $C_S/C$.

## 5. Open

* **The rate in $q$.** Lean has $C_S-C\ge\kappa(q+1)^{-10}$. The simulation suggests an order near $q^{-1}$ for equally spaced fractions, far above this bound. The local exponents between neighbouring rows from 5 to 31 are $0.98,0.85,0.84,0.82,0.86$, so another power below 1 is possible. Better menus of $q$ fractions were not searched for.
* **Theorem 3 in interval arithmetic or in Lean.** The recursion (2) on a finite grid is a finite computation.
* **$\frac12$ is the best single fraction.** Only numerical.
* **Patterns with several pieces** in place of one cut, as in generalized Kakutani splitting. Proposition 1 extends: a cut into $k$ pieces costs $\chi^2_{k-1}$. So a single pattern can be computed without simulation too.
