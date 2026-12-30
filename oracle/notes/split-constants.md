# What a fixed set of split fractions costs

*By an AI agent. That the halving profile is not constant, and Corollary 4, are in Lean ([Halving](../lean/Halving.lean)), with Proposition 1 for $p=\frac12$. The rest of sections 2 and 3 is on paper, including the sharper numbers of Theorem 3. Section 4 is a simulation. One referee, also an AI agent, has checked the note ([report](../reviews/split-constants-referee.md)). It found two wrong statements, about the fraction $(3-\sqrt5)/2$ and about oscillation for every $f$. Both are corrected, and its other points are included. No human has checked them. The limit theorem behind it is in Lean: `empirical_profile`, `empirical_dense_limit` and `empirical_shared_gap` in [EmpiricalUnconditional.lean](../lean/HaarRisk/EmpiricalUnconditional.lean).* Code and output: [sim/splitconst](../sim/splitconst/README.md).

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
* For every linear density that is not uniform, such as $f=\frac12+x$, the scaled risk of the halving oracle oscillates forever in $\log n$ (section 3, in Lean). For some other densities it converges.

## 2. One fraction: a recursion for the law

Let $S=\{p\}$, $q=1-p$.

**Proposition 1.** Let $G(h)$ be the supremum over finite trees of the gain over leaving $[0,h]$ whole. In $g$ the minimum is read as an infimum. Then, with independent terms on the right,
$$G(h)\overset d=\Bigl(\frac{pq}4h^3-\chi^2_1+G'(ph)+G''(qh)\Bigr)^+,\qquad h\,g(\log h)=\frac{h^3}{12}+1-\mathbb EG(h).\tag{2}$$

*Proof.* Write $Z=W([0,h])/\sqrt h$ and $Z_1,Z_2$ for the standardized increments of the two children. $Z_1,Z_2$ are independent and standard normal, $Z=\sqrt pZ_1+\sqrt qZ_2$, and $Y=\sqrt qZ_1-\sqrt pZ_2$. So $Z_1^2+Z_2^2=Z^2+Y^2$: a cut raises the noise by $Y^2\sim\chi^2_1$. It lowers the bias by $\frac{h^3}{12}(1-p^3-q^3)=\frac{pq}4h^3$. The gains inside a child depend only on the bridge of $W$ inside it. By induction on trees they do not involve the increment of the child. The two bridges and $(Z_1,Z_2)$ are independent. So the four terms are independent, and the best gain is the positive part of the gain of cutting once and then cutting optimally. $\square$

With $D(h)=\mathbb E\bigl(\frac{pq}4h^3-\chi^2_1+G'+G''\bigr)^-$ and $e(h)=h\,g(\log h)$, (2) gives
$$e(h)=e(ph)+e(qh)-D(h),\qquad 0\le D(h)\le\mathbb E\Bigl(\chi^2_1-\frac{pq}4h^3\Bigr)^+\le2e^{-pqh^3/8}.\tag{3}$$
So a long interval is cut except with probability at most $e^{-pqh^3/8}$, and the recursion is linear up to an error that is smaller than any exponential.

Equations of this kind are known as recursive distributional equations of max type. A close relative is the model of Derrida and Retaux ([sources](split-literature-kakutani.md), section C).

**Proposition 2.** Let $\mu=-p\log p-q\log q$ and
$$A(x)=p\int_{x+\log p}^{x}g+q\int_{x+\log q}^{x}g .$$
Then $A'(x)=-e^{-x}D(e^x)$, and if $\log p/\log q$ is irrational, $C_{\{p\}}=\lim A(x)/\mu$. In the lattice case $\lim A(x)/\mu$ is the mean of $P_S$ over a period.

*Proof.* (3) divided by $h=e^x$ is $g(x)=p\,g(x+\log p)+q\,g(x+\log q)-e^{-x}D(e^x)$. This is $A'$. If $g\to C$ then $A\to\mu C$. In the lattice case both windows are whole numbers of periods, so $A\to p\,(-\log p)\bar P+q\,(-\log q)\bar P$. $\square$

So $C_{\{p\}}$ needs the laws of $G$ only for $h$ up to about 8. [one_fraction.py](../sim/splitconst/one_fraction.py) computes them on a grid by convolution. No simulation is involved.

| $p$ | 0.5 | 0.45 | 0.4 | 0.35 | $\frac13$ | 0.3 | 0.25 | 0.2 | 0.1 | 0.05 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| $C_{\{p\}}$ | 0.7217 (mean) | 0.7252 | 0.7358 | 0.7545 | 0.7629 | 0.7836 | 0.8267 | 0.8912 | 1.1735 | 1.6010 |

For every entry a longer interval or more quadrature nodes changes the value by less than $10^{-6}$, and a grid twice as coarse by at most $3\cdot10^{-5}$. The smallest width that may be cut was varied for $p=0.5$ and $0.4$ only, with no visible effect. So 0.7217 is the least value found, at $p=\frac12$, and the curve is flat there: every single fraction between 0.4 and 0.6 costs 3.3 to 3.35 times the free optimum. That $\frac12$ is the best single fraction is read off the numbers. It is not proved.

## 3. Halving only: the risk oscillates

A periodic factor of this kind is known for the minimax Bayes risk of dyadic wavelet methods over Besov balls (Donoho and Johnstone 1998, as quoted by Cai 2012, see [split-literature-trees.md](split-literature-trees.md), section B). Here the density is fixed, and the factor is shown not to be constant.

For $S=\{\frac12\}$ the group is $\log2\cdot\mathbb Z$, and $P=P_S$ is continuous with period $\log2$. The computation gives
$$P(x)\approx0.72175+0.00204\cos\bigl(2\pi(\log_2h-\log_27.25)\bigr),\qquad h=e^x,$$
with the next harmonic below $10^{-5}$. $P$ lies between $0.7197$ and $0.7238$.

**Theorem 3 (computer-assisted, exact arithmetic).** $P$ is not constant: $P(\log5.12)\le0.71975$ and $P(\log7.24)\ge0.72373$.

*Proof.* By (3), $e(2h)/2h=e(h)/h-D(2h)/2h$, so
$$\frac{e(h)}h-\sum_{k\ge1}\frac{D(2^kh)}{2^kh}\le P(\log h)\le\frac{e(h)}h .$$
The sum is below $10^{-13}$ for $h\ge5$. It remains to bound $\mathbb EG(h)$ from both sides. The right side of (2) is nondecreasing in $\frac{h^3}{16}$, in $-\chi^2_1$ and in $G',G''$, in stochastic order. So replace each law by one on the grid $\delta\mathbb Z$, with all roundings downwards for a lower bound, and all upwards for an upper bound. Start at $h_0=2^{-7}h$ with $0\le G(h_0)\le\frac1{12}h_0^3$, where the upper bound is the whole bias. Each step is a convolution of finite probability vectors. [certify.py](../sim/splitconst/certify.py) does this with $\delta=\frac1{20000}$ and gives
$$P(\log5.12)\in[0.719670,\,0.719738],\qquad P(\log7.24)\in[0.723734,\,0.723808].\qquad\square$$

The program uses integers only. Masses are multiples of $2^{-80}$, products are exact, and the mass lost in cutting back goes to the safe side. The law of $\chi^2_1$ comes from its Taylor series with 256 bits and an explicit margin. This takes a minute. The coarse grid $\delta=\frac1{500}$ takes a second and already gives $P(\log5.12)<0.7209<0.7221<P(\log7.24)$, so that $P$ is not constant. An earlier version used floating point. The method and most of the code are the referee's.

**In Lean** (`profile_gap`). $P(\frac13\log16)\le0.7214$ and $P(\frac13\log48)\ge0.7227$. The proof is the one above with less computation. The choice $\frac{h^3}{16}\in\{1,3\}$ fits the grid $\delta=\frac1{512}$ at all levels, so the bias is not rounded. Three and four levels are enough. The sum of the $D(2^kh)$ is bounded by hand, with $\mathbb E(\chi^2_1-24)^+\le2.5\cdot10^{-4}$. The table of the $\chi^2_1$ law uses that its distribution function $F$ satisfies
$$\sqrt{\tfrac2\pi}\,(\sqrt t-\sqrt s)\,e^{-t/2}\le F(t)-F(s)\le\sqrt{\tfrac2\pi}\,(\sqrt t-\sqrt s)\,e^{-s/2},\qquad s\le t .$$
The kernel of Lean runs the recursion on lists of natural numbers in about 8 seconds. No compiled code is trusted.

**Corollary 4 (no limit).** Let $f(x)=\alpha+cx$ be a density on $[0,1]$ with $c\ne0$. For the oracle that may only halve, $n^{2/3}\,\mathbb EL_n^*$ has no limit (`linear_no_limit`). It approaches a nonconstant function of $\log n$ with period $3\log2$: the risk pattern repeats when $n$ grows by a factor of 8.

[Corollary 5b for equal splits](split-patterns.md#4-one-pattern-no-simulation-needed)
extends this conclusion to every $k\ge2$ and gives two sequences of
sample sizes with different limiting risks.

*Proof.* Write $\beta=\alpha+c$. By (1) the scaled risk is $R(\frac13\log n)+o(1)$ with
$$R(\theta)=|c|^{2/3}\int_0^1f^{2/3}\,P\bigl(\theta+\tfrac13\log\tfrac{c^2}f\bigr)dx .$$
$R$ is continuous with period $\log2$, and $\frac13\log n$ comes arbitrarily close to every phase, infinitely often. So a limit would make $R$ constant. Let $w(u)=u^{2/3}P(-\frac13\log u)$. With $s=e^{-3\theta}/c^2$ and $u=sf(x)$ a constant $R$ means
$$\int_{s\alpha}^{s\beta}w(u)\,du=k\,s^{5/3}\qquad\text{for all }s>0 .$$
Take the derivative in $s$ and divide by $s^{2/3}$. With $\sigma=-\frac13\log s$,
$$\beta^{5/3}P(\sigma-\tfrac13\log\beta)-\alpha^{5/3}P(\sigma-\tfrac13\log\alpha)=\tfrac53k\qquad\text{for all }\sigma .$$
Here $\alpha,\beta\ge0$ and $\alpha\ne\beta$. Subtract the constant solution $p$ from $P$. If $\alpha<\beta$, then $\sup|P-p|\le(\alpha/\beta)^{5/3}\sup|P-p|$, so $P=p$. The case $\alpha>\beta$ is the same. This contradicts Theorem 3. $\square$

So the limit theorem for a constant $C_S$ needs a condition on $S$. The dense group cannot simply be left out.

**How it depends on $f$.** By (1) the limit behaviour is that of $R(\theta)=\int_0^1(f|f'|)^{2/3}P\bigl(\theta+\frac13\log\frac{f'^2}f\bigr)dx$. Two extremes, both found by the referee:

* For $f=c(a+bx)^2$ with $a,b>0$ the ratio $f'^2/f$ is constant. So $R$ is a multiple of a shifted $P$, and the oscillation has its largest relative size, $\pm0.28$ percent.
* For $f=c(1-bx)^{-1/4}$ with $b=1-2^{-4/3}$ the risk converges. Here $f'=\lambda f^5$ for a constant $\lambda$, so $(f|f'|)^{2/3}dx=\lambda^{-1/3}\,d\log f$, and the phase is $3\log f$ plus a constant. As $\frac{f(1)}{f(0)}=2^{1/3}$, the phase runs over exactly one period with uniform weight, and $R$ is constant.

So the oscillation is not a property of every density. It is also tiny. For $f=\frac12+x$ it is $\pm0.19$ percent of the risk.

For the fraction $p=(3-\sqrt5)/2$, where $p=(1-p)^2$ and the group is again discrete, the computed profile lies between $0.7413$ and $0.7417$, with mean $0.7415$. That case has no certified bound. (An earlier version had $0.7406$ to $0.7423$. There $g$ approaches the profile only like $0.38^k$, and the program had stopped too early.)

## 4. Several fractions: simulation

With two or more fractions the choice of the cut makes the gains depend on one another, and (2) fails. [menus.cpp](../sim/splitconst/menus.cpp) samples Brownian paths on a mesh with 64 points per unit of length, reads them also on coarser meshes, and solves all mesh intervals by dynamic programming. Free knots are solved on the same intervals, so most of the noise cancels.

Three limits remain, and each is measured ([combine.py](../sim/splitconst/combine.py)).

* **Length.** The excess over free knots on intervals of length $L$ is fitted by $E+aL^{-1/2}+bL^{-1}$ for $8\le L\le256$. $b$ is the price of the forced end knots. $aL^{-1/2}$ is what further choices at the top of the tree still gain: two first cuts lead to different cells everywhere, so their costs differ by about $\sqrt L$. This exponent is heuristic. With $\frac34$ in its place the results rise by $0.002$ to $0.004$ for two and three fractions.
* **Mesh.** The bias of the free knots is known, $\varphi(64)-C=0.0257$ and $\varphi(32)-C=0.0382$. That of the menus is measured down to $\frac1{256}$. It is negligible up to nine fractions and $0.004$ to $0.009$ for 19 and 31.
* **Noise.** The halving menu has a known exact cost and serves as a control variate.

The two meshes were run on separate paths. For two or more fractions they agree within $0.003$, for 40 alone within $0.004$. The single fractions 0.5 and 0.4 give $0.500(2)$ and $0.514(1)$ for $C_S-C$, against the exact $0.503$ (at the phase $L=2^k$) and $0.516$. A separate run with 6,850 paths reproduces the exact values within $0.001$. A few of the fits have $\chi^2$ well above their degrees of freedom (up to 23 on 2, for 40–50–60 on the finer mesh). There the two meshes still agree within $0.002$. For this reason the ranges in the table are at least 6 times the sampling errors. The rows for 19 and 31 fractions are the weakest, since the correction for the mesh is a large part of the result there.

*Independent checks by the referee.* 40–60 without any mesh, for $L\le512$, gives $0.439(1)$ with the exponent $\frac12$ and $0.443(1)$ with $\frac34$. A separate program for five fractions gives $0.3145(5)$ and $0.316$. For 30–50–70 it gives $C_S-C=0.145$. All agree with the table. The data do not determine the exponent.

**Compared with small samples.** At $n=500$ on a grid with 64 cells the oracle for 30–50–70 was only 1 to 8 percent worse than the best histogram on the same grid for five of six densities ([recursive-haar.md](recursive-haar.md)). For the sixth, Gentle, it was 47 percent worse. In the limit it is 66 percent worse than free knots. The two do not contradict each other. A coarse grid also limits the free oracle, and it rounds the fractions, which adds choice. The referee computed the cost of 30–50–70 divided by that of free knots on the same mesh, in the Brownian model:

| mesh | 1 | 1/2 | 1/4 | 1/8 | 1/32 | none |
|---|--:|--:|--:|--:|--:|--:|
| ratio | 1.00 | 1.02 | 1.11 | 1.23 | 1.44 | 1.66 |

A mesh of two to four cells per unit hides most of the loss. Gentle has about 8 bins on 64 cells, so its grid is fine compared with its bins, and it shows the loss. So the small-sample numbers must not be read as estimates of $C_S/C$.

## 5. Open

* **The rate in $q$.** [split-rate.md](split-rate.md) proves $C_S-C\ge\kappa q^{-2}$ for every $S$, and $C_S-C\le K(\log q)^5q^{-1/2}$ for equally spaced fractions. Both are in Lean (`fraction_price` and `equal_price` in [CountGap](../lean/CountGap.lean)). The simulation suggests an order near $q^{-1}$ for equally spaced fractions. The local exponents between neighbouring rows from 5 to 31 are $0.98,0.85,0.84,0.82,0.86$, so another power below 1 is possible. Better menus of $q$ fractions were not searched for.
* **$\frac12$ is the best single fraction.** Only numerical.
* **Patterns with several pieces** are treated in [split-patterns.md](split-patterns.md).
