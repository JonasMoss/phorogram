# Regular histograms: what hindsight is worth at second order

Status: paper proof. Lean verifies parts 1 and 2 of Theorem 1 ([details](regular-second-order-lean.md)). For part 3 it verifies agreement of the winners with probability tending to one and $\Gamma_{n_j}=o(\gamma_{n_j})$. The faster decay in P6 remains on paper. Two AI referees checked it and this version includes their repairs, among them a corrected counterexample (P6) and a pilot rule without sample splitting (P8). No human has refereed it. Two steps rest on cited theorems (KMT, and Gaussian comparison for maxima of Wiener functionals). Prior literature has not been searched properly.

[regular-grid.tex](../note/regular-grid.tex) shows that choosing a regular grid after seeing the sample gains nothing at first order. This note finds the next term on $[0,1]$ with $m$ equal bins, and says when a data-driven rule attains it.

## Setting

$f\in H^1[0,1]$ is a density, not uniform. $A=\int f'^2>0$, $m_0=(An/6)^{1/3}$. $\hat f_m$ is the histogram and $f_m$ the bin averages of $f$. Write
$L(m)=\|\hat f_m-f\|_2^2$, $M(m)=\mathbb E L(m)$, $m^*=\arg\min M$, $\tilde m=\arg\min L$, and
$$\Gamma_n=M(m^*)-\mathbb E\min_mL(m)\ge0,\qquad \gamma_n=\frac{\|f\|_2\sqrt{m_0\log m_0}}{n}\asymp n^{-5/6}\sqrt{\log n}.$$
Let $\omega(\delta)$ be the $L^2$ modulus of $f'$, that is $\sup_{0<t\le\delta}\|f'(\cdot+t)-f'\|_{L^2(0,1-t)}$. Condition **(S)** is $\omega(\delta)=O(\delta^{1/2})$. It holds for $f\in H^{3/2}$, and when $f'$ has bounded variation (kinks are allowed).

## Theorem 1 (oracles)

1. For every such $f$, $\limsup\Gamma_n/\gamma_n\le 2/\sqrt3$.
2. Under (S), $\Gamma_n/\gamma_n\to1$. Also $(M(m^*)-L(\tilde m))/\gamma_n\to1$ in probability.
3. For every $s<3/2$ there are a density $f\in H^s[0,1]$ and $n_j\to\infty$ with $\Gamma_{n_j}=O(n_j^{-C})$ for every $C$, and $P(\tilde m=m^*)\to1$ along $n_j$.

So the smoothness threshold in the Sobolev scale is $3/2$. Relative to the risk, the gain in (2) is $\frac23\|f\|_2\sqrt{\log m_0/m_0}\,(1+o(1))$.

## Theorem 2 (pilots)

Let $\hat m$ minimize $\|\hat f_m-g\|_2^2$ over $n^{1/3}/\log n\le m\le n^{1/3}\log n$.

1. **Any pilot, same sample, any nonuniform $f\in H^1$.** Let $g\in H^1$ depend on the sample in any way. If $\|g'-f'\|_2=o_p(n^{-1/6}\sqrt{\log n})$, then $L(\hat m)-L(\tilde m)=o_p(n^{-5/6}\sqrt{\log n})$.
2. **A rule for all of (S).** Let $g$ be the least squares linear spline with $K=\lceil cn^{1/4}\rceil$ equal cells, $c>0$ fixed, from the same sample. If $f$ is not uniform and (S) holds, then $(M(m^*)-L(\hat m))/\gamma_n\to1$ in probability, as for the hindsight oracle.

For $f\in H^{7/4}$ the least squares linear spline with $\lceil n^{2/9}\rceil$ equal cells meets the condition in part 1, since both bias and noise of its derivative are $O(n^{-1/6})$. Boundary bias matters here: a cosine series or an uncorrected kernel estimate need not satisfy the condition, even for smooth $f$. Part 2 reaches the threshold of Theorem 1.

## Proofs

**P1. Bias.** Let $u=f'$, with bin means $u_m$. On a bin with center $c$ and mean slope $\bar u$, $f-f_m=\bar u(x-c)+\rho$, where $\rho'=u-\bar u$. By Poincaré $\|\rho\|\le\|u-u_m\|/(\pi m)$, and $\|u-u_m\|\le\omega(1/m)$. Since $\sum h\bar u^2=A-\|u-u_m\|^2$,
$$\Big|\|f-f_m\|^2-\frac{A}{12m^2}\Big|\le Cm^{-2}\big(\|f'\|\,\omega(1/m)+\omega(1/m)^2\big).$$
Under (S) the error is $O(m^{-5/2})=O(n^{-5/6})$ for $m\asymp n^{1/3}$, which is $o(\gamma_n)$. So $M(m)=\frac mn+\frac A{12m^2}+\text{const}+o(\gamma_n)$. For general $f\in H^1$ the relative error is only $o(1)$.

**P2. Noise.** $L(m)=M(m)+D_m$ with $D_m=m\sum_i(\hat p_i-p_i)^2-\mathbb E[\cdot]$. By KMT, the empirical process is a Brownian bridge up to $O(\log n/\sqrt n)$ except with probability $n^{-C}$. Uniformly in $m\le n^{1/3}\log n$ this changes $D_m$ by $O(m^{3/2}n^{-3/2})$ up to logs, which is $o(\sqrt m/n)$. Replacing the bridge by Brownian motion $W$ costs $O(\log n/n)$, also off an event of probability $n^{-C}$. So
$$D_m\approx\frac1n\sum_im\big[(\Delta_iW)^2-p_i\big],$$
an element of the second chaos with variance $\sim2m\|f\|^2/n^2$ and operator norm $O(1/n)$.

**P3. Correlation.** $\mathrm{Cov}(D_m,D_{m'})\approx\frac{2mm'}{n^2}\sum_{I,J}P(I\cap J)^2$. When $|m-m'|\to\infty$ and $|m-m'|=o(m)$ the offset of the bins equidistributes locally, so the correlation tends to $\int_0^1(v^2+(1-v)^2)dv=\frac23$. The convergence is uniform over such pairs because $f^2$ is uniformly continuous. For bounded $|m-m'|$ and nonuniform $f$ the correlation can differ from $\frac23$, but such pairs are a vanishing share of a long window. Let $\bar D$ be the average of $D_m$ over a deterministic window $|m-m_0|\le\epsilon_nm_0$ with $\epsilon_n\to0$, $\epsilon_nm_0\to\infty$. It has mean $0$, and $\mathrm{Var}(D_m-\bar D)\sim\frac13\mathrm{Var}D_m\sim\frac{2m\|f\|^2}{3n^2}=:\sigma^2$.

**P4. Upper bounds.** The log Laplace transform of $D_m-\bar D$ at $\theta$ is at most $\frac{\theta^2\sigma^2}{2}(1+o(1))$ for $\theta\sigma=O(\sqrt{\log n})$, because the operator norm is $O(\sigma/\sqrt m)$. Hence the expected maximum over $N$ values is at most $\sigma\sqrt{2\log N}(1+o(1))$. 

*Localization.* Since $\Gamma_n$ is an expectation, we need $P(|\tilde m/m_0-1|>\epsilon)\le C_\epsilon n^{-C}$ for each fixed $\epsilon$, which the almost sure first-order result does not supply. For $m\le n^{1/3}\log n$, P2 and the chaos tail give $|D_m|\le C(\sqrt{m\log n}+\log n)/n$ for all $m$ at once, off an event of probability $n^{-C}$. Since $f$ is not uniform, $\|f-f_m\|^2\ge c/m^2$ for every $m$, so $M(m)\ge(1+c_\epsilon)M(m^*)$ outside $m_0(1\pm\epsilon)$, which exceeds the noise. For larger $m$, group consecutive bins into about $n^{1/3}\log n$ blocks and use Cauchy-Schwarz as in [regular-grid.tex](../note/regular-grid.tex), with a union bound over polynomially many $m$. For still larger $m$ the term $m\sum\hat p_i^2\ge m/n$ suffices. The excluded events cost at most $M(m^*)n^{-C}$ since $L\ge0$. Letting $\epsilon=\epsilon_n\to0$ slowly gives the window of P3.

*Counting.* With $N\le m_0$ this gives $\sigma\sqrt{2\log m_0}=\frac2{\sqrt3}\gamma_n$, which is 1.1. Under (S), $M(m_0+k)-M(m^*)\ge c\,k^2/(m_0n)-o(\gamma_n)$. A shell $k\asymp m_0^{3/4+\eta}$ costs $m_0^{2\eta}\sqrt{m_0}/n\gg\gamma_n$, so only $N=m_0^{3/4+o(1)}$ matters, and $\sigma\sqrt{2\cdot\frac34\log m_0}=\gamma_n$.

**P5. Lower bound.** (An elementary proof with a second moment and Gaussian concentration, without the comparison theorems cited here, is Lemma 1 in [regular-ranking.md](regular-ranking.md).) Take $S=\{m_0+Tk\}$ within distance $m_0^{3/4-\eta}$ of $m_0$, with $T\to\infty$ slowly. There $M(m)-M(m^*)=o(\gamma_n)$. After scaling to unit variance write the vector as $F_i=W^\top A_iW-\mathrm{tr}A_i$. For any centered Gaussian $Z$ with the same covariance $C$, interpolation with the smooth maximum gives
$$|\mathbb E\max F-\mathbb E\max Z|\le b\,\Delta+2b^{-1}\log d,\qquad\Delta=\mathbb E\max_{i,j}|C_{ij}-\langle\mathcal DF_i,-\mathcal D\mathcal L^{-1}F_j\rangle|,$$
for all $b>0$, where $\mathcal D$ and $\mathcal L$ are the Malliavin derivative and the Ornstein-Uhlenbeck generator ([Koike 2019](https://arxiv.org/abs/1709.00353), arXiv version, Proposition 2.1). Here the inner product is $2W^\top A_iA_jW$, with mean $C_{ij}$ and standard deviation $O(\|A_i\|_{op}\|A_j\|_{HS})=O(m_0^{-1/2})$. So $\Delta=O(m_0^{-1/2}\log m_0)$, and the best $b$ gives an error of $m_0^{-1/4}$ up to logs. The increments of $Z$ have variance at least $2(\frac13-o(1))$ in units of $\mathrm{Var}D_m$, so Sudakov-Fernique gives $\mathbb E\max\ge\sigma\sqrt{2\log|S|}(1-o(1))$. Let $\eta\to0$. By the Gaussian Poincaré inequality the variance of the maximum, also with the deterministic $M(m)$ inside, is at most $\mathbb E\sup_m\|\nabla D_m\|^2=O(m_0/n^2)=o(\gamma_n^2)$, giving convergence in probability.

**P6. Counterexample.** The [Lean example](../lean/RegularSecond/Counter/Failure.lean) uses a single density in all $H^s$ with $1\le s<3/2$. It also proves [Theorem E](regular-exact.md) on the same subsequence. The following argument aims at the stronger decay rate of part 3.

Fix $\beta>0$ with $s-1<\beta<\frac12$ and let
$$f(x)=1+(x-\tfrac12)+\sum_jw_j(x),\qquad w_j(x)=\gamma_j\frac{\sin(2\pi N_jx)}{2\pi N_j},\qquad\gamma_j=N_j^{-\beta},$$
with integers $N_1\ge2$ and $N_{j+1}\ge N_j^2$. Then $f>0$, $\int f=1$ and $f\in H^s$. Choose $n_j$ so that $m_0=N_j$ for the energy $1+\frac12\sum_{i<j}\gamma_i^2$. Take $m$ in a window around $N_j$. The risk $M(m)$ is a smooth function of $m$, minimal within $o(1)$ bins of $N_j$, plus $o(N_j^{-5/2})$, plus these isolated dips:

- **Slope with wave $j$.** On $m$ bins the sawtooth $x-c$ contains only frequencies divisible by $m$, so there is a term only at $m=N_j$. It equals $-\gamma_j/(2\pi^2N_j^2)$.
- **Wave $i<j$ with wave $j$.** The term is $-2\langle(w_i)_m,(w_j)_m\rangle$, which is zero unless $N_j\equiv\pm N_i$ mod $m$, so only at $m=N_j\pm N_i$. There it equals $-\gamma_i\gamma_j/(4\pi^2N_j^2)$ up to lower order.

Since $\gamma_i<1$, each dip of the second kind is less than half the first. (With slope $a$ in place of $1$ the condition is $\sup\gamma_i<2a$. Without it the least risk can sit at the tied pair $N_j\pm N_1$, and the argument fails.) Waves $i>j$ add a constant and $O(1/(N_iN_j))$. The term $\|w_j-(w_j)_m\|^2$ is flat at $m=N_j$. Hence $M(N_j)$ lies below every other $M(m)$ by at least $cN_j^{-2-\beta}$, which is of order $N_j^{1/2-\beta}$ noise standard deviations. By P2 and P4, $P(\tilde m\ne N_j)=O(n_j^{-C})$ for every $C$. Since $\mathbb E[M(N_j)-L(N_j)]=0$, Cauchy-Schwarz on that event gives $\Gamma_{n_j}=O(n_j^{-C})$.

**P7. Pilot identity.** With $e=g-f$, exactly,
$$L(m)=\|\hat f_m-g\|^2+C+2\langle f_m-f,e-e_m\rangle+2(P_n-P)(e_m-e),$$
with $C=2(P_n-P)e-\|e\|^2$ free of $m$. Poincaré twice bounds the first error by $2\|f'\|\|e'\|/(\pi m)^2$. For the second, integrate by parts in each bin. With $H=F_n-F$ and $H^{\rm lin}_m$ its linear interpolation at the bin edges,
$$(P_n-P)(e_m-e)=\int(H-H^{\rm lin}_m)\,e'\le\|H-H^{\rm lin}_m\|\,\|e'\|,$$
and $\|H-H_m^{\rm lin}\|=O_p((mn)^{-1/2})$ uniformly over $m$ in the range. Indeed, KMT replaces $\sqrt nH$ by a Brownian bridge composed with $F$ at a cost $O(\log n/n)$ in norm. The mean square is then $\sim1/(6mn)$, the covariance operator has norm $O(1/(m^2n))$, and Gaussian concentration with a union bound gives fluctuations $O(\sqrt{\log n}/(m\sqrt n))$. This holds for *every* $e$, so $g$ may depend on the sample in any way. For $m\asymp n^{1/3}$ both errors are $O_p(n^{-2/3}\|e'\|)$, which gives 2.1. Over the whole range both errors are $o_p(M(m))$ as soon as $\|e'\|=o_p(1)$, so $\hat m=m_0(1+o_p(1))$ and the ends of the range play no role.

**P8. The spline pilot.** The bias of $g'$ is $O(\omega(1/K))=O(K^{-1/2})$ and its noise is $O_p(K^{3/2}n^{-1/2})$, so $\|e'\|=O_p(n^{-1/8})$. By P7, $\hat m=m_0(1+o_p(1))$. Let $\kappa=\langle f',e'\rangle=O_p(n^{-1/8})=O_p(m_0^{-3/8})$. P7 alone bounds the stochastic error by $n^{-2/3-1/8}$, which is too large, so the structure of $g$ is needed.

- *Smooth part.* The squared jumps of $g'$ sum to $O_p(K(\|e'\|^2+\omega(1/K)^2))=O_p(1)$, and each bin holds at most one knot. So $g'$ has bin oscillation $O_p(m^{-1/2})$, and the bilinear version of P1 gives
$$2\langle f_m-f,e-e_m\rangle=-\frac{\kappa}{6m^2}+O_p(m^{-5/2}).$$
On $|m-m_0|\le m_0^{3/4+\eta}$ the first term is free of $m$ up to $O_p(\kappa m_0^{-9/4+\eta})=O_p(m_0^{-21/8+\eta})=o_p(\gamma_n)$ for small $\eta$. Outside that window it varies by at most $O_p(\kappa)|m-m_0|/n$, against a growth of the risk of order $(m-m_0)^2/(m_0n)$, so the shells in P4 still exclude those $m$.
- *Stochastic part, bias of the pilot.* Let $\Pi$ project on the spline space and write $e=(\Pi f-f)+\sum_l\xi(\phi_l)\phi_l$, with $\xi=P_n-P$ and $\phi_l$ an orthonormal basis. The first piece is not random and has slope error $O(n^{-1/8})$. Bernstein and a union bound over $m$ give $O_p(n^{-5/6-1/8}\sqrt{\log n})$.
- *Stochastic part, noise of the pilot.* The rest is $T_m=-\sum_l\xi(\phi_l)\,\xi(\phi_l-(\phi_l)_m)$. By Cauchy-Schwarz $|T_m|$ is at most the product of
$$\Big(\sum_l\xi(\phi_l)^2\Big)^{1/2}=O_p\big(\sqrt{K/n}\big),\qquad\Big(\sum_l\xi(\phi_l-(\phi_l)_m)^2\Big)^{1/2}=O_p\big(\sqrt{K/n}\,K/m\big).$$
The second uses $\|\phi-\phi_m\|\le\|\phi'\|/(\pi m)\le CK\|\phi\|/m$ on the spline space. It is uniform in $m$ by Talagrand's inequality: the fluctuation is $O(\sqrt{\log n/n}\,K/m)$, smaller than the mean because $\log n\ll K$. So $\sup_m|T_m|=O_p(K^2/(m_0n))=O_p(n^{-5/6})=o_p(\gamma_n)$.

On the window the criterion is therefore $L(m)$ plus a term free of $m$ plus $o_p(\gamma_n)$. Hence $L(\hat m)\le L(\tilde m)+o_p(\gamma_n)$, and Theorem 1.2 finishes. $\square$

**Remark.** For a pilot from an independent sample, the first thing to get right is the slope energy: $\langle f',e'\rangle/A=o_p(n^{-1/12}(\log n)^{1/4})$ is what keeps the minimizer close enough to $m_0$, and a larger error costs a fixed multiple of $\gamma_n$ or more. One also needs $\|e'\|\to0$ and bin oscillation of $g'$ of order $m^{-1/2}$. A pilot from the same sample has further terms, as in $T_m$.

## Checks

[gain.py](../sim/regular/gain.py): $\Gamma_n/\gamma_n$ for $f=1+1.6(x-\frac12)$, and with an added wave of slope amplitude $1.5$ at frequency $N=m_0$. "Model" is the same maximum for independent normals with variance $\sigma^2$.

| $m_0$ | $n$ | linear (s.e.) | model | with wave | $P(\tilde m=m^*)$ with wave |
|---|---|---|---|---|---|
| 60 | 5.1e5 | 0.721 (0.022) | 0.767 | 0.059 | 0.80 |
| 200 | 1.9e7 | 0.756 (0.021) | 0.791 | 0.004 | 0.98 |
| 600 | 5.1e8 | 0.791 (0.029) | 0.815 | 0.000 | 1.00 |
| 1500 | 7.9e9 | 0.814 (0.053) | 0.823 | 0.000 | 1.00 |

The limit $1$ is approached slowly, as usual for maxima. The wave has fixed amplitude here and there is only one, so this illustrates the mechanism in P6, not the exact density.

[pilot.py](../sim/regular/pilot.py): share of the hindsight gain attained. The spline has $2N^{1/4}$ cells for a pilot sample of size $N$ (so the rows marked "all" are Theorem 2.2 with $c=2$, and the others split the sample, which the theorem does not need). "Tent" has a kink.

| density | pilot sample | $n=10^4$ | $10^5$ | $10^6$ |
|---|---|---|---|---|
| cos | $n^{3/4}$ | -0.10 | 0.36 | 0.47 |
| cos | all | 0.05 | 0.34 | 0.67 |
| bump | $n^{3/4}$ | 0.68 | 0.81 | 0.85 |
| bump | all | 0.76 | 0.89 | 0.91 |
| tent | $n^{3/4}$ | 0.49 | 0.63 | 0.65 |
| tent | all | 0.61 | 0.77 | 0.85 |

## Open

- Now proved on paper: [one formula for all of $H^1$](regular-formula.md), with $2/\sqrt3$ sharp, and [the spline rule finds the hindsight choice itself](regular-exact.md). What is left is in [regular-conjectures.md](regular-conjectures.md).
- The half-line and the line are treated in [regular-second-order-line.md](regular-second-order-line.md), also checked by two AI referees.
- A human referee, or Lean.
