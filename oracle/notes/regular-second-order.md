# Regular histograms: what hindsight is worth at second order

Status: paper proof, not refereed, nothing in Lean. Two steps rest on cited theorems (KMT, and Gaussian comparison for maxima on the second Wiener chaos). Prior literature has not been searched properly.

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

1. **Any pilot, same sample, any nonuniform $f\in H^1$.** If $\|g'-f'\|_2=o_p(n^{-1/6}\sqrt{\log n})$, then $L(\hat m)-L(\tilde m)=o_p(n^{-5/6}\sqrt{\log n})$.
2. **A rule for all of (S).** Let $g$ be the least squares linear spline with $\lceil\nu^{1/4}\rceil$ equal cells computed from the first $\nu=\lceil n^{3/4}\rceil$ observations, and let $\hat f_m$ use all $n$. Under (S), $(M(m^*)-L(\hat m))/\gamma_n\to1$ in probability, as for the hindsight oracle.

Part 1 can be met by standard pilots when $f\in H^{7/4}$, since the usual rate for $f'$ is $n^{-(s-1)/(2s+1)}$. Part 2 reaches the threshold of Theorem 1.

## Proofs

**P1. Bias.** Let $u=f'$, with bin means $u_m$. On a bin with center $c$ and mean slope $\bar u$, $f-f_m=\bar u(x-c)+\rho$, where $\rho'=u-\bar u$. By Poincaré $\|\rho\|\le\|u-u_m\|/(\pi m)$, and $\|u-u_m\|\le\sqrt2\,\omega(1/m)$. Since $\sum h\bar u^2=A-\|u-u_m\|^2$,
$$\Big|\|f-f_m\|^2-\frac{A}{12m^2}\Big|\le Cm^{-2}\big(\|f'\|\,\omega(1/m)+\omega(1/m)^2\big).$$
Under (S) the error is $O(m^{-5/2})=O(n^{-5/6})$ for $m\asymp n^{1/3}$, which is $o(\gamma_n)$. So $M(m)=\frac mn+\frac A{12m^2}+\text{const}+o(\gamma_n)$. For general $f\in H^1$ the relative error is only $o(1)$.

**P2. Noise.** $L(m)=M(m)+D_m$ with $D_m=m\sum_i(\hat p_i-p_i)^2-\mathbb E[\cdot]$. By KMT, the empirical process is a Brownian bridge up to $O(\log n/\sqrt n)$ except with probability $n^{-C}$. Uniformly in $m\le n^{1/3}\log n$ this changes $D_m$ by $O(m^{3/2}n^{-3/2})$ up to logs, which is $o(\sqrt m/n)$. Replacing the bridge by Brownian motion $W$ costs $O(\sqrt{\log n}/n)$. So
$$D_m\approx\frac1n\sum_im\big[(\Delta_iW)^2-p_i\big],$$
an element of the second chaos with variance $\sim2m\|f\|^2/n^2$ and operator norm $O(1/n)$.

**P3. Correlation.** $\mathrm{Cov}(D_m,D_{m'})\approx\frac{2mm'}{n^2}\sum_{I,J}P(I\cap J)^2$. When $|m-m'|\to\infty$ and $|m-m'|=o(m)$ the offset of the bins equidistributes locally, so the correlation tends to $\int_0^1(v^2+(1-v)^2)dv=\frac23$. Let $\bar D$ be the average of $D_m$ over a window. It has mean $0$, and $\mathrm{Var}(D_m-\bar D)\sim\frac13\mathrm{Var}D_m\sim\frac{2m\|f\|^2}{3n^2}=:\sigma^2$.

**P4. Upper bounds.** The log Laplace transform of $D_m-\bar D$ at $\theta$ is at most $\frac{\theta^2\sigma^2}{2}(1+o(1))$ for $\theta\sigma=O(\sqrt{\log n})$, because the operator norm is $O(\sigma/\sqrt m)$. Hence the expected maximum over $N$ values is at most $\sigma\sqrt{2\log N}(1+o(1))$. The first-order result confines $\tilde m$ to $m_0(1+o(1))$. With $N\le m_0$ this gives $\sigma\sqrt{2\log m_0}=\frac2{\sqrt3}\gamma_n$, which is 1.1. Under (S), $M(m_0+k)-M(m^*)\ge c\,k^2/(m_0n)-o(\gamma_n)$. A shell $k\asymp m_0^{3/4+\eta}$ costs $m_0^{2\eta}\sqrt{m_0}/n\gg\gamma_n$, so only $N=m_0^{3/4+o(1)}$ matters, and $\sigma\sqrt{2\cdot\frac34\log m_0}=\gamma_n$. Events of probability $n^{-C}$ contribute at most $M(m^*)n^{-C}$ since $L\ge0$.

**P5. Lower bound.** Take $S=\{m_0+Tk\}$ within distance $m_0^{3/4-\eta}$ of $m_0$, with $T\to\infty$ slowly. There $M(m)-M(m^*)=o(\gamma_n)$. After scaling to unit variance, the chaos vector has Malliavin contractions of order $m_0^{-1/2}$. The comparison inequality for maxima (Nourdin, Peccati and Viens, 2014; Chernozhukov, Chetverikov and Kato) replaces it by a Gaussian vector with the same covariance, at a cost that is $m_0^{-1/4}$ up to logs. Its increments have variance at least $2(\frac13-o(1))$ in units of $\mathrm{Var}D_m$, so Sudakov-Fernique gives $\mathbb E\max\ge\sigma\sqrt{2\log|S|}(1-o(1))$. Let $\eta\to0$. The maximum concentrates at scale $\sqrt{m_0}/n=o(\gamma_n)$, giving convergence in probability.

**P6. Counterexample.** Fix $\beta$ with $s-1<\beta<\frac12$ (and $\beta>0$), $a>0$ small, and
$$f(x)=1+a(x-\tfrac12)+\sum_j\gamma_j\frac{\sin(2\pi N_jx)}{2\pi N_j},\qquad\gamma_j=N_j^{-\beta},$$
with $N_j$ increasing fast. Then $f\in H^s$. Choose $n_j$ so that $m_0=N_j$ for the energy $a^2+\frac12\sum_{i<j}\gamma_i^2$. On a grid of $m$ bins the sawtooth $x-c$ contains only frequencies divisible by $m$. So for $m\asymp N_j$, near $m_0$, the cross term between slope and $j$th wave is zero unless $m=N_j$, where it equals $-a\gamma_j/(2\pi^2N_j^2)$. The other terms are smooth in $m$ or $o(N_j^{-5/2})$. Hence $M(N_j)$ lies below every other $M(m)$ by at least a constant times $N_j^{-2-\beta}$, which is $N_j^{1/2-\beta}$ noise standard deviations. The tail bound in P4 makes $P(\tilde m\ne N_j)$ smaller than any power of $n_j$.

**P7. Pilot identity.** With $e=g-f$, exactly,
$$L(m)=\|\hat f_m-g\|^2+C+2\langle f_m-f,e-e_m\rangle+2(P_n-P)(e_m-e),$$
with $C$ free of $m$. Poincaré twice bounds the first error by $2\|f'\|\|e'\|/(\pi m)^2$. For the second, integrate by parts in each bin. With $H=F_n-F$ and $H^{\rm lin}_m$ its linear interpolation at the bin edges,
$$(P_n-P)(e_m-e)=\int(H-H^{\rm lin}_m)\,e'\le\|H-H^{\rm lin}_m\|\,\|e'\|,$$
and $\|H-H_m^{\rm lin}\|=O_p((mn)^{-1/2})$ uniformly over $m$ in the range. This holds for *every* $e$, so $g$ may depend on the sample in any way. For $m\asymp n^{1/3}$ both errors are $O_p(n^{-2/3}\|e'\|)$, which gives 2.1. (At the ends of the range the risk is larger by powers of $\log n$ and the errors stay negligible beside it.)

**P8. The small pilot.** Under (S), $\|e'\|=O_p(\nu^{-1/8})=O_p(n^{-3/32})$.
- *Smooth part.* The bilinear version of P1 gives $\langle f_m-f,e-e_m\rangle=-\frac{\langle f',e'\rangle}{12m^2}+O_p(m^{-5/2})$. It uses that the squared jumps of $g'$ sum to $O_p(1)$, so $g'$ also has bin oscillation $O_p(m^{-1/2})$. The criterion is therefore $L$ with $A$ replaced by $A+2\langle f',e'\rangle$. This moves the center of the window by a relative amount $\delta=O_p(n^{-3/32})$ and costs $\delta^2M(m^*)$. Since $\frac3{32}>\frac1{12}$, that is $o(\gamma_n)$. Near-minimality in P4 and P5 forces $\hat m$ within $o(m_0^{3/4}(\log m_0)^{1/4})$ of the moved center, so the rest of the loss is as for $\tilde m$.
- *Independent part.* Given $g$, the observations after the first $\nu$ contribute a mean of independent terms with standard deviation $O(\|e'\|/(m\sqrt n))$. Bernstein and a union bound give $O_p(n^{-5/6}\|e'\|\sqrt{\log n})$.
- *Dependent part.* By P7 the first $\nu$ contribute $\frac\nu n\|e'\|O_p((m\nu)^{-1/2})=O_p(n^{-2/3-1/8-3/32})=o(n^{-5/6})$. $\square$

**Remark.** The criterion in P8 shows what matters: the error in the slope energy $\langle f',e'\rangle/A$ has to be $o(n^{-1/12}(\log n)^{1/4})$. Accuracy of $g$ itself is not the issue.

## Checks

[gain.py](../sim/regular/gain.py): $\Gamma_n/\gamma_n$ for $f=1+1.6(x-\frac12)$, and with an added wave of slope amplitude $1.5$ at frequency $N=m_0$. "Model" is the same maximum for independent normals with variance $\sigma^2$.

| $m_0$ | $n$ | linear (s.e.) | model | with wave | $P(\tilde m=m^*)$ with wave |
|---|---|---|---|---|---|
| 60 | 5.1e5 | 0.721 (0.022) | 0.767 | 0.059 | 0.80 |
| 200 | 1.9e7 | 0.756 (0.021) | 0.791 | 0.004 | 0.98 |
| 600 | 5.1e8 | 0.791 (0.029) | 0.815 | 0.000 | 1.00 |
| 1500 | 7.9e9 | 0.814 (0.053) | 0.823 | 0.000 | 1.00 |

The limit $1$ is approached slowly, as usual for maxima. The wave has fixed amplitude here, so this illustrates the mechanism in P6, not the exact density.

[pilot.py](../sim/regular/pilot.py): share of the hindsight gain attained. The spline has $2N^{1/4}$ cells for a pilot sample of size $N$ (twice the number in Theorem 2). "Tent" has a kink.

| density | pilot sample | $n=10^4$ | $10^5$ | $10^6$ |
|---|---|---|---|---|
| cos | $n^{3/4}$ | -0.10 | 0.36 | 0.47 |
| cos | all | 0.05 | 0.34 | 0.67 |
| bump | $n^{3/4}$ | 0.68 | 0.81 | 0.85 |
| bump | all | 0.76 | 0.89 | 0.91 |
| tent | $n^{3/4}$ | 0.49 | 0.63 | 0.65 |
| tent | all | 0.61 | 0.77 | 0.85 |

## Open

- The half-line and the line, where the width is continuous and the origin may be free. The bias and pilot steps should carry over. The constant may change with the menu.
- The same-sample spline under (S) alone. Theorem 2.1 needs a faster rate than (S) gives.
- P2, P4 and P5 deserve an independent check before anyone relies on the constant.
