# A penalized histogram with the oracle's constant

*Proof by an AI agent. Not refereed.*

The taut string histogram is a penalized least squares fit, and its risk has three times the oracle's constant ([taut-string.md](taut-string.md)). Here is a penalty that gives the oracle's constant. The idea to score a histogram by its distance to its own smooth part is from [intrinsic-histogram.md](intrinsic-histogram.md). New here are the form as a penalized fit, where the least squares term takes the place of the forced cuts, and a short proof.

## 1. The estimator

$f\in H^1[0,1]$ is a density and $F_n$ the empirical distribution function. Histograms have the heights $N_I/(n|I|)$. For a function $h$ let $c_k(h)=\int_0^1h(x)\sqrt2\cos(\pi kx)\,dx$, $k\ge1$. The least squares criterion is
$$
\gamma_n(h)=\int h^2-2\int h\,dF_n .
$$
**The penalty is the energy of the histogram at high frequencies:**
$$
\widehat H=\arg\min_h\Big\{\gamma_n(h)+\Lambda\sum_{k>m}c_k(h)^2\Big\},\tag{1}
$$
where $h$ runs over the histograms with bins of length at most $w$. (If there is no minimizer, take any histogram within $o(n^{-2/3})$ of the infimum.)

Let $P_mh=1+\sum_{k\le m}c_k(h)\sqrt2\cos(\pi kx)$ be the smooth part. The penalty is $\Lambda\|h-P_mh\|^2$. A jump costs little if other jumps nearby continue the same trend, and much if they do not. The total variation charges every jump the same, so it cannot tell a staircase that follows a slope from noise.

For histograms $\int h\,dF_n=\int h^2$, so $\gamma_n(h)=-\int h^2$, and (1) says: *much energy at low frequencies, little at high ones.*

> **Theorem.** Let $f\in H^1[0,1]$ be a density. Take $m=\lfloor n^{1/3}/\beta\rfloor$, $w=\beta^{1/4}n^{-1/3}$ and $\Lambda\ge4$ with $\beta\ge1$. Then
> $$
> \limsup_{n\to\infty}\,n^{2/3}\,\mathbb E\|\widehat H-f\|^2\le C\int(f|f'|)^{2/3}+e(\beta,\Lambda),
> $$
> where $e(\beta,\Lambda)\to0$ if $\beta\to\infty$ and $\beta^{1/8}/\Lambda\to0$. Here $C\approx0.22$ is the oracle's constant.

So there are $\beta_n\to\infty$ and $\Lambda_n\to\infty$, that depend on $f$, for which $\widehat H$ has exactly the oracle's limit. (The lower bound holds for every histogram.) They can grow as slowly as one likes.

## 2. Proof

$\Gamma=F_n-F$, $\|\cdot\|$ is the norm of $L^2[0,1]$, and $C$ in this section is any constant that depends on $f$ only. For $x\in[0,1]$ let $D_w(x)$ be the supremum of $|\Gamma(J)|$ over intervals $J\subset[x-w,x+w]\cap[0,1]$. For $w\ge1/n$, $\mathbb ED_w(x)^2\le Cw/n$. Let $h$ be a histogram with bins of length at most $w$, and $r=h-f$. $\bar f$ is the mean of $f$ on each bin.

**Step 1. The low frequencies of $h$ are those of the data.** Let $G=F_n-\int_0^{\cdot}h$. It is zero at the edges of the bins, since $h$ has the right mass on each bin. On a bin $I$, $G$ is $\Gamma$ minus its linear interpolation plus the same for $F$. The first part is at most $2D_w(x)$, the second at most $\int_I|f-\bar f|\le|I|^{3/2}(\int_If'^2)^{1/2}$. So
$$
\|G\|^2\le8\int D_w^2+2w^4\|f'\|^2\qquad\text{for all such $h$ at once.}
$$
Integration by parts gives $c_k(h)-\int\sqrt2\cos(\pi kx)\,dF_n=-\pi k\int G\sqrt2\sin(\pi kx)\,dx$, and the sines are orthonormal. So with $P_mdF_n$ for the projection of the sample
$$
\|P_mh-P_mdF_n\|\le\pi m\|G\|.
$$
Also $\mathbb E\|P_mdF_n-P_mf\|^2\le2m\,/n$, and $\|f-P_mf\|^2\le(\pi m)^{-2}\sum_{k>m}(\pi k)^2c_k(f)^2=o(m^{-2})$, since $\sum(\pi k)^2c_k(f)^2=\|f'\|^2$. Let $\rho=\sup_h\|P_mh-f\|$. Then
$$
\limsup_n\,n^{2/3}\,\mathbb E\rho^2\le C\Big(\frac{\beta^{1/4}+\beta}{\beta^2}+\frac1\beta\Big)\le\frac C\beta,
\qquad \big|\,\|h-P_mh\|-\|r\|\,\big|\le\rho .\tag{2}
$$
So the penalty is $\Lambda$ times the true loss, up to a small error.

**Step 2. The least squares term is harmless.** As $\gamma_n(h)=-\|h\|^2$ and $\|h\|^2=\int h\,dF_n$,
$$
\gamma_n(h)+\|f\|^2+2\int f\,d\Gamma=\|r\|^2-2\int r\,d\Gamma .
$$
On a bin $h-\bar f=\Gamma(I)/|I|$, so $\int(h-\bar f)\,d\Gamma=\sum_I\Gamma(I)^2/|I|=\|h-\bar f\|^2\in[0,\|r\|^2]$. By parts on each bin $|\int_I(\bar f-f)\,d\Gamma|\le2\int_I|f'|D_w$. Let $q=2\int|f'|D_w$, so $\mathbb Eq\le C(w/n)^{1/2}=C\beta^{1/8}n^{-2/3}$. Then
$$
-\|r\|^2-2q\le\gamma_n(h)+\|f\|^2+2\int f\,d\Gamma\le\|r\|^2+2q .\tag{3}
$$

**Step 3. Comparison.** Let $h_*$ have the least loss among the histograms with bins of length at most $w$ (up to $o(n^{-2/3})$), $r_*=h_*-f$, $\hat r=\widehat H-f$ and $\delta=1/\Lambda\le\frac14$. The criterion (1) at $\widehat H$ is at most that at $h_*$. By (2) and (3)
$$
(\|\hat r\|-\rho)_+^2-\delta\|\hat r\|^2-2\delta q\le(\|r_*\|+\rho)^2+\delta\|r_*\|^2+2\delta q .
$$
With $2ab\le ta^2+b^2/t$ for $0<t\le\frac14$
$$
(1-t-\delta)\|\hat r\|^2\le(1+t+\delta)\|r_*\|^2+\frac3t\rho^2+4\delta q .
$$
Take $t=\frac14\beta^{-1/2}$ and expectations. The last two terms give at most $C\beta^{-1/2}+C\delta\beta^{1/8}$ in the limit.

**Step 4. The bound on the length costs nothing.** The upper bound for the oracle in [sharp-honest-oracle.md](sharp-honest-oracle.md) is proved with partitions that contain all ends of $\lceil n^{1/3}/T\rceil$ equal blocks. Their risk has the limit $\int A_T$, which tends to $C\int(f|f'|)^{2/3}$ as $T\to\infty$ (oracle constant). With $T=\beta^{1/4}$ all bins have length at most $w$. So $\limsup n^{2/3}\mathbb E\|r_*\|^2\to C\int(f|f'|)^{2/3}$ as $\beta\to\infty$. $\square$

## 3. What is proved and what is not

* *The factor.* For fixed large $\Lambda$ the proof gives the oracle's constant times $1+O(1/\Lambda)$, plus an error from $\beta$. In the simulation $\Lambda=10$ costs 10 percent.
* *The limit on the length of the bins.* The proof uses it in step 1. With it the least squares term is not needed at all, and the penalty alone is enough. Without it the penalty alone fails: one single bin has penalty zero. The least squares term removes this solution, since $\gamma_n=-\int h^2$ is larger there by about $\int(f-1)^2$. *Expected, not proved:* the theorem holds without the limit if first $n\to\infty$, then $\beta\to\infty$, then $\Lambda\to\infty$. The simulation has no limit on the length. For a sample of size $n$, $\Lambda$ must be small compared with $n^{2/3}$. For $n=1000$, $\Lambda=100$ and the density with kinks the single bin has a smaller criterion.
* *The choice of $m$.* $m$ is a smoothing parameter. The simulation takes the $m$ that minimizes the unbiased estimate of the risk of $P_mdF_n$. The proof works for a data-driven $m$ if $\|P_mdF_n-f\|=o(n^{-1/3})$ and $m=o(n^{1/3})$ in mean square, with $w$ chosen after $m$. That this rule for $m$ has these properties for every $f\in H^1$ is not proved here. Cross-validated kernels have the first one ([one-rule.md](one-rule.md)).
* *Is it a pilot in disguise?* To first order yes: step 1 says that $P_mh$ is almost $P_mdF_n$ for all histograms with short bins. Something of this kind is needed. To know $f$ within $o(n^{-1/3})$ one has to average over lengths that are large compared with $n^{-1/3}$. A total variation penalty, on a stretch where $f$ is strictly monotone, uses only observations at distances of order $n^{-1/3}$.

## 4. Computation

(1) is the minimum over $h$ and $g\in\operatorname{span}\{\cos\pi kx:k\le m\}$ of
$$
\gamma_n(h)+\Lambda\|h-g\|^2 .
$$
For fixed $g$ the best $h$ is a shortest path, and for fixed $h$ the best $g$ is $P_mh$. Alternate:

```
g = first m cosine terms of the sample
repeat
    h = best histogram for  -int h^2 + Lambda * int (h - g)^2      # shortest path over the bin edges
    g = first m cosine terms of h
until h does not change
```

The criterion goes down in every step, but this need not find the global minimum. From $g=1$ it stays at a single bin. From the start above it took between four and five steps on average, and the result had a smaller criterion than the oracle's histogram in all but 3 of 1556 runs.

## 5. Simulation

Ratio of the mean loss to that of the oracle on the same grid. *Cosine:* $f=1+0.8\cos2\pi x$. *Kinks:* a piecewise linear density with three kinks. The pilot column is the histogram closest to $P_mdF_n$. Code: [study.R](../sim/penalized/study.R).

| Density | $n$ | Samples | $\Lambda=1.5$ | $\Lambda=3$ | $\Lambda=10$ | $\Lambda=100$ | Pilot |
|---|---|---|---|---|---|---|---|
| cosine | $10^3$ | 150 | 3.71 | 2.60 | 1.77 | 1.60 | 1.61 |
| cosine | $10^4$ | 40 | 3.51 | 2.39 | 1.55 | 1.35 | 1.37 |
| cosine | $10^5$ | 6 |  | 1.80 | 1.10 | 1.00 | 1.00 |
| kinks | $10^3$ | 150 | 4.83 | 3.51 | 2.70 | 2.46 | 2.45 |
| kinks | $10^4$ | 40 | 3.17 | 2.47 | 1.97 | 1.95 | 1.91 |
| kinks | $10^5$ | 6 |  | 2.11 | 1.69 | 1.77 | 1.70 |

There are only 6 samples for $n=10^5$, so these ratios are rough.

With the kinks $P_mdF_n$ itself has a loss of order $n^{-3/4}$ up to logarithms, only a factor $n^{-1/12}$ below the oracle's. So the ratio goes to $1$ very slowly. This is the price of not knowing $f$, and the pilot rule pays the same.
