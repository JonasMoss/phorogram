# Values of $\Phi$

**Status: simulation.** Nothing here is proved, and no proof in [limit-law.md](limit-law.md) uses it. Code and data: [sim/limitlaw/phi](../sim/limitlaw/phi/README.md).

## Values

| $s$ | 0 | 0.1 | 1 | 10 | 100 | 1000 |
|---|---:|---:|---:|---:|---:|---:|
| $\Phi(s)$ | 0.80 | 0.70 | 0.77 | 0.93 | 1.13 | 1.69 |
| range over models | 0.74 to 0.80 | 0.67 to 0.73 | 0.72 to 0.83 | 0.89 to 0.96 | 1.06 to 1.21 | 1.57 to 1.81 |
| $s^{-1/6}\Phi(s)$ | | | 0.77 | 0.63 | 0.52 | 0.53 |

They are limits as $N\to\infty$ of $\Phi_N(s)$, the density of bins in a local model with bandwidth one, Poisson points of rate $N$ and target the kernel estimate plus $\sqrt{s/N}\,x$. This is the limit $b\to0$ at fixed $N=nbf$ and $s=nb^3f'^2/f$. $N$ goes from 30 to $10^4$. The extrapolation is soft, about 5 to 8%. At $s=0.1$ it is worse than the range says: the comparison below gives $\Phi(0.1)\approx0.94\,\Phi(0)\approx0.75$.

The last row agrees with $\Phi(s)\sim\kappa s^{1/6}$, $\kappa\approx0.52$. $\Phi(0)>0$ is a theorem. The data at $s=0$ fall very slowly with $N$ and would not exclude a decay to zero by themselves.

**Convergence in $N$ is slow.** $\Phi_{100}(1000)=2.64$ and $\Phi_{1000}(1000)=2.22$, against $1.69$ in the limit. At $s=1$ it is $0.98$ and $0.89$ against $0.77$. So for illustrations at realistic $n$ use $\Phi_N$ (`phi_local.csv`), not $\Phi$.

## $\Phi$ is not monotone

$\Phi$ falls by about 6% between $s=0$ and $s\approx0.1$, and then rises.

*Local model, same points for both $s$.* $\Phi_N(0.1)-\Phi_N(0)=-0.038(10)$ at $N=300$ and $-0.023(11)$ at $N=1000$, on a seed not used to find the effect.

*The limiting Brownian problem on a lattice*, $M$ points per bandwidth, same noise for all $s$. Two estimates of the density of $X$ at zero, divided by the value at $s=0$:

| | $s$ | $M=50$ | 100 | 200 | 400 |
|---|---:|---:|---:|---:|---:|
| sign changes of $X$ | 0.03 | 0.947(2) | 0.954(2) | 0.956(2) | 0.962(4) |
| | 0.1 | 0.908(2) | 0.917(2) | 0.919(3) | 0.925(4) |
| | 0.3 | 0.919(2) | 0.933(2) | 0.938(2) | 0.947(4) |
| | 1 | 0.969(2) | 0.991(2) | 0.999(2) | 1.010(4) |
| $\lvert X\rvert<0.1$, weighted | 0.03 | 0.972(2) | 0.968(2) | 0.967(2) | 0.968(3) |
| | 0.1 | 0.966(2) | 0.955(2) | 0.946(2) | 0.943(3) |
| | 0.3 | 1.027(2) | 1.005(2) | 0.988(2) | 0.982(3) |
| | 1 | 1.159(2) | 1.117(2) | 1.089(2) | 1.077(3) |

The first estimate comes from below and the second from above, and they close in on about $0.94$ at $s=0.1$. In absolute terms they give $0.757(3)$ and $0.826(3)$ for $\Phi(0)$ at $M=400$, on both sides of $0.80$.

This does not contradict [strict-excess.md](strict-excess.md): there $s^{-1/6}\Phi(s)$ is decreasing in simulations. No proof should assume that $\Phi$ is increasing.

## Test of the formula

Interior counts of real fits against $\int\sqrt{nf/b}\,\Phi_{N(x)}(s(x))\,dx$, with $\Phi_N$ from the local model only.

| density | $n$ | $b$ | largest $s$ | observed / predicted |
|---|---:|---:|---:|---:|
| uniform | 20000 | 0.05 | 0 | 1.031(21) |
| $(0.3+\sigma x)^2$ | 20000 | 0.02 | 1.0 | 1.027(17) |
| $(0.3+\sigma x)^2$ | 20000 | 0.05 | 16 | 0.984(17) |
| $(0.3+\sigma x)^2$ | 100000 | 0.05 | 80 | 1.006(27) |
| $\frac12+x$ | 20000 | 0.05 | 3.9 | 0.985(18) |
| Beta(2,2) | 20000 | 0.03 | 27 | 0.984(17) |
| Beta(2,2) | 20000 | 0.06 | 72 | 0.980(17) |
| normal | 20000 | 0.1 | 5.9 | 1.023(16) |
| normal | 160000 | 0.125 | 92 | 0.970(14) |
| normal | 20000 | 0.25 | 92 | **0.941(11)** |
| normal | 2500 | 0.5 | 92 | **0.701(8)** |

The formula fits for $b\le0.1$. The last three rows have the same profile $s(x)$, and the deficit falls from 30% to 6% to 3% as $b$ halves. So it is an effect of large $b$. With $\Phi_N(0)$ in place of $\Phi_N(s)$ the test fails by at least 7 standard errors for every nonuniform density, except the last row, where both fail.

**The pilot can use fewer bins than the oracle at large $b$:** ratio $0.756(12)$ for the normal with $n=2500$, $b=0.5$. The strict excess is a statement about $b\to0$.

*Contents.* The share of bins with one observation is $0.363(2)$ at $s=0$ and $0.360(2)$ at $s=1$ for $N=10^4$, against $e^{-1}=0.368$, and rises with $N$.

*Accuracy of the fits.* The solver is a coarse-to-fine heuristic. Much finer searches change mean counts by less than 1%. No pilot count is certified as optimal.
