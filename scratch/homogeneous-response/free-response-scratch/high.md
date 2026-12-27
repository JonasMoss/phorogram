### Large prices from the same windows

**Computer-assisted.** For any fixed width floor $\delta>0$ at least
the listed floor and fixed price $\lambda$ at least the listed price,
the risk is at least $0.83$, allowing expected score deficit $o(L)$.
The [rational certificate](../sim/homogeneous/check-bridge-prices.py)
tests (8) with $d=2.78$, $t=d^{3/2}$ and these values of $(p,\alpha)$.
No human has read this.

| Least floor $a$ | Price $p$ | Score $\alpha$ |
|---:|---:|---:|
| 0 | 8.35 | −3.10025 |
| 1 | 8.32 | −3.07962 |
| 1.5 | 8.24 | −3.02271 |
| 1.8 | 8.16 | −2.96694 |
| 2 | 8.08 | −2.90872 |
| 2.2 | 7.99 | −2.84519 |
| 2.3 | 7.94 | −2.81031 |
| 2.5 | 7.82 | −2.72476 |
| 2.55 | 7.78 | −2.69441 |

The price comparison needs an **upper** bound on the count of the
competitor. Conditional on the past and $z$, the signed centred bridge
is standard. Its maximising time after adding $bu$ increases weakly
with $b$ by comparing the two maximisation inequalities on the same
bridge. Every allowed drift satisfies $b\ge-4$. At $b=-4$ the time
moment above gives $EU=(1-4J(4)/e(4))/2>0.0266$. Each included step
therefore consumes at least $1.0266$ units in conditional mean.
Inclusion is decided before the bridge is observed and the total
consumed is at most $D=L/d$. Counting the terminal bin as well,
the limiting upper expected count per original length is at most
$1/(1.0266d)<\mu_0=0.352$.

Floors above $2.57$ are already covered by the
[wide-bin bound](bin-response.md#6-inverting-the-unit-average).
Otherwise the competitor is feasible. Keeping its policy fixed when
$\lambda\ge p$ gives a limiting lower mean score per original length
of at least $\alpha/d-\mu_0(\lambda-p)$. For a subsequence with
expected loss per length at most $0.83+o(1)$, §§7–8 with $u=1.32$
bound the limiting upper score by
$$
 0.83+1.329u-\frac{2-2/u^3}{12\mu_0^2}
       -\lambda\mu_0-u\mathcal D_{0.8}(a/u^2).
$$
Indeed the upper bound decreases with the bin density above $\mu_0$
for $\lambda\ge5$. Take zero saving at $a=0$. The checker verifies
that this upper bound is strictly smaller at $\lambda=p$ in every
row, using the same lower sum for $\mathcal D$ as in §8. Both bounds
have the same slope in $\lambda$, proving the result.
