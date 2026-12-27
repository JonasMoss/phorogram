**Simulation.** The full [data](../sim/constc/ranges.csv.gz), [calculation](../sim/constc/ranges.py) and [commands](../sim/constc/README.md) use 38,144 independent pseudo-random paths. The conditional bridge extrema sampler is the one in [section 5 of the Brownian note](brownian-constant.md). It uses floating point and bisection. There is no grid of allowed heights. On 128 small instances with seven optional sites, exhaustive enumeration over four choices per site (skip, lower, upper, interior) agreed with both the pruned and unpruned programs to $1.8\cdot10^{-15}$ in cost. On the first four ten-unit prefixes of each run and resolution the two programs agreed within $10^{-9}$.

Here $r=1/h$ counts **ranges** per unit. The loss column is not $\varphi(r)$, which uses just one point per cell. The $\beta$ column measures the full variation without a minimum length cutoff. Parentheses give one Monte Carlo standard error in the last digits.

| $r$ | Loss per unit | $\beta$ from ranges | $2\gamma$ times this estimate |
|---:|---:|---:|---:|
| 16 | 0.218008(68) | 0.13034(17) | 0.15187(20) |
| 32 | 0.219106(72) | 0.13187(27) | 0.15365(31) |
| 64 | 0.219561(76) | 0.13203(41) | 0.15384(48) |
| 128 | 0.219810(81) | 0.13164(62) | 0.15339(73) |

* **Base.** Use 16,384 paths of length 32 and as many of length 48, weighting by the length used. For loss subtract the pinned cost at time 10 from the one at $T$ and divide by $T-10$. Subtract the same statistic on the ordinary grid of 16 points per unit, then add back the archived multilevel estimate $\varphi(16)=0.2769467(374)$ from [section 7](brownian-constant.md). This reduces the standard error from $0.000547$ to $0.000068$, including uncertainty in the archive. The two mean differences were $-0.058896(95)$ and $-0.058963(72)$. For variation use the interval $[5,T-5)$, with no grid adjustment.
* **Changes.** Add independent estimates of successive differences on 4096, 1024 and 256 paths of length 32. Each pair uses the same Brownian path, taking unions of consecutive ranges for the coarser problem. Thus rows are strongly correlated. The last change in variation is $-0.00039(47)$. Trimming ten units at both ends instead of five gives $0.13185(85)$ at the finest level. The loss estimate without using the archive is $0.21995(55)$.
* **Extrapolation.** If the remaining error is proportional to $h^p$, add the last change divided by $2^p-1$. The four changes in loss from $r=8$ onward are $0.002200(22)$, $0.001098(23)$, $0.000455(25)$ and $0.000249(26)$. Halving the error at each step ($p=1$) gives $C=0.22006(9)$ and $c=0.15294(119)$. The sampling errors account for reusing the last change. For $p=0.75$ to $1.5$ the estimates run from $0.22018$ to $0.21995$ and $0.15273$ to $0.15314$. A slower $p=0.5$ gives $0.22041$ and $0.15230$.

I would use **$C\approx0.220$ and $c\approx0.153$**. The cost changes support a nearly linear correction over this range. The last two changes of variation are too noisy to fit its rate. Neither the finite horizon bias nor the remaining discretization error is included in the standard errors. The earlier $0.152\pm0.005$ remains a reasonable working range for $c$. The two methods use different optimizers and paths. For $C$ they share the estimate of $\varphi(16)$.

