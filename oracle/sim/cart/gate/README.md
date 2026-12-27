# Terminal bridge calculations for middle-half CART

See the [long-root reduction](../../../notes/cart-gate.md) and [contact law](../../../notes/cart-contact.md). [bounds.py](bounds.py) uses rational arithmetic for the constants in the reduction. [pilot.cpp](pilot.cpp) is an exploratory simulation. Its results do **not** prove the uniform conditional expectation bound.

## Recorded results

[pilot.csv](pilot.csv) has 47 rows and 98,304 draws counting all runs. Each draw averages the score over the entire terminal tree on its mesh. The equal-bin target is 3 and the sufficient test uses 3.001. The smallest recorded eight-cut mean is 3.1228040 at length 33 with two consecutive ancestors. The same state on the finer mesh gave 3.1761409. Selected results are below.

| Length | State | Knots, space, CART mesh per unit | Paths | Eight-cut mean | Standard error |
|---:|---:|---|---:|---:|---:|
| 33 | 9 | 4, 16, 256 | 2048 | 3.1228040 | 0.0129159 |
| 33 | 9 | 8, 32, 1024 | 4096 | 3.1761409 | 0.0091307 |
| 33 | 12 | 4, 16, 256 | 2048 | 3.1458545 | 0.0130675 |
| 33 | 12 | 8, 32, 1024 | 2048 | 3.1909771 | 0.0131822 |
| 48 | 3 | 4, 16, 256 | 2048 | 3.1424394 | 0.0104227 |
| 48 | 3 | 4, 16, 1024 | 2048 | 3.1850140 | 0.0110647 |
| 48 | 3 | 8, 32, 256 | 2048 | 3.1557025 | 0.0106474 |
| 48 | 3 | 8, 32, 1024 | 2048 | 3.1735101 | 0.0108710 |

`price` uses all the budget payments until the forced stop at 0.67. `optimum` uses the full minimum recursion until that same forced stop. `eight` drops any unfinished subtree at depth eight. `loss` is the paired difference of optimum and price, clipped to zero for tiny negative roundoff. The program checks the three scores' ordering at each node. Across these rows the largest mean loss was below 0.000020. The largest difference of printed means between `price` and `eight` was below 0.000014. This small prefix loss in the experiment motivates the shorter test. It gives no worst-case estimate. `mid_sq` is the squared midpoint ordinate, with exact free-bridge mean $s/4$.

Standard errors are across paths within a row. The same length and state reuse the seed across resolutions. Mesh effects are visible and have no certified sign. The rows are selected diagnostics, including extra runs at the lowest observed mean. There is no simultaneous inference over the state space.

## States

The state number and terminal length $s$ determine both walls in [the contact test](../../../notes/cart-contact.md#1-state-and-score). Put the latest cut at the left. Use $l=2(s+d)$ there.

* 0 is a free bridge control.
* 1 through 8 test a larger family, including lengths or slopes that need not be realizable. State 1 has only a right wall with $(l',d',z',\beta')=(4s,2,1,-0.1)$. State 2 has only a left wall with $d=0$. For states 3 through 8 the displacement pairs are $(2,2),(-2,-2),(-5,-5),(-8,-8),(-1,-1),(4,-2)$ respectively. For 2 through 8 take $z=1$, $\beta=-0.1$ at each active wall, except $\beta=0.5$ in state 7. The right length when present is $4s$.
* 9 through 12 use the length and slope identities of two consecutive ancestors. State 9 has $d=\max(2,49-s)$ and $d'=2$. State 10 uses $(0,2)$ and 11 uses $(-2,-2)$. Use $z=z'=1$ in all three. State 12 is like 9 with both noises set to $-1$. Take $l'=2(l+d')$ and the slopes in Section 1 of the contact test. These are probes of the conditional means, with no weighting by the frequency of such ancestors.

## Sampling method

Approximate the walls by chords between knots spaced $1/\mathrm{rate}$ apart. All window ends are at knots. On a segment of duration $q$ below a straight ceiling multiply the Gaussian transition density by $1-\exp(-2ab/q)$, where $a,b$ are the two endpoint gaps. At a contact take the inward derivative, giving $2b/q$ or $2a/q$. Use ordinary Gaussian transitions on free segments. The program tabulates normalized forward masses on a grid spaced $1/\mathrm{space}$ apart and samples the knot ordinates backwards. The lower edge is at least $5\sqrt s$ below the lesser of zero and the minimum ceiling. The upper edge is at least $5\sqrt s$ before imposing walls. The Gaussian step cutoff is 12 standard deviations rounded out to the next grid step.

Between knots use ordinary bridges on free segments. Under a line, sample the gap as a three-dimensional Bessel bridge via the terminal direction law in [the entrance calculation](../../../notes/cart-contact.md#3-deriving-the-entrance-weight). For $2ab/q>36$ round the transfer factor to one and for $2ab/q\ge60$ use a free bridge in interpolation. The contact segments always use the radial interpolation. Search the absolute middle-half contrast on the resulting mesh, retaining the leftmost mesh winner. Polygon approximation, quadrature and finite ranges, interpolation shortcuts, search discretization, random inputs and floating-point errors are all unpriced.

## Reproduction

From this directory on Linux with GCC and libstdc++ run

```sh
python3 bounds.py
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic -ffp-contract=off pilot.cpp -o /tmp/gate
/tmp/gate --check
tail -n +2 pilot.csv | cut -d, -f1-6 | tr ',' ' ' | xargs -n 6 /tmp/gate > /tmp/gate.rows
tail -n +2 pilot.csv | diff - /tmp/gate.rows
```

The six arguments are length, state, knots per unit, ordinate grid steps per unit, CART cells per unit and draw count. `--check` uses a free bridge and a bridge below a flat ceiling with contacts at both ends. In the latter case the gap is a Brownian excursion. At an off-knot midpoint of a bridge of length 5 the two expected second moments are 1.25 and 3.75. The fixed-seed checks gave 1.24358 and 3.73744 for 32,768 draws each.
