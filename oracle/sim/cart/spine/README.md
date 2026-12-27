# One-branch CART calculations

See [the argument and its scope](../../../notes/cart-spine.md).

## How much does omitting the sibling cost?

[pilot.cpp](pilot.cpp) averages over the entire spatial mesh on each simulated path, then over independent trials in the simulation model. The three scores use zero child savings, the saving of the child containing the location, or both savings. All three include the same length band and cap. The loss column pair measures the difference between the last two scores on the same trials. Standard errors refer to independent whole paths.

Reproduce [pilot.csv](pilot.csv) on Linux with GCC and libstdc++ from this directory.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic -ffp-contract=off pilot.cpp -o /tmp/spine
for i in 0 1 2 3 4 5 6 7; do /tmp/spine 2048 64 192 "$i"; done
```

The arguments give cells per $L$, base length in units of $L$, path count and phase in eighths. The actual root length is $64L\,2^{i/8}$. The program checks the ordering pointwise. The one-child sample means range from 3.11998 to 3.18114. The paired losses range from 0.03187 to 0.03376. These are exploratory mesh simulations on shorter trees, separate from the octave test.

### Pricing the terminal interval by length

The last two column pairs use the [short-interval argument](../../../notes/cart-short.md). Both omit the saving at the last child. The code still visits those nodes for the comparison scores. With cutoff 0.91 the subtotal alone ranges from 2.99863 to 3.05996, with several means below its sufficient threshold 3.0346. With cutoff 0.67 the score including its terminal payment ranges from 3.09701 to 3.15816, above its target of 3.0401 in this pilot. The payment is a lower comparison outside the exceptional event in the continuum argument. It need not hold on every mesh path.

## Conditional mass check

[heat.cpp](heat.cpp) implements a deterministic quadrature diagnostic for the [prefix formula](../../../notes/cart-spine.md#3-a-probability-calculation-for-a-prescribed-prefix). Each state specifies an interval and its inherited constraints. The cuts below are (fraction, standardized noise). All non-fresh states begin at length $2L$, with $L=2\sqrt[3]6$.

| State | Interval | Touching ends |
|---|---|---|
| 0 | Fresh $L$ | None |
| 1 | Left of $(0.5,1)$ | Right |
| 2 | State 1, then right of $(0.55,0.5)$ | Both upper |
| 3 | Fresh $0.45L$ | None |
| 4 | State 1, then right of $(0.55,-3)$ | Lower and upper |

Reproduce the rows of [mass.csv](mass.csv) after its header with

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic -ffp-contract=off heat.cpp -o /tmp/heat
for grid in '5 24 10 8' '10 40 16 12' '20 56 24 16'; do
    for state in 0 1 2 3 4; do /tmp/heat "$state" $grid; done
done
/tmp/heat 2 20 56 32 24
/tmp/heat 2 40 68 18 14
/tmp/heat 2 60 80 18 14
/tmp/heat 3 48 72 20 16
```

The four grid parameters set the number of time steps per gap, Gaussian quadrature orders in space at each time knot, cut location per smooth domain and noise per segment. Domain edges give extra subdivisions. Entry is the incoming bridge coefficient and can exceed one. The next three integrals divide by this value. They report the total mass of the next split, the mean single-cut payment $\min(z^2,G)$ without spatial scaling, and the probability of a negative winner. No division by the outgoing mass is performed. A ratio of one is a consistency check on the candidate exact recursion.

For state 2 the ratio is 0.90676, 0.95377, 0.98196, 0.99405 and 0.99708 with 5, 10, 20, 40 and 60 time steps respectively. Increasing only the two outer quadrature orders at 20 steps changes 0.98196 to 0.98224. The incoming wall and contact conditions matter. States 2 and 3 have identical lengths but very different estimated probabilities of a negative winner.

The code joins intersected wall values by chords at time knots. It uses the image series for large width products and the sine series for small ones, truncated in both cases. Other approximations include cutting off standardized noises at 7, knot values at 8 and transition innovations at 9, finite quadrature and ordinary floating point. It gives **no certified bound**. It targets moderate lengths and has no large-root accuracy guarantee.

## Restricted lower sum

Run `python3 central.py` in this directory to check the arithmetic of the [central-cut restriction](../../../notes/cart-central.md). Its rational comparison verifies a lower sum above $1.29\cdot10^{-37}$ for the stated prefix restrictions given the paper probability argument. This computation is independent of the floating-point quadrature.
