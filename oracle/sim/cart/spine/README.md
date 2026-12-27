# One-branch CART calculations

See [the argument and its scope](../../../notes/cart-spine.md).

## How much does omitting the sibling cost?

[pilot.cpp](pilot.cpp) averages over the entire spatial mesh on each simulated path, then over independent trials in the simulation model. The three scores use zero child savings, the saving of the child containing the location, or both savings. All three include the same length band and cap. The last column pair measures the difference between the last two scores on the same trials. Standard errors refer to independent whole paths.

Reproduce [pilot.csv](pilot.csv) on Linux with GCC and libstdc++ from this directory.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic -ffp-contract=off pilot.cpp -o /tmp/spine
for i in 0 1 2 3 4 5 6 7; do /tmp/spine 2048 64 192 "$i"; done
```

The arguments give cells per $L$, base length in units of $L$, path count and phase in eighths. The actual root length is $64L\,2^{i/8}$. The program checks the ordering pointwise. The one-child sample means range from 3.11998 to 3.18114. The paired losses range from 0.03187 to 0.03376. These are exploratory mesh simulations on shorter trees, separate from the octave test.
