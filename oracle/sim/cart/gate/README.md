# Terminal bridge calculations for middle-half CART

See the [long-root reduction](../../../notes/cart-gate.md) and [contact law](../../../notes/cart-contact.md). [bounds.py](bounds.py) uses rational arithmetic for the constants in the reduction. [pilot.cpp](pilot.cpp) is an exploratory simulation. Its results do **not** prove the uniform conditional expectation bound.

## Two consecutive cuts above the shorter test

**Simulation.** [Section 5 of the reduction](../../../notes/cart-gate.md#5-a-shorter-test-with-credit-for-the-upper-tree)
gives a target depending on length and the charges from both incoming tests.
Use two consecutive ancestors with physical length $l$ at the terminal,
then parameters $(e,j)$ at the last cut and $(e',j')$ at the older cut
as in (7). The five input columns below are these quantities in order.
A positive displacement means the cut is past the midpoint when moving
into the interval. The curves use the full middle-half domains.

~~~sh
g++ -std=c++17 -O3 -march=native pilot.cpp -o /tmp/cart-pilot
while read -r l d j e k
do
    /tmp/cart-pilot --gate48 "$l" "$d" "$j" "$e" "$k" 4 12 512 2048
done <<'CASES'
16 8 -8 -1 -1
18 6 -8 0 0
20 4 -6 1 -1
22 2 -3 1 -1
24 0 1 1 0
24 1 0 1 0
24 1 0 -1 0
26 -1 3 0 1
28 1 -1 1 0
30 0 1 1 0
32 1 -1 1 0
34 1 0 1 0
36 1 0 1 0
40 1 0 1 0
46 1 0 1 0
36 -2 0 0 0
28 -3 3 -1 0
32 -2 1 -1 1
34 1 -1 -2 0
36 0 -3 1 0
CASES
~~~

The last four arguments are knots per unit, spatial steps per unit, search
sites per unit and draws. The output gives the nine inputs, seed, the two
endpoint charges, targets (8) and (14) after multiplying by $L/l$, absolute optimum and
standard error, and the eight-step signed score and its standard error.
Both use the old forced stop at 0.67. The signed score is the first
column of the three-wall comparison before dropping any child. The charge calculation
samples the secant infimum at 513 evenly spaced points including the
limiting tangent. The two incoming domains must end on knots.

The smallest excess of the absolute mean was 0.09706 at
$(36,1,0,1,0)$. The smallest signed excess was 0.09323 at
$(32,1,-1,1,0)$, with mean 3.08514 and standard error 0.01296.
These are selected inputs, mostly near the weaker prices. Within a
length the same seed is reused. This leaves the polygon, mesh, quadrature,
cutoff and sampling errors as well as interpolation over the other states
uncontrolled. The old 32 to 96 examples below use different walls.

### More distant cuts

**Simulation.** Two optional final arguments give the length of the arm created by the older cut and its chord shift $u'$. They are also printed just before the seed. These are separate inputs to the [test using the parent pin](../../../notes/cart-gate.md#using-the-parent-pin-in-the-terminal-test). This probes the enlarged family in the test. It does not establish reachability on an actual tree.

~~~sh
while read -r l e j
do
    for old in '0 0 .25' '4 6 -1.5' '-4 -6 2' '0 8 -.7' '-8 8 3.5'
    do
        set -- $old
        /tmp/cart-pilot --gate48 "$l" "$e" "$j" "$1" "$2" 4 12 512 1536 160 "$3"
    done
done <<'CASES'
18 6 -8
20 4 -8
24 0 1
28 0 1
30 1 -1
32 1 -1
34 0 1
36 1 0
40 1 0
46 1 0
CASES
/tmp/cart-pilot --gate48 28 0 1 4 6 8 24 2048 8192 160 -1.5
/tmp/cart-pilot --gate48 28 0 1 0 0 8 24 2048 8192 160 .25
/tmp/cart-pilot --gate48 32 1 -1 0 0 8 24 2048 8192 160 .25
~~~

The smallest signed margin over (8) in these fifty cases was 0.07477, at $(28,0,1,4,6)$ with older shift $-1.5$. The three finer runs give these normalized quantities.

| Length | Older shift | Target (14) | Signed mean | Standard error | Optimum mean |
|---:|---:|---:|---:|---:|---:|
| 28 | −1.5 | 2.93040 | 3.07744 | .00689 | 3.08247 |
| 28 | .25 | 2.93040 | 3.07509 | .00683 | 3.07850 |
| 32 | .25 | 2.92998 | 3.10390 | .00645 | 3.10819 |

With (14) the lowest signed margin at the coarser resolution was 0.10317 among the twenty consecutive cases and 0.10672 among the fifty with the longer arm. Both were at length 24 with zero displacement at the most recent cut. All cases with the same length share a seed. The shift between resolutions includes both sampling noise and discretization. These numbers cannot be used as a uniform price.

### A continuous split payment

**Computer-assisted.** For the [near-24 family](../../../notes/cart-gate.md#a-continuous-calculation-near-length-24), evaluate (15)–(17), (19) and the [centered prices](../../../notes/cart-gate.md#changing-the-payment-again-near-length-12) from this directory.

~~~sh
g++ -std=c++17 -O3 -march=native -fopenmp -fno-math-errno -ffp-contract=off contrast.cpp -o /tmp/cart-contrast
OMP_NUM_THREADS=4 /tmp/cart-contrast > /tmp/cart-contrast.txt
python3 -B contrast.py < /tmp/cart-contrast.txt
OMP_NUM_THREADS=4 /tmp/cart-contrast --children > /tmp/cart-junction.txt
python3 -B contrast.py --children < /tmp/cart-junction.txt
python3 -B -m unittest test_cut_pressure.CutPressure.test_contrast
~~~

The first line gives the spatial and height rates, lower and upper raw normalizers for the tight comparison and an upper normalizer for the loose comparison. Each data line starts with the signed height index, lower and upper masses for the same reference under tight tests and a lower mass under loose tests. The reference is the upper polygon for the original comparison, and the true unperturbed curve at 10.42 for the child comparison. The remaining entries are lower masses on changed polygons, in the order (17), (19), then the price in (21). With `--children` they use (22) and the unshifted child comparison. The lines can appear in any order. Assertions must stay enabled. See the [error analysis](../../../notes/cart-gate.md#error-allowances-for-the-passage-masses) for the numerical assumptions.

The lower payment in millionths was 810630. Including a displacement term and retaining only the exterior quarters gave a lower bound 1.03747 rounded down. The centered prices were above 1.35714 and .959. The remaining conditional costs in (18), (20) or (21)–(23) are open.

### Two children of the length-24 example

**Simulation.** [Test (20)](../../../notes/cart-gate.md#paying-for-the-displacement-in-the-child-test) uses the two outer quarters of the initial history. Take the case $(l,e,j,e',j')=(24,0,1,1,0)$, and condition on an additional signed pin. The first argument after the flag gives 12 minus the length of the left child and the second gives the pin noise. The next four control knots, space, mesh and draws as above.

~~~sh
g++ -std=c++17 -O3 -march=native pilot.cpp -o /tmp/cart-pilot
for d in 0 1 -1 2 -2 3 -3 4 -4
do
    for z in 0 1 -1 2 -2
    do
        /tmp/cart-pilot --pair24 "$d" "$z" 4 12 512 2048
    done
done
for d in 2 0 -1 1 4 5
do
    for z in 2 3
    do
        /tmp/cart-pilot --pair24 "$d" "$z" 8 24 1024 4096
    done
done
~~~

After the inputs each line gives four numbers for each child and then the sum. These are the raw deficit from $3.001s/L$ on that length $s$ and its standard error, first for the absolute optimum and then the eight-step signed score. All use the forced stop at .67. The seed for each child is fixed across runs, 633151 for left and 633152 for right. The adjusted deficit adds $d^2/5$ and subtracts $(\min(36,z^2)-4)_+$ from the sum. Compare to 1.49. The worst signed results on the two lists were

| Mesh | Pin | Signed sum | SE | Adjusted |
|---:|---:|---:|---:|---:|
|512| $(2,2)$ | .38737 | .09044 | 1.18737 |
|1024| $(1,2)$ | .95529 | .06203 | 1.15529 |

At $(2,2)$ the finer result was 1.00185 adjusted with standard error .06417. These are selected tests with no uniform control of discretization, sampling or the rest of the family.

### Grandchildren of the length-24 example

**Simulation.** At $(d,z)=(0,0)$ in the length-24 probe take the child which retains the left contact. Condition on its next signed pin using the same conventions as above, now with first argument 6 minus the length of the new left child. The two original contact tests meet at distance 6. Keep the segment from the opposite end when it reaches a new child. The first score from the signed calculation uses the sampled path throughout.

~~~sh
for d in 0 -1 1 2 -2
do
    for w in 0 1 -1 2 -2
    do
        /tmp/cart-pilot --pair12 "$d" "$w" 4 12 512 4096
    done
done
for d in 0 1 -1
do
    for w in 0 1
    do
        /tmp/cart-pilot --pair12 "$d" "$w" 8 24 2048 8192
    done
done
~~~

Here are selected signed sums. The adjustment for [test (23)](../../../notes/cart-gate.md#changing-the-payment-again-near-length-12) adds $q_{12}(|d|,w)-w^2$ at these pins. The first-generation adjustment for (21) adds $q_{24}(|d|,z)-z^2$ to the signed sums of the preceding experiment.

| Pin | Mesh | Sum | SE | Adjusted for (23) |
|---|---:|---:|---:|---:|
| $(1,1)$ | 512 | 1.62525 | .03852 | 1.79865 |
| $(1,1)$ | 2048 | 1.54080 | .02757 | 1.71420 |
| $(0,0)$ | 512 | 1.74620 | .03807 | 1.74722 |
| $(0,0)$ | 2048 | 1.78232 | .02651 | 1.78335 |

The largest adjusted deficits over the two lists were 1.79865 and 1.78335 against 1.85 for (23). For (21), using the two preceding lists, they were 1.49332 and 1.41749 against 1.81.

For the earlier charge from (20), a noiseless central pin leaves .745 per child when splitting the allowance equally. Reusing $\min(4,w^2)+b^2/5$ on the next generation gives a computed lower payment of .8039 on the child family, using the same calculation as (22) with $m=0$, $c=.15$, $k=2$ and the quadratic coefficient one. Use the unshifted inverse from (19). Thus the proposed next allowance of 1.548 at $b=w=0$ fell short on both meshes. This concerns this specific payment estimate and allocation. The unshifted rule is the last output column of the child calculation above. None of these simulations controls the continuous residuals.

### Checking the pointwise obstruction

**Computer-assisted.** For [the balanced chain at length 6](../../../notes/cart-gate.md#a-pointwise-obstruction-at-length-6), use the same compiled executable from this directory.

~~~sh
export OMP_NUM_THREADS=4
for test in six-old six-new
do
    /tmp/cart-contrast --"$test" > "/tmp/cart-$test.txt"
    python3 -B contrast.py --"$test" < "/tmp/cart-$test.txt"
done
for creator in 12 24 48
do
    /tmp/cart-contrast --saving "$creator" > "/tmp/cart-saving-$creator.txt"
    python3 -B contrast.py --saving < "/tmp/cart-saving-$creator.txt"
done
python3 -B -m unittest test_cut_pressure.CutPressure.test_six_ceiling
~~~

The length-6 runs use the same columns as the child calculation with one changed polygon. The two computed lower bounds were .664709 and .675527 rounded down. The length-3 runs give two rates, the older creating length and the upper normalizer. Each following line gives a height index, lower and upper masses on the original two-sided tube and a lower mass on the enlarged tube, all using the same incoming polygon. The three savings in millionths were 556848, 557386 and 630395 respectively. The comparison excludes the specified pointwise use of the two computed payments. The conditional average in (23) remains open.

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

## Reproducing the uniform lower sums

The [signed-tree calculation](../../../notes/cart-signed.md) uses only standard Python integer arithmetic. Run with assertions enabled.

```sh
python3 -B strip.py
python3 -B signed.py --trace /tmp/cart-table
```

The optional trace contains integer caps and means for the separate mesh diagnostic. The second script takes about a minute here. It prints lower bounds in millionths with the minimizing length cell. The full-pruning line is `(602808, 815)`. The eighth update gives `(295324, 18432)` and 463418 at length 33. These use $3.63<L$. The length denominator is rounded up to the right cell edge. All updates round cost down in units of $1/(16n^3 U)$ with $n=192$ and $U=12\cdot96^2$.

For the [joint extrema calculation](../../../notes/cart-wedge.md) and the [midpoint improvement](../../../notes/cart-midpoint.md), run from this directory

```sh
python3 -B wedge.py
python3 -B midpoint.py
```

Each script recomputes its inputs. The second gives 474757 millionths uniformly at eight levels, 634929 at length 33 and 680291 for states 9 and 12 at that length. The full-pruning minimum from length 24 is 773007 millionths before applying the linear bound with an offset. These are deterministic lower sums in the Brownian model, subject to the probability arguments in the notes.

Run `python3 -B layers.py` in the same directory for the [coupled thresholds](../../../notes/cart-layers.md). This replaces the small-length estimates and retains the large-node calculation. Its output is 583672 millionths uniformly and 750995 at length 33. The full bound with offset gives 922889 millionths.

For the [two-sided barrier](../../../notes/cart-barrier.md) run `python3 -B barrier.py`. It recomputes the coupled layers, then uses the midpoint value at large lengths. The resulting minima are 605637 millionths at eight levels and 946460 in the full table with offset 0.250.

The [child-dependent thresholds](../../../notes/cart-shape.md) use the finer grid of 256 layers. Run `python3 -B shape.py` to reproduce the current bounds from scratch. The uniform eight-cut minimum is 658939 millionths. The full table gives 973074 millionths from 24 before the offset and 1001666 after adding 0.259 in raw units.

For the [constraint on the longer child](../../../notes/cart-parent.md), run the following in this directory

```sh
python3 -B parent.py --eight
python3 -B parent.py --probes
python3 -B check_parent.py
```

The first run uses the straight upper line and computes both full pruning and the eight-cut score. It gives 1021464 millionths in the full table with offset 0.259, 683603 uniformly at eight cuts and 842027 at length 33. The second run adds four tests within the search window and gives the same full minimum. Both use integer lower sums. The last script checks slope rounding and compares the collar and probe integrals with separate floating-point calculations using NumPy and SciPy. The numerical diagnostics are separate from the proof inputs.

For the [signed noise ranges and both eligible children](../../../notes/cart-ranges.md), run

```sh
python3 -B ranges.py --steps 16
python3 -B ranges.py --eight
python3 -B check_ranges.py --steps 16
python3 -B check_ranges.py
```

The first command uses 16 steps per unit of winning noise. Its full minimum with offset is 1042030 millionths. The second uses the default eight steps per unit, with full minimum 1041844 and eight-cut bounds of 710751 uniformly and 871210 at length 33. Add `--long-only` to the second command to drop the shorter child's constraint. The two checks independently test the wall rounding and compare the radii with direct enumeration on synthetic child tables. All four commands use the standard library.

### Strip arithmetic

[strip.py](strip.py) handles $Y=2B$ for a unit Brownian bridge on its middle half. This is the law of a duration-four bridge on $[1,3]$. For an interval $[c,d]$ of width $w$, conditioning on the two end values of the middle segment and using the Dirichlet heat kernel gives
$$
 J(c,d)=\sqrt{8/\pi}\ w\sum_{k\ge1}e^{-(k\pi/w)^2}
   \left[\int_0^1 e^{-(c+wt)^2/2}\sin(k\pi t)\,dt\right]^2 .
$$
Indeed the two exterior transitions have variance 1. The killed middle transition has time 2 and eigenfunctions $\sqrt{2/w}\sin(k\pi(x-c)/w)$. Divide by the duration-four return density. Parseval gives a tail after $\lfloor1.5w\rfloor$ of at most $\sqrt 2\,e^{-2.25\pi^2}$. Clipping both ends to $[-6,6]$ costs at most $2e^{-18}$ by reflection on the whole bridge. Each allowance is below $1/P$ for $P=10^7$, using $e>2.718$ and $\pi>3.14$. Use $J(-6,w)$ as a lower bound for $F(w)$.

Heights are in $1/M$ units with $M=1024$. Use $N=64$ equal panels in the composite Simpson rule on $[0,1]$. The Gaussian table contains lower approximations to $e^{-j^2/D}$ for $D=2(MN)^2$. For the starting multiplier $e^{-1/D}$ use the alternating series through degree three, rounding each of the last three terms down with its sign. Repeated multiplication uses successive odd powers and rounds down at scale $S=10^{36}$. Expanding the product for row $j$ uses $j^2$ copies of the starting multiplier and at most $j^2+j$ rounded multiplications, all with factors in $[0,1]$. Before the last conversion the error is at most
$$
 j^2(1/(24D^4)+5/S)+j/S <1/P .
$$
After conversion allow $2/P$. For the sine table reduce to $[0,\pi/2]$, take $\pi$ in $[3.141592653589,3.141592653590]$, and use the alternating expansion through degree 17. The error before flooring is at most $2^{19}/19!+10^{-12}<1/P$. Allow another $2/P$ including conversion. Simpson weights are nonnegative and sum to one after scaling, so $5/P$ covers both tables and division of the weighted sum.

The absolute fourth derivative of the integrand in brackets is at most
$$
 3 w^4+8w^3 k\pi+6w^2(k\pi)^2+4w(k\pi)^3+(k\pi)^4.
$$
The Gaussian derivative bounds $1,1,1,2,3$ follow by writing the Gaussian as a characteristic function and bounding the absolute moments up to order four. Use $\pi<22/7$ and divide by $180N^4$ for the quadrature allowance. For the spectral factor use $(1-x/m)^m\le e^{-x}\le (1+x/m)^{-m}$ for $0\le x\le m$, $m=2^{28}$, with outward rounding at each squaring. The resulting enclosures of $J$, in units of $1/P$, include

| Interval | Lower | Upper |
|---|---:|---:|
| $[-6,0]$ | 1081541 | 1081936 |
| $[-1,1]$ | 916968 | 916977 |
| $[-2,1]$ | 3772624 | 3772665 |
| $[-3,3]$ | 9785387 | 9785970 |
| $[-6,6]$ | 9992053 | 10000000 |

As a check on the normalization, reflection at zero makes $F(0)$ the difference of the negative-negative and negative-positive quadrant probabilities of the bridge at times 1 and 3. The correlation is $1/3$, so the difference is $\arcsin(1/3)/\pi$. The script checks the first enclosure against the power series for this value, allowing for truncation at $-6$.

## Where the uniform bound loses credit

[signed.csv](signed.csv) reuses paths from the contact pilot to compare the terms of the [signed calculation](../../../notes/cart-signed.md). The first six columns specify the run as in `pilot.csv`. All score columns are spatial means averaged across paths. The comparison starts with the actual eight-cut score. The remaining columns follow only the signed maximizers, with the same eight-level limit. They omit the cell straddling 0.67 and use the exact mesh bias at shorter forced tips.

| Column | Payment |
|---|---|
| `eight` | Original eight-cut score, identical paths to the corresponding pilot row |
| `signed` | Full gain cap $C=G$ in (1), retaining the actual winning noise |
| `one_side` | Use only the signed maximum $m$ and squared noise $n$ there, paying $\min(G,n,G+(a+\lvert m\rvert)^2-b)$ |
| `height` | Use the height of the competing peak as in $q_h$ |
| `two_tests` | Use just the two tests in (4) |
| `cap` | Integer table cap and the compensation $\min(0,G-C)$ below 6, ordinary signed charge above |
| `small_uniform` | Replace capped $Q$ below 6 by its table credit, keeping the compensation |
| `uniform` | Also replace each charge at lengths at least 6 by its uniform credit |

The two replacements by expectations are diagnostics. There is no pathwise ordering for those columns. `uniform` still uses the realized split locations, while the deterministic lower sum minimizes over them.

At length 33 in state 9 on the coarser mesh, the ordinary score was 3.1228 and `signed` gave 3.1159. The height and two-test versions retained 3.1156 and 3.1113. Using the signed maximum alone gave only 2.2008. The cap and compensation reduced the signed score to 2.9203. Replacing the small-node payments with their uniform credits reduced it to 1.4117. Replacing the large-node payments as well left 0.7316. These differences identify where more accurate integration is likely to matter. They include selection effects at this particular state and resolution and have no rigorous error allowances.

Build `/tmp/gate` as above and generate `/tmp/cart-table` with `signed.py --trace`. Then reproduce the rows with

```sh
tail -n +2 signed.csv | cut -d, -f1-6 | tr ',' ' ' |
  while read -r s id rate space mesh reps; do
    /tmp/gate "$s" "$id" "$rate" "$space" "$mesh" "$reps" /tmp/cart-table
  done > /tmp/signed.rows
tail -n +2 signed.csv | diff - /tmp/signed.rows
```

## How many ancestor walls matter?

[The proposal](../../../notes/cart-walls.md) uses the signed tree to depth eight. [walls.csv](walls.csv) compares three scores on each path with the actual eight-cut budget payment. The first score uses the two tests of the signed calculation, with early payment for nonpositive signed maxima. It pays the exact mesh bias at lengths up to 0.67, including the part of the cutoff cell omitted in `signed.csv`. The next two columns of scores discard the whole remaining contribution of a child if the walls touching its endpoints, alone or with one extra wall, cannot represent all incoming constraints. The forced tip needs no wall information. The program checks the ordering on every draw. The final two means and their standard errors use within-path differences from the first signed score.

Reproduce the rows using the compiler command above and run

```sh
tail -n +2 walls.csv | cut -d, -f1-6 | tr ',' ' ' |
  while read -r s id rate space mesh reps; do
    /tmp/gate "$s" "$id" "$rate" "$space" "$mesh" "$reps" --walls
  done > /tmp/walls.rows
tail -n +2 walls.csv | diff - /tmp/walls.rows
```

The domination check compares ceilings at every interior mesh site. It uses the analytic initial walls while the sampler approximates their law by polygonal walls and grid quadrature. It does not test continuous dominance between sites. Rows share seeds with the original pilot and use the same approximate sampler. These differences are diagnostics, with no certified approximation or uniformity over incoming states.

## Integrating the final two cuts

[The calculation](../../../notes/cart-integral.md) uses four [incoming states](wall_states.md)
from the length-33 pilot. Run these commands here with assertions enabled.
The direct rejection check uses NumPy. The small integer calculation uses
standard Python and tests path 69 on four cells.

```sh
python3 -B check_integral.py
python3 -B draw_walls.py --draws 1000000 > /tmp/wall-draws.csv
python3 -B check_integral.py --draws /tmp/wall-draws.csv
python3 -B enclose_four.py
python3 -B enclose_four.py .001
```

To regenerate [integral.csv](integral.csv), first try a single grid and
then the full table. The two-level calculation at 16 cells takes several
minutes. Floating-point results can depend on the platform.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic -ffp-contract=off integral.cpp -o /tmp/integral
/tmp/integral wall_states.csv 4 12 32
python3 -B check_integral.py --generate /tmp/integral > /tmp/wall-integral.csv
python3 -B check_integral.py --table /tmp/wall-integral.csv --draws /tmp/wall-draws.csv
```

The arguments after the file are the number of grid cells, quadrature
orders for height and space, then optional wall padding, a single state
name and the number of subdivisions for dominance tests. The latter
defaults to the probability grid and must be a multiple of its size.
`D` and `loose` are the tight and loose survival masses. The two errors
check mass recovery at the root and in the children, relative to the
incoming mass. The next four fields give conditional means under the
tight constraints for one cut, two cuts with three walls, two cuts with
full history and the removed payment. With padding, the three-wall
calculation discards whenever the separate witnesses are possible.
The low and high columns evaluate the corresponding conditional mean
bounds before accounting for numerical errors.

See [the integer arithmetic](enclose_four.md) and [the continuous
monitoring diagnostic](wall_contact.md). To reproduce the missed discard,
flat-wall checks, and polygonal approximations, run

```sh
OPENBLAS_NUM_THREADS=1 python3 -B wall_contact.py
OPENBLAS_NUM_THREADS=1 python3 -B contact_bounds.py
```

## Continuous stopping probability

[The error argument](../../../notes/cart-contact-sign.md) and
[enclosures](contact_sign.csv) cover the four restored contact states and
the comparison with 16-cell monitoring. The generator uses standard Python
and a C++17 compiler with unsigned 128-bit integers. Run from here with
assertions enabled. A quick test of the narrowest time interval uses path
1346 at nominal resolution 64. The full table uses 128.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic contact_sum.cpp -o /tmp/contact_sum
python3 -B certify_contact.py /tmp/contact_sum --path 1346 --n 64
python3 -B certify_contact.py /tmp/contact_sum > /tmp/contact_sign.csv
diff -u contact_sign.csv /tmp/contact_sign.csv
```

After the name, nominal resolution and actual polygon segment count,
all endpoints are outward rounded **in trillionths**. The first two pairs
are unnormalized contact masses for the inherited walls and after adding
the zero-height ceiling. The next pairs are the conditional probabilities
of a positive signed maximum under continuous and 16-cell monitoring.
The last pair bounds the stopping contribution to the conditional mean
in raw cost units. Each run checks both flat-wall identities, the narrow
strip bound and separation from the grid results.

## Positive winners

[The two-cut argument](../../../notes/cart-positive.md) uses the same
[restored contacts](../../../notes/cart-contact-sign.md) and the bounds
in [contact_sign.csv](contact_sign.csv). Run from this directory with
assertions enabled. The first computation takes several minutes. The
remaining steps use the saved CSV files as inputs.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic contact_sum.cpp -o /tmp/contact_sum
python3 -B winner.py /tmp/contact_sum > /tmp/winner.csv
diff -u winner.csv /tmp/winner.csv
python3 -B positive.py --joint > /tmp/joint.csv
diff -u joint.csv /tmp/joint.csv
python3 -B positive.py > /tmp/positive.csv
diff -u positive.csv /tmp/positive.csv
python3 -B contact_family.py /tmp/contact_sum > /tmp/contact_family.csv
diff -u contact_family.csv /tmp/contact_family.csv
```

* [winner.csv](winner.csv) contains directed integer quadrature sums in
  units of $2^{-54}$ before the analytic allowance. The subtracted term
  rounds up, all others round down. Thresholds are in thousandths.
  Use e.g. `--path 1346` with `winner.py` for one example.
* [joint.csv](joint.csv) groups results by path and height band, open at
  the lower endpoint and closed at the upper endpoint, in thousandths.
  Probabilities are in trillionths of the incoming law. Each side column
  includes the height restriction. Indices 0 through 3 use increasing
  distances from the nearer endpoint, given by sorting $5\ell/16$,
  $6\ell/16$, $7\ell/16$ and $\min(0.67,\ell-0.67)$. A central test
  certifies winners farther from both endpoints than its distance.
  An edge test certifies winners nearer to an endpoint.
* [positive.csv](positive.csv) gives the incoming height cap, strip
  exponent, exception probability and child loss allowance, then joint
  left and right probabilities with a positive winner, positive split
  and forced tip contributions, and bounds for one and two cuts. All
  numerical bounds use trillionths except the exponent (`rate`) in
  millionths. Costs are raw. The last four fields report the full-history
  lower bound, maximum discard loss, three-wall lower bound and bias cap.
* [contact_family.csv](contact_family.csv) gives lower common and upper
  enclosing contact masses and lower bounds on the full-history two-cut
  mean and its increase over one cut. All four bounds use trillionths.

## Full-history subtrees

[The first-exception argument](../../../notes/cart-subtree.md) uses the
contact mass lower bounds in contact_sign.csv and the local allowances
in positive.csv. Run with assertions enabled.

~~~sh
python3 -B subtree.py > /tmp/subtree.csv
diff -u subtree.csv /tmp/subtree.csv
~~~

In [subtree.csv](subtree.csv) the last four columns are in trillionths.
They give upper losses as fractions of initial bias at depths 0–1 and
at later depths, the lower retained fraction, and the lower raw score.
The cut count starts afresh at each example and keeps every wall.

## Checking the competing peak

[The separate payment proposal](../../../notes/cart-witness.md) uses
the same pilot as the three-wall comparison. Reproduce the nine paired
runs in [witness.csv](witness.csv) with the following commands.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic -ffp-contract=off pilot.cpp -o /tmp/gate
/tmp/gate --check
tail -n +2 witness.csv | cut -d, -f1-6 | tr ',' ' ' |
  while read -r s id rate space mesh reps; do
    /tmp/gate "$s" "$id" "$rate" "$space" "$mesh" "$reps" --witness
  done > /tmp/witness.rows
tail -n +2 witness.csv | diff - /tmp/witness.rows
~~~

Each mean has its path-level standard error in the next column. All
scores include forced tips within their horizons. The first three give
the three-wall score, the floor alone, and the ideal payment only on a
full-mesh crossing. The grid columns combine the floor and a witness on
a grid of 128 or 512 subintervals of the whole node. The two_cuts column
keeps the full peak tests and allows at most two cuts from the first
node of length at most 2.25. The separate columns use that shorter
horizon, a price independent of location, and the indicated witness grid.
The two losses compare grid128 and two_cuts individually to three on the
same draw. The extra25 column measures the part of three minus floor from
nodes of lengths at least 2 and strictly below 5.

## Witness payments under continuous upper walls

[The four-node calculation](../../../notes/cart-witness-bounds.md) uses
[mid_states.csv](mid_states.csv). The pilot export follows the same
[coordinate conventions](wall_states.md) as the last-cut examples.
Here --mid-states exports every surviving node clear of the initial
walls with length in [2,5), at any remaining positive depth. The rows
were selected for geometry. Reproduce them with the pilot built above.

~~~sh
/tmp/gate 33 9 4 16 256 260 --mid-states |
  grep -E '^(name|d4_p8_i830_1726|d5_p93_i2144_3296|d3_p114_i3216_3856|d5_p260_i456_1356),' |
  diff -u mid_states.csv -
~~~

Run the integer sums with assertions enabled. Each command accepts
--path 8, 93, 114 or 260 for a single row. The generator checks a
midpoint cutoff under a flat contact law against the analytic excursion
mass and tests an empty interval.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic contact_sum.cpp -o /tmp/contact_mid
python3 -B witness_mass.py /tmp/contact_mid --workers 4 > /tmp/masses.csv
diff -u witness_mass.csv /tmp/masses.csv
python3 -B witness_mass.py /tmp/contact_mid --workers 4 --locations > /tmp/locations.csv
diff -u witness_locations.csv /tmp/locations.csv
python3 -B -m unittest -v test_witness_price.py
python3 -B witness_bound.py > /tmp/payments.csv
diff -u witness_bound.csv /tmp/payments.csv
~~~

* [witness_mass.csv](witness_mass.csv) gives directed sums in units of
  $2^{-54}$ before the analytic allowance. Upper=1 rounds up. Incoming
  is the outer polygon and base is the inner polygon. Numeric height
  and witness thresholds are thousandths. A blank witness field omits
  the lower tests.
* [witness_locations.csv](witness_locations.csv) uses the lower endpoint
  of a positive band in the height field. Center and edge labels specify
  the relaxed region, with distance indices in sixteenths of the length.
* [witness_bound.csv](witness_bound.csv) uses trillionths after the path
  and exact length. It gives inner lower and incoming upper masses, then
  lower bounds on the retained fraction, witness probability, floor,
  score using only heights, score with location tests, and gain over
  the actual floor. Costs are local and unnormalized by length.

## Propagating the four contact examples

[Passing payments to both children](../../../notes/cart-propagation.md) uses the
two witness input tables above. Run in this directory with assertions enabled.

~~~sh
python3 -B -m unittest test_propagate.py test_witness_price.py
python3 -B pass_children.py | diff -u pass_children.csv -
~~~

In [pass_children.csv](pass_children.csv) entries after path and remaining
cuts are trillionths. The two visit columns enclose the probability that a
uniform point reaches an immediate signed child of length at least 2.
The remaining columns give raw lower bounds for the local payment, the
two children with one cut each, the children through the remaining depth
using neither line, the new cut alone or both endpoint lines, then the
local payment plus that last child bound. The score keeps the full signed
history and pays bias at length at most 0.67 before the depth check.

For the [one-root full-pruning calculation](../../../notes/cart-propagation.md#8-one-long-root)
run the following separately. It rebuilds the 82-range table with the
additional two-extrema estimate for each incoming slope in lengths
$[2.5,4.25)$. It uses no witness CSVs or short cutoff.

~~~sh
python3 -B propagate_long.py
~~~

The three minima in millionths and their cell indices are
(973821, 799), (1034388, 6335) and (1059033, 13823).

To include the [midpoint cap and tangent bounds](../../../notes/cart-barrier.md#a-common-cap-at-the-actual-midpoint)
for lengths from 7, run

~~~sh
python3 -B -m unittest test_propagate test_paired_ranges
python3 -B propagate_long.py --tangents
~~~

The local payments in millionths include 205322 at length 33 and 325256
uniformly from 96. The minima are (973821, 799), (1054430, 4648) and
(1092922, 12287), with 0.325 added to the raw cost in the last case.
The table still uses 3.63. Using 3.6342 in the final comparison gives
1.09418. The tests use floating-point integration for comparison only.

## Continuous winning heights

The [additional estimate](../../../notes/cart-walls.md#pricing-the-two-tests)
uses continuous monitoring on both sides of a prescribed signed winner.
Generate the table and run the length recursion from this directory.
Keep assertions enabled throughout. The error proof uses binary64
arithmetic with nearest rounding, no reassociation or contraction.

~~~sh
python3 -B ../two/gauss.py > /tmp/cart-gauss.h
cmp ../two/gauss.h /tmp/cart-gauss.h
g++ -Wall -Wextra -Werror -fopenmp -std=c++17 -O3 -ffp-contract=off \
    -fno-math-errno -fno-trapping-math -march=native -mprefer-vector-width=512 \
    height.cpp -o /tmp/cart-height
OMP_NUM_THREADS=4 /tmp/cart-height 16 32 64 6 16 128 > /tmp/cart-height.txt
sha256sum /tmp/cart-height.txt
python3 -B propagate_long.py --height /tmp/cart-height.txt
~~~

The six arguments are length cells per unit, boxes of shorter fractions,
noise bands per unit, time segments per arm, first length index and
exclusive end. The reported run uses these parameters only. Each row
starts with the length index. Each fraction box has nine records, four
for a line on the short arm, four on the long arm and one free. Slopes
are −0.5, 0, 0.5 and 1. Each record gives the price followed by six
lower cumulative probabilities in millionths.

The table digest was
`99c1514140f16967159f137a79a584be202d4d6b5917b41d94a094b1addb9123`.
The minima at normalization 3.63 are (1057200, 576), (1123758, 4769)
and (1162776, 11487), including offset 0.325 only in the last row.
See [the long-root implication](../../../notes/cart-propagation.md#8-one-long-root)
for the normalization and review status.

The [two-line obstruction](../../../notes/cart-walls.md#why-pointwise-prices-alone-cannot-reach-three)
uses the same binary. Run

~~~sh
/tmp/cart-height --obstruction
python3 -B -m unittest test_witness_price
~~~

The upper diagonal entry at length 16 and slope 0.625 is 11.288687
to six decimals. The Python test checks the Gaussian moments and tails
for the remaining doublings by rational inequalities. The obstruction
bounds the pointwise relaxation only.

## Averaging winning locations

Use the height table above, with the same floating-point requirements.
From this directory run

~~~sh
g++ -Wall -Wextra -Werror -fopenmp -std=c++17 -O3 -ffp-contract=off \
    -fno-math-errno -fno-trapping-math -march=native -mprefer-vector-width=512 \
    location.cpp -o /tmp/cart-location
OMP_NUM_THREADS=4 python3 -B propagate_long.py --height /tmp/cart-height.txt \
    --locations /tmp/cart-location
~~~

The driver sends 2,304 unrestricted prices in millionths to the executable.
The executable uses length cells of width 1/192 on [1.5,12), two endpoint
lines and both orientations of each location box. It returns 2,016 rows,
each with the cell index, all 595 prices in the lower triangle of the
symmetric matrix of slope pairs in row order, and two fresh-root prices.
The labels are the 20 quarter slopes in increasing order, the free
endpoint, then the first 13 slopes with reach 15/32. The unrestricted
price is entry 230 with indices starting at zero. The driver checks
both the slope order and the order between reaches. The fresh columns are
residual prices before adding the common unit, first with uniform child
prices and then also using selected child masses. The driver checks
[the fresh-block comparisons](../../../notes/cart-walls.md#a-full-mass-calculation).
At the matched block these columns are 2319529 and 2322337 in millionths.
The minimum excess over the better of two and three equal bins on lengths
3 through 5.5 is 79200 millionths. From 2.9 through 5.68 the lower
bound is 23272 millionths, and from 2.86 through 5.74 it is 4340.
The second fresh price uses [the largest prefix loss](../../../notes/cart-walls.md#only-the-largest-prefix-loss-is-needed)
for selected children from length 1.5.

The driver calls the same executable with `--records` to continue with
both endpoint slopes in physical coordinates. It sends 84 pairs of
truncated payment bounds for lengths 12 to 95, then the full triangles
from length 3 up to 12. The 7,488 output rows give cells per unit,
cell index, unrestricted residual price, the maximum over all label
pairs, the price with both slopes zero, the price for one slope of
$-2$ and one free end, and the maximum after adding 0.95 times each
slope clipped to $[-0.8,0.8]$ (free counts as 0.8). The eighth column
is the minimum after deducting the two credits used in
[the lower bound from shared cuts](../../../notes/cart-propagation.md#a-lower-bound-from-shared-cuts-at-84).
All six prices use the same millionth units. The first six columns are available with
`--frontier`. The [record comparison](../../../notes/cart-propagation.md#a-ceiling-using-all-nearer-candidates)
uses the fourth and seventh columns. To check the displacement
inputs and the Gaussian window constants run
`python3 -B -m unittest test_cut_pressure` from this directory. The first three columns alone are available with `--extend`.
The maximum is used to [bound the benefit of exact averaging](../../../notes/cart-propagation.md#a-test-on-the-entire-table).
There are 48 cells per unit
from length 12 up to 96 and 12 from 96 up to 384. The extension uses
about 163 MiB for its tables, including the four combinations of
reach at the transition below length 12. It also computes the ceiling
prices below for the local truncations from length 12 up to 24.
From length 12 up to 384 it also [averages both child prices](../../../notes/cart-propagation.md#averaging-above-length-12)
against bounds for the joint location and height distribution.
The integrated estimate uses four updates per height band, with two sets
of conditional prices and direct conversion to the short table before
rounding the physical slopes. From length 30 it uses [parabolic bounds](../../../notes/cart-walls.md#parabolic-bounds-in-physical-distance). Run `/tmp/cart-location --parabola` to print the 353 upper entrance bounds indexed by slope in units of 1/64 and the 15 rows of lower cap bounds at heights from -56/16 to 8/16.
Use `/tmp/cart-location --flux` to print just the 2,904 rows of
[marked integrals](../../../notes/cart-walls.md#a-single-marked-segment).
Each row has the signal, height index and 24 upper ratios in units of
$10^{-8}$, starting at the center for one of the two orientations.

With common noise through the cell just below 192, the minima in
millionths using the factor 3.63 are (2175731, 2068) below length 12
from cell 1, (2086218, 4607) from 12 up to 96, and (2077804, 2303)
from 96 up to 192. From length 192 with offset 0.494384 the minimum
is (2067801, 2333) below 384. The driver takes another 4,608 cells of
width 1/12 with both endpoints free, giving (2067801, 4667) from
384 up to 768. These last cells are computed in Python and are outside
the executable's output files. Cross multiplication checks the
[exact limiting ratio](../../../notes/cart-propagation.md#the-exact-limit-of-this-last-step)
at cell 2333, whose raw price is 110301040 millionths.
See the [mass calculation](../../../notes/cart-walls.md#averaging-the-two-line-prices)
and [extension to arbitrary lengths](../../../notes/cart-propagation.md#8-one-long-root).

The same run checks the [ceiling at first length below 48](../../../notes/cart-propagation.md#a-ceiling-at-first-length-below-48). The line starting with `signed frontier 48` uses the improved expected count on one sequence of root lengths. Run `python3 -B -m unittest test_cut_pressure.CutPressure.test_signed_frontier` for the two tail estimates.

For a reproducibility check, these are SHA-256 digests for the
output tables, including the final newlines. The reference run used
separate passes for the Brownian integrals and the prices,
reusing the same unrounded integration data.
The commands above compute the columns together. These checks use the [partial endpoint
comparison](../../../notes/cart-walls.md#applying-the-short-line-at-an-actual-cut)
and the [curvature correction](../../../notes/cart-walls.md#carrying-curvature-to-a-smaller-interval)
above length four. They include the [chord](../../../notes/cart-walls.md#using-the-full-stopping-cost),
[longer ceilings](../../../notes/cart-walls.md#excluding-impossible-winners)
and [balances by location](../../../notes/cart-walls.md#using-box-enclosures)
throughout the table below length 12. Split payments use eight
[subcells](../../../notes/cart-walls.md#subdividing-the-split-payment) per adverse box. Pressure mode keeps the original twelve straight
slopes and the earlier tail and pin prices throughout.

~~~text
84cae843867e9cf1f2e810a5d33853e085e63b5a648abd5f834b50d3d4fa892b  locations
9efae058882920c84b17b78cac1e7b799bc355c968834c7419de950dc6ba7e65  extension
152ca30e72df80a0204b18028df5bfe7c243b084ce135b3e3e5117d73554b6ef  frontier
~~~

### One split by perturbing its ceiling

The [ceiling comparison](../../../notes/cart-walls.md#a-split-price-through-length-24)
tests 80 signal intervals, all of width 1/4. To repeat just that calculation,
use the same build as for averaging locations.

~~~sh
OMP_NUM_THREADS=4 /tmp/cart-location --profile > /tmp/cart-profile
sha256sum /tmp/cart-profile
python3 -B -m unittest test_witness_price.WitnessPrice.test_midpoint_profile_start
~~~

The two columns are four times the left signal and the lower cost in
millionths. The minimum is 136789 at index 40. The output SHA-256 is
`a754166a4337bc2345b01cdf6eb12d40a5d3938f4c7222ea63210893792cf8b0`.

### Two conditional height tests

[The differential comparison](../../../notes/cart-walls.md#two-height-tests-on-the-brownian-density)
uses the integer [pressure rows](pressure.txt). To check the rational
bounds alone run

~~~sh
python3 -B -m unittest test_witness_price.WitnessPrice.test_pressure
~~~

To regenerate all the inputs from the height table, use the same build
as for averaging locations and run

~~~sh
OMP_NUM_THREADS=4 python3 -B propagate_long.py --height /tmp/cart-height.txt \
    --locations /tmp/cart-location --pressure
~~~

This option stops at length cell 1368 and compares the first eight
columns with the saved file. The ninth column includes partial lines only
at this last step. The driver checks the new price at that location. Each row gives the location index, the lower height index
in units of 1/32 relative to the signal at the midpoint, the cap, the
lower and adverse mass, the ordinary price and the two individual child
increases. All prices are in millionths.

### Short terminal price

**Simulation.** Compare the [short price and crossing test](../../../notes/cart-signed.md#averaging-past-48)
on the same signed tree from a free root. At lengths below 1.5 use (6).
The six outputs use the common payment alone, then 3, 9 or 17 equally
spaced witnesses, then the entire search mesh below 5, then the entire
mesh at every split. The three finite witness lists apply only below 5.
Round the middle half inwards and the witness sites to the nearest mesh
point in that range. Each printed result is a mean and its standard
error across roots, in units of $L/R$ including the common 1. The seed
is 388949, reset at each invocation with the libstdc++ normal generator.

~~~sh
python3 -B -m unittest test_cut_pressure.CutPressure.test_short_signed_price
g++ -std=c++17 -Wall -Wextra -O3 short.cpp -o /tmp/cart-short
for R in 224 280 352; do /tmp/cart-short "$R" 1024 512; done
/tmp/cart-short 280 4096 256
~~~

| Root | Sites per unit | Common alone | 3 | 9 | 17 | Mesh below 5 | Mesh everywhere |
|---:|---:|---:|---:|---:|---:|---:|---:|
|224|1024|2.36225|3.03385|3.13741|3.17871|3.28696|3.30016|
|280|1024|2.35180|3.02973|3.13244|3.17299|3.27733|3.29175|
|352|1024|2.35619|3.03681|3.13994|3.18132|3.29212|3.30560|
|280|4096|2.35733|3.04993|3.14947|3.18514|3.29773|3.31270|

Standard errors are below 0.013. These runs compare the available
payments before attempting a long integration. A mesh winner changes
the descendants and their constraints. Neither the discretization
error nor the minimum over root phases is controlled by this table.

### Conditional crossing at the signed pin

**Simulation.** On the same roots as [the short price comparison](#short-terminal-price),
use [the conditional payment](../../../notes/cart-signed.md#8-integrating-a-crossing-without-a-location-for-the-negative-peak)
below length 5. Columns 0 and 5 of the output repeat the common floor
and full search mesh below 5. The intermediate columns are as follows.

| Root | Sites per unit | Endpoint alone | One pair | One pair with lines | Three pairs and four tangents with lines |
|---:|---:|---:|---:|---:|---:|
|224|1024|2.82829|3.12739|3.20283|3.20898|
|280|1024|2.81915|3.11837|3.19379|3.19994|
|352|1024|2.82507|3.12835|3.20783|3.21406|
|280|4096|2.82534|3.12474|3.20027|3.20656|

~~~sh
python3 -B -m unittest test_cut_pressure.CutPressure.test_pin_images
g++ -std=c++17 -Wall -Wextra -O3 short.cpp -o /tmp/cart-short
for R in 224 280 352; do /tmp/cart-short "$R" 1024 512 images; done
/tmp/cart-short 280 4096 256 images
~~~

Use the tangent at $5/8$, adding $0.9,0.4,0.15$ for the final column
and taking the minimum of the miss bounds. The endpoint column uses
only the range of the final gap, except for the narrow wedge shortcut
shared by all methods. Without lines use no terminal weight. A line
from the remote endpoint descends with slope $\sqrt p\,h-z\sqrt q/2$.
At the new cut, when $p\ge1/3$, use half the upper bound on the bracket
in [equation (4)](../../../notes/cart-walls.md#a-single-reference-law-for-a-box-of-locations)
for $0\le Vt\le1/3$, where $V=4p-1$. Indeed at distance fraction
$x$ from the cut use $Vt=x/(1-x)$, so the bound on $2B_0(1-x)$
is $2x$ times this bracket. Use eight subdivisions for each bracket.
Omit the arm estimate at an exact search edge and skip image pairs
with a large exponential prefactor. The four intermediate standard
errors are below 0.012. The check in rational arithmetic applies to
one continuum pin box. Plugging a mesh winner into the conditional
formula gives a diagnostic with no certified mesh error.

### Two-sided averaging

**Simulation.** At length 48, how much of the signed score survives
when using two comparison laws in [the band update (106)](../../../notes/cart-walls.md#a-band-that-pays-for-favorable-locations)?
The following **synthetic** laws test required precision. The test
restarts at every node from a pair of rounded labels. The profile
below checks how far those assumptions are from the signed tree.

~~~sh
g++ -std=c++17 -fopenmp -O3 -Wall -Wextra renewal.cpp -o /tmp/cart-renewal
export OMP_NUM_THREADS=2
/tmp/cart-renewal 1600 483 1 .40 .08 1 | tail -1
/tmp/cart-renewal 1600 483 4 .40 .08 1 | tail -1
/tmp/cart-renewal 1600 483 4 .35 .10 4 | tail -1
/tmp/cart-renewal 1600 483 4 .50 0 0 | tail -1
/tmp/cart-renewal --profile 48 1024 1024 .4
~~~

| Maximum reach of loose test | Tighter curvature | Slope decrease | Extra eighths | Mesh | Both ratios | Direct images | Adverse only |
|---:|---:|---:|---:|---:|---:|---:|---:|
|1/4|0.40|0.08|1|2.96313|2.73973|2.87774|2.32284|
|5/8|0.40|0.08|1|3.26909|3.05150|3.15563|2.67444|
|5/8|0.35|0.10|4|3.26909|3.00741|3.15563|2.67444|
|5/8|0.50|0|0|3.26909|3.15563|3.15563|2.67444|

All columns include one unit of common noise and use $L/R$ scaling.
Mesh and direct images average under the loose law alone, with
crossings measured on the mesh or by one image pair below length 5
respectively. Both ratios and adverse only use that image payment
and (106) with the two laws or with zero lower ratios. In increasing
height order add one observation at a time. For a favorable increment
use the new tight weight divided by cumulative tight weight through
this observation, using zero on absent mass. Otherwise use loose
weights. Start at the first observation of positive loose weight.
These empirical ratios need not preserve the order in (105). The last
row checks coincidence of the two laws.

For each length index $i=9,\ldots,288$ in sixths use 1,600 independent
free bridges on the middle half with 256 steps, normalized to duration
one for the entire interval. Seed mt19937_64 with $483+i$ and use
libstdc++ normals. Add $0.5826/\sqrt{512p(1-p)}$ to both peak heights
and the signed noise as a heuristic continuity correction, using
the signed location $p$. Reuse the bridges across all labels and
combine reflected states. Interpolate child prices in length, using
the short price below 1.5 and zero on unobserved states.

At each end the loose state is absent or has physical slope $d$ and
reach in eighths from 2 to the specified maximum. On the middle half
enforce the parabola $dt+t^2/4$ in physical distance on this reach,
using the mesh. On the exterior quarter replace it by its chord.
Thus in duration-four coordinates the weight is
$(h-Y(1))_+$ with $h=d\sqrt l/2+A/8$ in the orientation from that end.
Clip $h$ from below at $-1$ and raise the linear coefficient over the
entire reach accordingly. The tighter test decreases $d$, replaces
the curvature $1/2$ by the indicated value and extends the reach up
to 3/4, using the same clipping rule. An absent state stays absent for
this comparison. Transfer the old slope by chord subtraction, and use
the maximum reduced secant on nine sites of the new curve through
the allowed reach, including the derivative at zero. Round to the
nearest of the eleven slopes in [the code](renewal.cpp), dropping
slopes above 2. Round the reach down and omit it below a quarter.
The prescribed slope decrease, curvature and reach are reset on each
step. This is the main relaxation being tested.

**Check on actual signed histories.** The profile option instead runs
from 1,024 free length-48 roots on a mesh of 1,024 sites per unit,
seed 388949. It carries [the derivative floor](../../../notes/cart-walls.md#two-inward-derivative-bounds)
at curvature 0.4 on the realized tree. Compare its slope with an
estimate of the upper slope at curvature 0.5 using 129 secant sites
through the incident ceiling's actual reach, carried down with the
same chord changes. Count ends with a positive incident reach,
including those below a quarter. The last two columns give fractions
with the longest reach exceeding the incident one by over an eighth
of the node length and with the lower parabola reaching the far
endpoint at height at most zero respectively.

| Length | Ends | Mean slope gap | Gap > 0.08 | Gap > 0.15 | Longer reach | Far endpoint |
|---|---:|---:|---:|---:|---:|---:|
| $[1.5,2)$ |25622|0.13827|0.50382|0.33452|0.36047|0.23273|
| $[2,2.5)$ |15128|0.11072|0.44328|0.26970|0.32403|0.17610|
| $[2.5,3)$ |10081|0.09276|0.39689|0.23103|0.29184|0.13282|
| $[3,4)$ |12244|0.07430|0.32334|0.16808|0.26184|0.07971|
| $[4,5)$ |7033|0.06102|0.28409|0.12555|0.20119|0.04180|
| $[5,6)$ |4916|0.04808|0.22437|0.09906|0.15338|0.01465|
| $[6,8)$ |6280|0.02924|0.11433|0.04204|0.13869|0.00478|
| $[8,16)$ |7226|0.01712|0.07099|0.02062|0.01661|0.00028|
| $[16,48)$ |2059|0.00321|0.00826|0.00049|0.00000|0.00000|

Thus one fixed comparison width does not cover these histories. The
profile gives neither transition enclosures nor a bound on the cost
of the missed states. The simulated values give no lower bound on the
long-root risk. Test the two actual propagated envelopes before
scaling up a continuum calculation.

### Residuals on reached states

**Simulation.** Evaluate [the residual sum (111)](../../../notes/cart-walls.md#what-the-residual-calculation-estimates)
on states collected along the signed mesh tree, using the derivative
floor at curvature 0.4 with the actual reaches. Use the preceding
synthetic direct-image table **only as trial prices**. At each
reached node recompute the local averages using the two propagated
curves. The realized column telescopes with actual pins on the mesh.
The three following columns use loose averages, both ratios, and both
ratios with a guard on small samples. The last column removes favorable
mass from the band update. In all cases include the common 1 once.

~~~sh
g++ -std=c++17 -fopenmp -O3 -Wall -Wextra renewal.cpp -o /tmp/cart-renewal
export OMP_NUM_THREADS=4
for R in 24 32 40 48; do /tmp/cart-renewal --residual "$R" 256 6400 .4; done
~~~

| Root | Trial | Realized | Loose | Both | Guard | Adverse only |
|---:|---:|---:|---:|---:|---:|---:|
|24|3.20674|3.29509|3.19917|3.11251|3.11043|2.61899|
|32|3.16963|3.26338|3.17351|3.08286|3.08057|2.67051|
|40|3.17261|3.22824|3.16859|3.07340|3.07012|2.70438|
|48|3.15563|3.24106|3.14850|3.04643|3.04342|2.71495|

Use 256 paths per root at 1,024 steps per unit from the profile
generator. For each nearest length index $i$ reuse 6,400 free proposals
from the synthetic sampler with seed $22548+i$. In the comparison
averages round the parent length to $i/6$ for both the local mean
and its subtracted trial value. Keep the fractions of active domain,
rounding their edges in the search to the nearest of 32 steps. Apply
the mesh constraints and [the exterior weights (110)](../../../notes/cart-walls.md#the-two-exterior-quarters),
dropping constants. For the tighter test impose the smaller coefficient
from the outer-quarter calculation also through the original inward
reach, even when the opposite constraint would no longer require it.
Estimate the Mills tail in (110) beyond 10 by five asymptotic terms.
Use the 129-site slope estimate for outgoing labels as for incoming
ones. Interpolate parent and child trials in length, using (6) itself
below 1.5. The trials at larger lengths are fixed from 1,600 bridges
per length, seed $483+i$, four extents, curvature 0.4, slope decrease
0.08 and one extra eighth.

The guard suppresses a favorable update after initialization unless
the previous tighter weights have $(\sum w)^2/\sum w^2\ge10$.
If no loose weight survives use zero as the mean. The grouped outputs
show the length bin's lower edge, node count, the five residual sums
and counts of four diagnostics. All except the edge are scaled by
$L/R$ per path. The final fractions are for no loose weight, no
tight weight, tight effective sample size below 20 and some endpoint
lowering. At 48 they are 0, 0.10332, 0.17950 and 0.23856. The guarded
score drops by 0.00301. The largest negative contributions to the
guarded residual occur on $[8,16)$ and $[16,48]$ with losses 0.05445
and 0.04422 respectively.

The experiment reuses proposals across many nodes and thresholds.
It controls neither the search mesh error nor rounding or sampling
errors in the two ratios. Even a proof at these four lengths would
leave the long-root comparison open.
