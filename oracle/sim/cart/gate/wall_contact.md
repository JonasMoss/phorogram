# A missed discard and a check on contact probabilities

Run `OPENBLAS_NUM_THREADS=1 python3 -B wall_contact.py` here with NumPy.
The script uses the four [exported examples](wall_states.md). Both checks
are floating-point diagnostics. Neither estimates the frequency of these
states on the original tree.

## A change between mesh sites

On path 1346 take the positive signed cut at $3\ell/8$ with height
$m=0.07$. This is below the inherited height cap there (about 0.075059).
Its right child has length 0.68603515625, above the forced cutoff. Write
$A,B,E$ for the departing left wall, retained right wall and extra wall,
and $C$ for the new ceiling. The [three-wall test](../../../notes/cart-walls.md#1-keep-two-endpoint-constraints-and-one-other-constraint)
finds only $E$ necessary beyond $B,C$ on the 8- and 16-cell grids. At 32
cells the following strict tests force a discard, also in continuous time.

| $x/\ell$ | $A$ | $B$ | $E$ | $C$ |
|---|---:|---:|---:|---:|
| 23/32 | −0.088929 | −0.034117 | −0.054128 | −0.088806 |
| 28/32 | absent | −0.021236 | −0.027700 | absent |

The first witness needs $A$, whose domain ends at $421/512$ in physical
units, just short of $3\ell/4$. The second needs $E$. At a fixed candidate
site in the search, $A<C$ precisely when
$m>(A+x(\ell-x)/2)/\sqrt{x(\ell-x)/\ell}$. Thus a quadrature split at
every sampled change of dominance can still miss a change between sites.
This example concerns the decision given the cut and height. It assigns no
probability to that exact cut.

## Monitoring the sign without integrating over the winner

Let $U$ be the inherited envelope and $C_0=-x(\ell-x)/2$ on the middle
half, infinite elsewhere. The conditional probability of a positive signed
maximum is $1-T(U\wedge C_0)/T(U)$, where $T$ denotes passage mass.
The two columns of each pair below use different monitoring rules.

| Path | Grid 16 | Polygon 16 | Grid 64 | Polygon 64 |
|---|---:|---:|---:|---:|
| 4 | 0.341870 | 0.318042 | 0.323984 | 0.318964 |
| 29 | 0.033380 | 0.026674 | 0.029204 | 0.026675 |
| 69 | 0.178095 | 0.156299 | 0.159296 | 0.156508 |
| 1346 | 0.095371 | 0.077756 | 0.082153 | 0.078108 |

* **Grid.** Use an ordinary Gaussian bridge and test only interior sites
  of the uniform grid. $T$ is a probability.
* **Polygon.** Insert all domain edges in both integrals, then subdivide
  each piece into the nearest positive number of steps of nominal length
  $\ell/n$. For each integral interpolate its envelope between knots,
  taking one-sided limits at jumps. Impose the tighter value at a jump
  itself. This approximates each envelope separately near intersections.

For the polygon use [contact masses](../../../notes/cart-contact.md#3-deriving-the-entrance-weight)
at both ends. Restore the CSV contacts by subtracting each designated
wall's value at its own pin (roundoff below $10^{-12}$). A bridge pinned
exactly on a smooth wall has zero ordinary continuous survival probability.
For a linear segment of duration $h$ and positive endpoint gaps $a,b$,
multiply the free Gaussian transition density by $1-\exp(-2ab/h)$.
Divide by the two outer gaps before sending them to zero. This gives
factors $2b/h$ on the first segment and $2a/h$ on the last. The script
divides both masses by the free end-to-end density, which cancels in the
ratio. As checks, a flat zero ceiling gives $1/n$ on the grid by cyclic
exchangeability of bridge increments and $2/\ell$ for the normalized
contact mass by reflection.

The ordinate integrals use Gauss–Legendre quadrature from $-4.5\sqrt\ell$
to the cap. At 64 nominal cells the probabilities agreed to nine decimal
places at orders 256 and 384. This checks sensitivity to quadrature order.
The change in monitoring also changes the conditioned law. The table
gives no enclosure for the curved walls or the two-cut score.
