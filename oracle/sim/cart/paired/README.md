# CART from one long root

**Conjecture.** Can a pruning oracle undo the loss from estimating split locations? See [research status](../../../notes/cart-status.md) for the benchmark and the last recorded lower bound. No human review of the recovery is recorded.

## Handoff

The [recovery guide](../recovery/README.md) covers the reconstructed sources, missing inputs and verification commands. The last pushed checkpoint was `da89981` on `work`. [Local commit subjects](commits.tsv) are search keys for another checkout. The branch reached `419bae6` (peak witnesses), `01ad4a5` (four conditional subtrees), then `d530ec2` (one long root). If those objects survive, preserve that checkout on a separate branch before reconciling its files. The historical run of `propagate_long.py` reported minima of 973821, 1034388 and 1059033 millionths. The final number includes the raw 0.259 offset. Ten Python tests and the Lean axiom audit passed there. Recheck the recovered sources independently.

**Next step.** Port the paired lines into the 82-range calculation. Use the same signed noise interval for the two children, minimize after adding both costs, and test both orientations. Assign states using the actual exterior split before using any test of the negative peak. Verify that weakening either line never raises its value. Then try the location adjustment with frozen child values before propagating it. Keep the finite 0.67 stopping rule out of the unrestricted recursion.

## Paired pilot

**Simulation.** This is an exploratory numerical recursion with floating-point quadrature and a simpler large-node payment. It uses no random draws. It does not update the full-pruning bound. From this directory run Node.js 18 or later.

~~~sh
node paired.js --caps-only
node paired.js
~~~

Minimum of 3.63 times the unshifted cost divided by the upper cell endpoint, over cells starting in $[24,96)$.

| Cells per unit | One endpoint | Both endpoints | Relative increase |
|---:|---:|---:|---:|
| 16 | 0.7507747 | 0.8262121 | 10.05% |
| 24 | 0.7903892 | 0.8663750 | 9.61% |

For a child of fraction $p$ and parent signed winning noise $z$, removing the child chord transports the remote slope $H$ to $\sqrt p H-\sqrt{1-p}\,z/2$. On a noise interval use its lower endpoint for the remote slope and its upper endpoint for the new cut. The new cut covers the first quarter for $p\ge1/3$. A missing constraint has slope $+\infty$.

## Location check

**Simulation.** For lengths 2 to 6 test the event that the signed winner has left fraction in $[1/4,5/16]$ and $|z|\le1/4$. Write $A=\ell^{3/2}/4$, $h=2\sqrt{p(1-p)}$ and $Y$ for twice the chord residual divided by $\sqrt\ell$ in duration-four time. The signed maximum is at most $c=A\sqrt{55}/8+1/4$. Thus $Y\le ch-Ah^2\le0.411$ throughout the search, and somewhere on $[1,1.25]$ it reaches at least $-\sqrt{55}/32>-0.232$.

Under the upper-constraint comparison, first impose the global cap. The remaining exceedance test is increasing. Compare with the free bridge weighted by $(H-Y(1))_+$, using reflection on the two search pieces of durations 0.25 and 1.75. For $H=-1$ the ratio gives an estimated upper limit below 0.008. The directed exponential arithmetic is only part of the calculation. Review the quadrature, truncation, conditioning and the $10^{-8}$ allowance before using the result as a bound.

Add a temporary 1/16 to the cost on that event and subtract 1/16 times its probability bound after taking expectations. At fixed child values this improved 141 of 320 and 215 of 480 tested states, respectively. The run above checks those counts separately from the long-root minima.
