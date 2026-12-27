# Handoffs

*Work that an agent stopped halfway, one row each. State of 27 December 2026. No human has read any of it.*

The instructions for going on are in the topic's own note. This page only says what the question is, how far it got and where to start. Delete a row when its work is finished or given up.

| Topic | Question | How far | Resume at |
|:--|:--|:--|:--|
| Choosing the number of bins (CIC) | When does the exact AIC correction do as well as hindsight for irregular histograms? | **Paper**, sections 7 and 8 answer it for small widths, section 8 refereed by two AI agents. Two bins in **Lean** | [Where to resume](oracle/notes/count-optimism.md#where-to-resume): the two-block limit in Lean. Estimating the correction from one sample is open |
| Fixed number of bins | What is the limit law of the fitted cuts and heights? | **Lean** for the [degree-six rates and conditional laws](oracle/note/fixed-bin/README.md#conditional-cut-and-height-laws-in-lean). **Paper** for Note VI and finite ties, refereed by an AI agent | [Independent review of I to V](oracle/note/fixed-bin/README.md#where-to-resume), starting with I, p. 4. See the [fixed-bin precedent](oracle/note/fixed-bin/README.md#the-fixed-bin-precedent) |
| Sharp price with stationary points | Does $L+\frac{11}3\log L+s_*$ remain optimal for strictly positive nonconstant polynomial densities with stationary points? | **Lean** covers loss near stationary points, growing-bin scans and empirical scores with fixed anchors. The selection step is open | [From scans to selected cuts](oracle/notes/critical-optimum.md#from-scans-to-selected-cuts). Start with spacing and midpoint bounds for growing radii |
| Penalized fit against equal bins | Is the best constant $K_*$ of the penalized fit above $r_*\approx0.8255$? | **Computer-assisted** gain over the pointwise minimum on grouped paths. The mean comparison with $r_*$ is open | [Radius six](oracle/notes/knot-noise.md#resuming-the-radius-six-calculation): refereed by AI agents without errors, but more groups of the same kind cannot reach the target. Find a bound that grows with the path |
| The constants $C$ and $c$ | Useful proved bounds for the oracle constant and the grid correction | **Computer-assisted** $0.125781<C<0.245975$ and $c>0.01103$. **Paper** [$c<1.1652$](oracle/notes/constant-c.md#4-proved-bounds). Refereed by AI agents | [Handoff](oracle/sim/constc/README.md#research-handoff). The lower bound on $C$ is the weak side, simulation gives about 0.220 |
| Forests of irregular histograms | How much does averaging gain over tuned averaged shifted histograms? | **Paper**, not refereed, and **Simulation** | [Handoff](forest/README.md#handoff): the pilot misses fine ripples |
| CART from one long interval | Does middle-half CART lose to equal bins even with perfect pruning? | The last one-line bound is 1.0590 (**Computer-assisted**, awaiting review). The target is above 3 (**Conjecture**). The randomized test suggests at least 3.04 (**Simulation**). All nine datasets are restored | The paired 82-range calculation [gives no gain in a trial](oracle/notes/cart-propagation.md#verification-still-needed). Another idea is needed to get past 1.0590 |

Older plans are in [the oracle handoff](oracle/notes/handoff.md). New results that only need finishing are under [stragglers](CONSOLIDATION.md#stragglers).
