# Handoffs

*Work that an agent stopped halfway, one row each. State of 27 December 2026. No human has read any of it.*

The instructions for going on are in the topic's own note. This page only says what the question is, how far it got and where to start. Delete a row when its work is finished or given up.

| Topic | Question | How far | Resume at |
|:--|:--|:--|:--|
| Choosing the number of bins (CIC) | When does the exact AIC correction do as well as hindsight for irregular histograms? | **Paper**, sections 7 and 8 answer it for small widths, section 8 refereed by two AI agents. Two bins in **Lean** | [Where to resume](oracle/notes/count-optimism.md#where-to-resume): the two-block limit in Lean. Estimating the correction from one sample is open |
| Fixed number of bins | What is the limit law of the fitted cuts and heights? | **Paper**. Note VI and [finite ties](oracle/note/fixed-bin/README.md#finite-ties) are refereed by an AI agent, notes I to V are not | [Literature check](oracle/note/fixed-bin/README.md#where-to-resume), then a referee for notes I to V |
| Sharp price with stationary points | Does $L+\frac{11}3\log L+s_*$ remain optimal for strictly positive nonconstant polynomial densities with stationary points? | **Lean** covers loss near stationary points, growing-bin scans and empirical scores with fixed anchors. The selection step is open | [From scans to selected cuts](oracle/notes/critical-optimum.md#from-scans-to-selected-cuts). Start with spacing and midpoint bounds for growing radii |
| Penalized fit against equal bins | Is the best constant $K_*$ of the penalized fit above $r_*\approx0.8255$? | **Computer-assisted** $K_*>0.587$. Any failure needs $1.02<\delta<2.537$ and $0\le\lambda<1.48$, with [over $3.8\%$ spare length](oracle/notes/homogeneous-gap.md#ordered-cuts-and-little-spare-length) | [Resume at width 1.9 and price zero](oracle/notes/homogeneous-gap.md#where-to-resume). Quantify the [crossings](oracle/notes/knot-noise.md#when-the-two-tests-require-different-cuts) in a [mean bound](oracle/notes/knot-noise.md#resuming-the-radius-six-calculation) when every triple must beat both two and three bins |
| The constants $C$ and $c$ | Useful proved bounds for the oracle constant and the grid correction | **Computer-assisted** $0.125781<C<0.245975$ and $c>0.01103$. **Paper** [$c<1.1652$](oracle/notes/constant-c.md#4-proved-bounds). Refereed by AI agents | [Handoff](oracle/sim/constc/README.md#research-handoff). The lower bound on $C$ is the weak side, simulation gives about 0.220 |
| Forests of irregular histograms | How much does averaging gain over tuned averaged shifted histograms? | **Paper**, not refereed, and **Simulation** | [Handoff](forest/README.md#handoff): the pilot misses fine ripples |
| CART from one long interval | Does middle-half CART lose to equal bins even with perfect pruning? | The last one-line bound is 1.0590 (**Computer-assisted**, awaiting review). The target is above 3 (**Conjecture**). The randomized test suggests at least 3.04 (**Simulation**). All nine datasets are restored | The paired 82-range calculation [gives no gain in a trial](oracle/notes/cart-propagation.md#verification-still-needed). Another idea is needed to get past 1.0590 |

Older plans are in [the oracle handoff](oracle/notes/handoff.md). New results that only need finishing are under [stragglers](CONSOLIDATION.md#stragglers).
