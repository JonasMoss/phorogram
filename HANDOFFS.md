# Handoffs

*Work that an agent stopped halfway, one row each. State of 27 December 2026. No human has read any of it.*

The instructions for going on are in the topic's own note. This page only says what the question is, how far it got and where to start. Delete a row when its work is finished or given up.

| Topic | Question | How far | Resume at |
|:--|:--|:--|:--|
| Choosing the number of bins (CIC) | When does the exact AIC correction do as well as hindsight for irregular histograms? | **Paper**, sections 7 and 8 answer it for small widths, section 8 refereed by two AI agents. Two bins in **Lean** | [Where to resume](oracle/notes/count-optimism.md#where-to-resume): the two-block limit in Lean. Estimating the correction from one sample is open |
| Fixed number of bins | What is the limit law of the fitted cuts and heights? | **Paper**. Note VI and [finite ties](oracle/note/fixed-bin/README.md#finite-ties) are refereed by an AI agent, notes I to V are not | [Literature check](oracle/note/fixed-bin/README.md#where-to-resume), then a referee for notes I to V |
| Sharp price with stationary points | Does $L+\frac{11}3\log L+s_*$ remain optimal for strictly positive nonconstant polynomial densities with stationary points? | **Lean** covers loss near stationary points, growing-bin scans and empirical scores with fixed anchors. The selection step is open | [From scans to selected cuts](oracle/notes/critical-optimum.md#from-scans-to-selected-cuts). Start with spacing and midpoint bounds for growing radii |
| Penalized fit against equal bins | Is the best constant $K_*$ of the penalized fit above $r_*\approx0.8255$? | **Computer-assisted** gain over the pointwise minimum on grouped paths. The mean comparison with $r_*$ is open | [Radius six](oracle/notes/knot-noise.md#resuming-the-radius-six-calculation): refereed by AI agents without errors, but more groups of the same kind cannot reach the target. Find a bound that grows with the path |
| The constants $C$ and $c$ | Useful proved bounds for the oracle constant and the grid correction | **Computer-assisted** $0.125781<C<0.245975$ and $c>0.01103$. **Paper** [$c<1.1652$](oracle/notes/constant-c.md#4-proved-bounds) | A different agent must [referee section 3e and the calculation](oracle/notes/brownian-constant.md#independent-review-of-section-3e). AI review stops at section 3d |
| Forests of irregular histograms | How much does averaging gain over tuned averaged shifted histograms? | **Paper**, not refereed, and **Simulation** | [Handoff](forest/README.md#handoff): the pilot misses fine ripples |
| CART from one long interval | Does middle-half CART lose to equal bins even with perfect pruning? | [Continuous ancestor test](oracle/notes/cart-ancestry.md#tests-of-the-bridge-bounds) gives 3.06258 at 99.9% confidence (**Simulation**). [Bridge comparison](oracle/notes/cart-ancestry.md#a-one-sided-comparison-with-continuous-cuts) on paper with Lean checks | Prove the [cell transition average](oracle/notes/cart-ancestry.md#integrating-out-unexposed-cells) exceeds −0.00916961, accounting for [adverse shapes](oracle/notes/cart-ancestry.md#why-a-bound-for-every-set-of-vertices-fails), or prove the direct mean exceeds 3.00751 without sampling |

Older plans are in [the oracle handoff](oracle/notes/handoff.md). New results that only need finishing are under [stragglers](CONSOLIDATION.md#stragglers).
