# The menu computed from the sample: statements and lemma plan

Status: all statements below are proved, without sorry and with the three standard axioms only.

Task C of `notes/next-plan.md`. Paper proof: `notes/score-knots.md`, sections 3 and 4 (Theorem 5,
Corollary 8, Lemma 10), and the referee report `reviews/score-knots-referee-b.md`.

## Statements

The pilot is `cvSpline n (s n) X`. The placement computed from a function u is

```lean
def weight (u : ℝ → ℝ) (x : ℝ) : ℝ := (max (u x) 0)^(1/3:ℝ) * |deriv u x|^(2/3:ℝ)
def mixOf (u : ℝ → ℝ) (η x : ℝ) : ℝ := if ∫ x in (0:ℝ)..1, weight u x = 0 then 1
  else (1-η) * (weight u x / ∫ x in (0:ℝ)..1, weight u x) + η
```

It is a `Placement` with lower bound η for every sample, so `placed (mixOf (ĝ X) η) G` is the set of
its G+1 quantiles, a mesh with 0 and 1. The case `= 0` is the constant pilot.

**Core.** One error for all placements near r, so the menu may depend on the sample in any way:

```lean
theorem menu_uniform (hD : Dens f g) (hr : Placement r c) (hc : 0 < c) (hl : 0 < l)
    (hG : Tendsto (fun n => (G n:ℝ) / cb n) atTop (𝓝 l)) (hε₀ : 0 < ε₀) :
    ∃ η > 0, ∀ᶠ n in atTop, ∃ E : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ E X) ∧
      Integrable E (iidLaw (densLaw f) n) ∧ ∫ X, E X ∂iidLaw (densLaw f) n ≤ ε₀ * cb n ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ s, Placement s c → l1 s r ≤ η →
        |n * knotLoss f X (placed s (G n)) - n * knotLoss f X (placed r (G n))| ≤ E X
theorem menu_crude : one U with E U² ≤ C cb n ^ 2 and, for all s,
    n * knotLoss f X (placed s (G n)) ≤ U X
```

Here `cb n` is n^(1/3), and n^(2/3) · loss = n · loss / cb n.

**Results.** `sample_menu`: the limit of n^(2/3) E knotLoss on the menu of the pilot is
`placedConst f (deriv f) (fun x => (1-η) * scoreDens f x + η) l`. `exists_menuRule`: a rule B
with `KnotFit (ĝ X) X (menu X) 0 (B n X)` and measurable loss. `menuRule_risk`: (i), every such rule
has the same limit. `sample_menu_order`:
(ii), with η = l^(-1/2) the excess is at most (K J^(3/2) + ε)/√l, and every fixed menu of at most
l n^(1/3) knots has excess at least (c J^(3/2) - ε)/√l. The density must not be uniform, as in
`menu_order`: otherwise the weight is zero and the limit of the placement does not exist.

Measurability. The i-th quantile is ≤ x iff ∫₀ˣ ρ̂ ≥ i/G, so it is measurable in X. The least loss
over the menu is a minimum over finitely many sets of index pairs (`Good`), and the first best set
is a measurable choice. No measurability is needed in the core, because E does not depend on s.

## Difference from the paper proof

The note compares with a Poisson process, proves a law of large numbers in the Gaussian model for
each phase, and joins matched pieces of blocks. Lean goes a shorter way.

* **No limit theorem for the maximum over phases.** The cost Λ of the best chain on an equally
  spaced window of m cells with n d ≥ 1 has variance at most C m + o(1), by the Efron–Stein
  inequality directly in the sample: an observation changes only its own bin of the best chain. So
  |Λ - E Λ| has mean O(√m), for every window. Only the means of different phases must be compared,
  and there `NearBlock.risk` gives the same limit for all phases at almost every x.
* **L¹ distance instead of (R1), (R2).** Block J = [J/N,(J+1)/N] with N = `blocks T n`. Let r_J be
  the mean of r on J and d_J = 1/(G r_J). Block J is good for s if ∫_J |s - r| ≤ θ/(2G). At most
  2ηG/θ blocks are not good, for every s. In a good block where r is nearly constant, the knots of s
  are within θ d_J of a lattice with spacing d_J, exactly, with no drift.
* **Bad blocks** use bins between the first knots after the points of an equal grid. Their lengths
  are in [g₀,5g₀] with g₀ = 1/(c G). Their cost has second moments that do not depend on r, and
  Cauchy–Schwarz bounds the sum over any few blocks.
* **Both halves at once.** Upper and lower bound compare n·knotLoss with ∑_J E Λ_J, for r as for s.

## Order of the constants

ε; K phases (window errors of size 2 d_J/K, sum of squares over the phases, mean ≤ C m/√K); θ = 1/K;
R with |{r ≥ R} ∪ {|f'| ≥ R}| small; T (the variance and the end errors are O(√T) per block);
ϑ (linearity of f in a block); η; n.

## Files

| File | Content |
|---|---|
| Stein, Resample | Efron–Stein inequality for a bounded function of n iid observations |
| Chain | the best chain as a finite set of disjoint steps; costs with an error at each end point |
| Spread | E|Λ - E Λ| ≤ C √m + small for an equally spaced window |
| Window | second moments of the largest count error between points within e of a given point |
| Lattice, Move | the knots of s in a good block; comparison with the nearest phase |
| Bins, Upper, Block, BlockMean | bounds for one block, for every s, and their means |
| Crude, Compare, Good | bad blocks and their number; both halves for one sample and all s |
| Phases, Sums, PhaseTotal, Total | the means of the phases agree on average over the blocks |
| Uniform, Near | `menu_crude`, `menu_uniform` |
| Random | `random_menu`: the limit for placements that depend on the sample |
| BestFit | measurable quantiles, `menu_fit`: the best fit on the menu is a measurable choice |
| Weight, Pilot | `weight`, `mixOf`, convergence of the placement, `sample_menu` |
| Rule | `MenuRule`, `exists_menuRule`, `menuRule_risk` |
| Main | `sample_menu_order` |
| Sharp | `sample_menu_sharp`, `exists_sharp_menu`, under `PhiLaw c` |

## State and next steps

* Finished. All files compile, no sorry, standard axioms only. No unfinished Lean code.
* `Sharp.lean` has `PhiLaw c` as a hypothesis. It is proved in Lean in
  `PhiFinite/LawFinal.lean`, which has `menu_sample_sharp` without hypotheses.
* The root file `SampleMenu.lean` needs `public import SampleMenu.Sharp`.
* Open: `menu_lower` with the same constant c for every finite set M. `PhiLaw` is only about equally
  spaced knots. Let φ_* be the least cost over all patterns (`notes/score-knots.md`, 2.2). It is
  enough that liminf √r (φ_*(r) - C) ≥ c. Whether φ_* = φ is open.
* Idea, not checked: the excess comes from the height between each kink and the best menu point near
  it. If only the two neighbours counted, a gap g would cost const g^(3/2), and equal gaps would be
  best by convexity. The points further away are the missing part.
* Not in Lean: a limit theorem for the risk of a density ρ that is not bounded below.
