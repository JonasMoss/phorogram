import Greedy.Many
import SharpRisk.GridRisk

/-!
# Sufficiency for the sharp affine histogram risk

The general comparison in Greedy.Many is specialized to the project's
grid loss, unrestricted oracle loss, sample law and sharp constant.
The representation and admissibility hypotheses are explicit.
For splitting with the true density they are removed in Greedy/PoolAny.lean (`greedy_starts`).
-/

open Filter MeasureTheory OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
  GreedyAffine GreedyGeometry GreedySufficiency GreedyEmpirical GreedyBridge
open scoped Topology
noncomputable section
namespace GreedyMany

def grid (b : ℝ) : Grid := fun _ G X => gridLoss (line b) X G

def coefficient (b : ℝ) : ℝ :=
  sharpC * ∫ x in (0:ℝ)..1, (line b x * b)^(2/3:ℝ)

variable {b : ℝ} {js : ℕ → List ℕ} {F : Trees} {L : Loss}

theorem affine_laws (hb : 0 ≤ b) (hb' : b ≤ 2) : Laws (line b) (grid b) (coefficient b) := by
  have hf := GreedyAffine.density hb hb'
  refine ⟨fun _ hn _ hG => ⟨h1_integrable_gridLoss hf hn hG,fun _ => gridLoss_nonneg _ _ _⟩,?_,?_⟩
  · have h := oracle_tendsto hf
    simp only [deriv_line,abs_of_nonneg hb] at h
    exact h
  · intro G hG
    have h := grid_sharp_risk hf (G := G) hG
    simp only [deriv_line,abs_of_nonneg hb] at h
    exact h

/-- If the menu omits 1 the site moment bounds are an extra hypothesis.
No bound on the number of starts is needed beyond the size condition. -/
theorem sharp_diverse (hb : 0 < b) (hb' : b ≤ 2)
    (hs : Small js) (hd : Diverse js)
    (ht : Known b js F)
    (hg : Grids (sampleLaw (line b)) F (scaled L) (scaledGrid (grid b)))
    (ha : Admissible (line b) L) :
    Conclusion (line b) L (coefficient b) := by
  have hf := GreedyAffine.density hb.le hb'
  have hp := sampleLaw_prob hf
  exact recovery hf (affine_laws hb.le hb') hs hd (ht.windows hb hb').regular hg ha

/-- For the known target, a menu containing 1 with diverging odd-part
count attains the sharp coefficient, subject to the indicated
realization of the greedy trees and finite path problems. -/
theorem sharp_with_one (hb : 0 < b) (hb' : b ≤ 2)
    (hs : Small js) (hd : Diverse js) (h1 : ∀ᶠ n in atTop, 1 ∈ js n)
    (ht : Known b js F) (hg : Representation b F L (grid b)) (ha : Admissible (line b) L) :
    Conclusion (line b) L (coefficient b) :=
  known hb hb' (affine_laws hb.le hb') hs hd h1 ht hg ha

/-- Example with any slowly growing number of positive odd starts. -/
theorem sharp_odds {K : ℕ → ℕ} (hb : 0 < b) (hb' : b ≤ 2)
    (hk : Tendsto K atTop atTop)
    (hs : Tendsto (fun n => (K n:ℝ) / GreedyLimits.scale n) atTop (𝓝 0))
    (ht : Known b (fun n => GreedyOdds.first (K n)) F)
    (hg : Representation b F L (grid b)) (ha : Admissible (line b) L) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, L n X ∂sampleLaw (line b) n)
      atTop (𝓝 (coefficient b)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, L n X - oracleLoss (line b) X
      ∂sampleLaw (line b) n) atTop (𝓝 0) := by
  obtain ⟨hsmall,hdiv,hone⟩ := GreedyOdds.menu hk hs
  exact sharp_with_one hb hb' hsmall hdiv hone ht hg ha

/-- The fitted-slope version still requires a large-window estimate
for the splitter and control of the rare small-slope event. -/
theorem sharp_clipped {P H : Estimator} (hb : 0 < b) (hb' : b ≤ 2)
    (hs : Small js) (hd : Diverse js) (h1 : ∀ᶠ n in atTop, 1 ∈ js n)
    (ht : TreeWindows (sampleLaw (line b)) js F)
    (hg : Representation b F (lossAt (line b) P) (grid b))
    (ha : Admissible (line b) (lossAt (line b) P))
    (hcmp : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw (line b) n,
      MemLp (P n X) 2 unitVol ∧ MemLp (H n X) 2 unitVol ∧
      sqDist (H n X) (clippedPilot n X) ≤ sqDist (P n X) (clippedPilot n X) ∧
      oracleLoss (line b) X ≤ sqDist (H n X) (line b))
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (lossAt (line b) H n) (sampleLaw (line b) n)) :
    Conclusion (line b) (lossAt (line b) H) (coefficient b) :=
  clipped hb hb' (affine_laws hb.le hb') hs hd h1 ht hg ha hcmp hm

end GreedyMany
