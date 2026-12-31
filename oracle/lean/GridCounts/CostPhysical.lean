module
public import GridCounts.CostBoth
public import GridCounts.CostScale
public import GridCounts.ConeSamplePrice
public import GridCounts.ConeLattice
import Mathlib.Tactic

/-! # The cost comparison on a physical grid

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1).
The price is in integrated loss units. The common offset and the
bound are in units of n times integrated loss.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {M N g q : ℝ → ℝ} {x : ℕ → ℝ} {n k : ℕ}
  {l r a T G β D ρ ω : ℝ}

def stepOffset (M N g q : ℝ → ℝ) (T l r : ℝ) : ℝ :=
  costOffset (stepMass T l N) (stepTarget T l q) 0 (T*(r-l)) -
    costOffset (stepMass T l M) (stepTarget T l g) 0 (T*(r-l))

theorem BestPath.step_mesh {F : ℝ → ℝ → ℝ}
    (hx : BestPath (latticeSites a (1/G)) F x k)
    (ht : 0 < T) (hG : 0 < G) (l : ℝ) (i : ℕ) (hi : i < k) :
    1/(G/T) ≤ T*(x (i+1)-l) - T*(x i-l) := by
  have hs := lattice_sep a (show 0 < 1/G by positivity) _ (hx.mem i hi.le)
    _ (hx.mem _ hi) (hx.inc i hi)
  rw [div_div_eq_mul_div,one_mul,← mul_sub,sub_sub_sub_cancel_right,← mul_one_div]
  exact mul_le_mul_of_nonneg_left hs ht.le

theorem step_physical (hx : BestPath (latticeSites a (1/G)) (histogramFee M g 0) x k ∨
      BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G β)) x k)
    (hg : BoundedSlope l r D g) (hq : BoundedSlope l r D q)
    (hw : BoundedSlope l r ω (g-q))
    (hm : MassClose 0 (T*(r-l)) ρ (stepMass T l M) (stepMass T l N)) (hr : 0 ≤ ρ)
    (ha : x 0 = l) (hb : x k = r) (ht : 0 < T) (hc : T^3 = (n:ℝ)) (hG : 0 < G) :
    |(n:ℝ)*(pathCost (histogramFee N q 0) x 0 k - pathCost (histogramFee M g 0) x 0 k) -
      stepOffset M N g q T l r| ≤
        stepError D (T*(r-l)) (β*(G/T)^(-(6:ℝ)/5)) (G/T) ρ ω k := by
  let y := fun i => T*(x i-l)
  let S := (fun z => l+z/T) ⁻¹' latticeSites a (1/G)
  have hmesh : ∀ i < k, 1/(G/T) ≤ y (i+1)-y i :=
    hx.elim (fun h => h.step_mesh ht hG l) (fun h => h.step_mesh ht hG l)
  have hy : BestPath S (histogramFee (stepMass T l M) (stepTarget T l g) 0) y k ∨
      BestPath S (histogramFee (stepMass T l N) (stepTarget T l q)
        (β*(G/T)^(-(6:ℝ)/5))) y k := by
    rcases hx with h|h
    · left
      simpa only [mul_zero] using h.step_scale l ht
    · right
      have hp : T^3 * samplePrice n T G β = β*(G/T)^(-(6:ℝ)/5) := by
        rw [samplePrice,← hc,mul_div_cancel₀ _ (by positivity : T^3 ≠ 0)]
      simpa only [hp] using h.step_scale l ht
  have he := step_cost_both hy (hg.step_target ht) (hq.step_target ht) (hw.step_sub ht)
    hm hr (by simp [y,ha]) (by simp [y,hb]) (by positivity) hmesh
  have e₁ := step_path_cost M g 0 l ht x k
  have e₂ := step_path_cost N q 0 l ht x k
  rw [mul_zero,hc] at e₁ e₂
  unfold y at he
  rw [e₁,e₂,← mul_sub,sub_zero] at he
  exact he

end OracleCount.GridCone
