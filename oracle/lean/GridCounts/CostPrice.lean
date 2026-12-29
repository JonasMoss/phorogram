module
public import GridCounts.CostControl
public import GridCounts.CostAbsorb
import Mathlib.Tactic

/-! # Recovering a count comparison by changing the price

For oracle/notes/ratio-one-general.md, §5, (5.1) and (5.4).
Compare optima on the two different paths. Taking a price gap of
one controls the normalized Gaussian count by a sample count.
-/

open Real Set MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {M N g q : ℝ → ℝ} {x y : ℕ → ℝ} {n j k : ℕ}
  {l r a T G α β β₀ H u ω : ℝ}

theorem step_priced_loss (hn : 0 < n) (T G β : ℝ) (M g : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :
    (n:ℝ)*pathCost (histogramFee M g (samplePrice n T G β)) x 0 j =
      (n:ℝ)*pathCost (histogramFee M g 0) x 0 j + j*β*(G/T)^(-(6:ℝ)/5) := by
  rw [histogram_path_price,samplePrice,mul_add]
  have : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem step_price_compare (hn : 0 < n)
    (hx : BestPath (latticeSites a (1/G)) (histogramFee M g (samplePrice n T G α)) x j)
    (hy : BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G β)) y k)
    (hxl : x 0 = l) (hxr : x j = r) (hyl : y 0 = l) (hyr : y k = r) :
    (β-α)*(G/T)^(-(6:ℝ)/5)*((k:ℝ)-j) ≤
      stepGap n T l r M N g q x j - stepGap n T l r M N g q y k := by
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (hx.best y k (hyl.trans hxl.symm)
    (hyr.trans hxr.symm) hy.mem hy.inc) hn'
  have h₂ := mul_le_mul_of_nonneg_left (hy.best x j (hxl.trans hyl.symm)
    (hxr.trans hyr.symm) hx.mem hx.inc) hn'
  rw [step_priced_loss hn,step_priced_loss hn] at h₁ h₂
  unfold stepGap
  linarith only [h₁,h₂]

theorem StepControl.count (h : StepControl n T G l r (β₀+1) H u ω M N g q)
    (hn : 0 < n) (hL : 1 ≤ G/T) (hH : 0 ≤ H) (hu : 0 ≤ u) (ho : 0 ≤ ω)
    (hsmall : H*(G/T)*stepRate (G/T) 1 u ω ≤ 1/2) (hb : |β| ≤ β₀)
    (hx : BestPath (latticeSites a (1/G)) (histogramFee M g (samplePrice n T G (β-1))) x j)
    (hy : BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G β)) y k)
    (hxl : x 0 = l) (hxr : x j = r) (hyl : y 0 = l) (hyr : y k = r) :
    stepCount (G/T) k ≤ 3*stepCount (G/T) j := by
  have hl := zero_lt_one.trans_le hL
  have hα : |β-1| ≤ β₀+1 := (abs_sub _ _).trans (by rw [abs_one]; gcongr)
  have hβ : |β| ≤ β₀+1 := hb.trans (le_add_of_nonneg_right zero_le_one)
  have hu' := stepRate_nonneg (β := 1) hL hu ho
  refine step_absorb hl hH hu' hsmall ?_
  have hc := step_price_compare hn hx hy hxl hxr hyl hyr
  rw [sub_sub_cancel,one_mul] at hc
  refine hc.trans ((sub_le_iff_le_add.mpr ?_))
  have hx' := (le_abs_self _).trans (h hα hxl hxr (Or.inl hx))
  have hy' := (neg_le_abs _).trans (h hβ hyl hyr (Or.inr hy))
  have h₁ := hx'.trans (mul_le_mul_of_nonneg_left (stepRate_le hL hu)
    (mul_nonneg hH (zero_le_one.trans (step_count_bound hl j).1)))
  have h₂ := hy'.trans (mul_le_mul_of_nonneg_left (stepRate_le hL hu)
    (mul_nonneg hH (zero_le_one.trans (step_count_bound hl k).1)))
  linarith only [h₁,h₂]

end OracleCount.GridCone
