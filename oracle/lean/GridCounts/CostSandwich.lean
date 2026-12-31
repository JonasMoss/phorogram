module
public import GridCounts.CostWindow
import Mathlib.Tactic

/-! # Bounding the sample count between two priced counts

For oracle/notes/ratio-one-general.md, §5, Step 3b, (5.4).
Apply the same price comparison at h and at -h. Each estimate
holds for all choices of the three minimizers, including ties.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {M N g q : ℝ → ℝ} {x y z : ℕ → ℝ} {n j k m : ℕ}
  {l r a T G h β₀ H K u ω : ℝ}

theorem StepWindow.sandwich (hw : StepWindow n T G a l r β₀ H K u ω M N g q)
    (hn : 0 < n) (hL : 1 ≤ G/T) (hH : 0 ≤ H) (hK : 0 ≤ K) (hu : 0 ≤ u) (_ho : 0 ≤ ω)
    (hh : 0 < h) (hb : h ≤ β₀)
    (hx : BestPath (latticeSites a (1/G)) (histogramFee M g (samplePrice n T G 0)) x j)
    (hy : BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G h)) y k)
    (hz : BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G (-h))) z m)
    (hxl : x 0 = l) (hxr : x j = r) (hyl : y 0 = l) (hyr : y k = r)
    (hzl : z 0 = l) (hzr : z m = r) :
    let ε := H*K*stepRate (G/T) 1 u ω
    let p := (G/T)^(-(6:ℝ)/5)
    (k:ℝ) - 2*ε/(h*p) ≤ j ∧ (j:ℝ) ≤ m + 2*ε/(h*p) := by
  have hp : 0 < h*(G/T)^(-(6:ℝ)/5) :=
    mul_pos hh (rpow_pos_of_pos (zero_lt_one.trans_le hL) _)
  have h₀ : |(0:ℝ)| ≤ β₀ := by rw [abs_zero]; exact hh.le.trans hb
  have h₁ : |h| ≤ β₀ := by rw [abs_of_pos hh]; exact hb
  have h₂ : |-h| ≤ β₀ := by rw [abs_neg]; exact h₁
  have hgap {β : ℝ} {v : ℕ → ℝ} {i : ℕ} (hβ : |β| ≤ β₀)
      (hv : BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G β)) v i)
      (hvl : v 0 = l) (hvr : v i = r) :
      β*(G/T)^(-(6:ℝ)/5)*((i:ℝ)-j) ≤ 2*(H*K*stepRate (G/T) 1 u ω) := by
    have hc := step_price_compare hn hx hv hxl hxr hvl hvr
    rw [sub_zero] at hc
    have h₃ := mul_nonneg hH hK
    have ha := (hw h₀ hxl hxr (Or.inl hx)).2.trans
      (mul_le_mul_of_nonneg_left (stepRate_le hL hu) h₃)
    have hb' := (hw hβ hvl hvr (Or.inr hv)).2.trans
      (mul_le_mul_of_nonneg_left (stepRate_le hL hu) h₃)
    rw [two_mul]
    exact hc.trans ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add ha hb')))
  dsimp only
  constructor
  · rw [sub_le_comm,le_div_iff₀' hp]
    exact hgap h₁ hy hyl hyr
  · rw [← sub_le_iff_le_add',le_div_iff₀' hp]
    linarith only [hgap h₂ hz hzl hzr]

private theorem step_scaled_error {L : ℝ} (hL : 0 < L) (h ε : ℝ) :
    L^(-(1:ℝ)/5)*(2*ε/(h*L^(-(6:ℝ)/5))) = 2*L*ε/h := by
  rw [← mul_div_assoc,div_mul_eq_div_div,div_right_comm]
  rw [← div_mul_eq_mul_div,← Real.rpow_sub hL,show -(1:ℝ)/5- -(6:ℝ)/5 = 1 by norm_num,
    Real.rpow_one]
  ring

theorem StepWindow.sandwich_scaled (hw : StepWindow n T G a l r β₀ H K u ω M N g q)
    (hn : 0 < n) (hL : 1 ≤ G/T) (hH : 0 ≤ H) (hK : 0 ≤ K) (hu : 0 ≤ u) (ho : 0 ≤ ω)
    (hh : 0 < h) (hb : h ≤ β₀)
    (hx : BestPath (latticeSites a (1/G)) (histogramFee M g (samplePrice n T G 0)) x j)
    (hy : BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G h)) y k)
    (hz : BestPath (latticeSites a (1/G)) (histogramFee N q (samplePrice n T G (-h))) z m)
    (hxl : x 0 = l) (hxr : x j = r) (hyl : y 0 = l) (hyr : y k = r)
    (hzl : z 0 = l) (hzr : z m = r) :
    let ε := H*K*stepRate (G/T) 1 u ω
    let d := (G/T)^(-(1:ℝ)/5)
    d*k - 2*(G/T)*ε/h ≤ d*j ∧ d*j ≤ d*m + 2*(G/T)*ε/h := by
  obtain ⟨h₁,h₂⟩ := hw.sandwich hn hL hH hK hu ho hh hb hx hy hz hxl hxr hyl hyr hzl hzr
  have hL' := zero_lt_one.trans_le hL
  have hd := (rpow_pos_of_pos hL' (-(1:ℝ)/5)).le
  have hl := mul_le_mul_of_nonneg_left h₁ hd
  have hr := mul_le_mul_of_nonneg_left h₂ hd
  rw [mul_sub,step_scaled_error hL'] at hl
  rw [mul_add,step_scaled_error hL'] at hr
  exact ⟨hl,hr⟩

end OracleCount.GridCone
