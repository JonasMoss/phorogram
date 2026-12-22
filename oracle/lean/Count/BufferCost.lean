module

public import Count.BufferBase

/-! Scaled costs with both endpoint heights in a narrow tube. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {T c x y ρ γ d : ℝ}

theorem flat_bin_cost (hT : 0 < T) (hn : (n:ℝ) = T^3) (hxy : x < y)
    (hρ : 0 < ρ) (hγ : 4*γ ≤ ρ^2)
    (hx : |empZ X T c x| ≤ γ) (hy : |empZ X T c y| ≤ γ)
    (hw : ρ/4 ≤ T*(y-x)) :
    (n:ℝ)*sampleLoss X x y ≤ ((T*(y-x))^2/12 + 4*ρ^2) * (T*(y-x)) := by
  have hz : empZ X T c y - empZ X T c x =
      T^2*(sampleMass X x y - (cdf y - cdf x)) := by
    rw [sampleMass_eq X hxy.le]
    unfold empZ
    ring
  rw [sampleLoss, scaled_binLoss hxy hT hn hz, hn, ← mul_pow]
  have hb : |empZ X T c y - empZ X T c x| ≤ 2*ρ*(T*(y-x)) := by
    refine (abs_sub _ _).trans ?_
    linarith only [hx,hy,hγ,mul_le_mul_of_nonneg_left hw hρ.le]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hsq
  have he : (empZ X T c y - empZ X T c x)^2 / (T*(y-x)) ≤ 4*ρ^2*(T*(y-x)) :=
    (div_le_iff₀ (by have := sub_pos.mpr hxy; positivity)).mpr (by linarith only [hsq])
  linarith only [he]

theorem flat_edge_cost (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (h0 : 0 ≤ x) (hxy : x < y) (h1 : y ≤ 1) (hρ : 0 < ρ) (hγ : 4*γ ≤ ρ^2)
    (hx : |empZ X T c x| ≤ γ) (hy : |empZ X T c y| ≤ γ)
    (hlo : ρ/2 ≤ T*cdf y - T*cdf x) (hhi : T*cdf y - T*cdf x ≤ 2*ρ) :
    (n:ℝ)*sampleLoss X x y ≤ 12*ρ^2*(T*cdf y - T*cdf x) := by
  obtain ⟨ha,hb⟩ := time_width hT h0 hxy.le h1
  have hw := mul_nonneg hT.le (sub_nonneg.mpr hxy.le)
  refine (flat_bin_cost hT hn hxy hρ hγ hx hy (by linarith)).trans ?_
  calc
    _ ≤ 6*ρ^2*(2*(T*cdf y - T*cdf x)) := by
      apply mul_le_mul _ (by linarith) hw (by positivity)
      linarith only [pow_le_pow_left₀ hw (show T*(y-x) ≤ 4*ρ by linarith) 2, sq_nonneg ρ]
    _ = _ := by ring

theorem flat_bridge_cost (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (h0 : 0 ≤ x) (hxy : x < y) (h1 : y ≤ 1) (hρ : 0 < ρ) (hγ : 4*γ ≤ ρ^2)
    (hx : |empZ X T c x| ≤ γ) (hy : |empZ X T c y| ≤ γ)
    (hd : 4*ρ ≤ d) (hlo : 2*d ≤ T*cdf y - T*cdf x) (hhi : T*cdf y - T*cdf x ≤ 3*d) :
    (n:ℝ)*sampleLoss X x y ≤ 24*d^3 := by
  obtain ⟨ha,hb⟩ := time_width hT h0 hxy.le h1
  have hw := mul_nonneg hT.le (sub_nonneg.mpr hxy.le)
  refine (flat_bin_cost hT hn hxy hρ hγ hx hy (by linarith)).trans ?_
  calc
    _ ≤ 4*d^2*(6*d) := by
      apply mul_le_mul _ (by linarith) hw (by positivity)
      linarith only [pow_le_pow_left₀ hw (show T*(y-x) ≤ 6*d by linarith) 2,
        pow_le_pow_left₀ (show 0 ≤ 4*ρ by positivity) hd 2, sq_nonneg ρ]
    _ = _ := by ring

end OracleCount
