module

public import Count.UniformTime
public import Count.Grid

/-! Geometry of the rescaled probability coordinate. The path at a physical
knot is evaluated using strictly earlier observations. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

def empZ {n : ℕ} (X : Fin n → ℝ) (T c x : ℝ) :=
  T^2 * (leftCDF X x - cdf x) - c

theorem time_width {T x y : ℝ} (hT : 0 < T) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    T*(y-x)/2 ≤ T*cdf y - T*cdf x ∧ T*cdf y - T*cdf x ≤ 2*T*(y-x) := by
  have h₁ : (y-x)/2 ≤ cdf y - cdf x := by
    unfold cdf
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx (hx.trans hxy))]
  have h₂ : cdf y - cdf x ≤ 2*(y-x) := by
    unfold cdf
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 3-(x+y) by linarith)]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hT.le,
    mul_le_mul_of_nonneg_left h₂ hT.le]

theorem time_surj {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (ht' : t ≤ T) :
    ∃ x ∈ Icc (0:ℝ) 1, T*cdf x = t := by
  rcases ht.eq_or_lt with he|he
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp [cdf,← he]⟩
  have hi : t/T ∈ cdf '' Ioc (0:ℝ) 1 := by
    rw [cdf_image_Ioc]
    exact ⟨div_pos he hT,(div_le_one hT).mpr ht'⟩
  obtain ⟨x,hx,h⟩ := hi
  exact ⟨x,Ioc_subset_Icc_self hx,by rw [h]; field_simp⟩

theorem time_grid {G : ℕ} {T t : ℝ} (hG : 0 < G) (hT : 0 < T) (ht : 0 ≤ t) (ht' : t ≤ T) :
    ∃ x ∈ Icc (0:ℝ) 1, OnGrid G x ∧ T*cdf x ≤ t ∧ t - 2*T/(G:ℝ) ≤ T*cdf x := by
  obtain ⟨y,hy,rfl⟩ := time_surj hT ht ht'
  let k := ⌊y*G⌋₊
  have hg : (0:ℝ) < G := by positivity
  have hx : (k:ℝ)/G ≤ y := (div_le_iff₀ hg).mpr (Nat.floor_le (mul_nonneg hy.1 hg.le))
  have hk : k ≤ G := by
    exact_mod_cast (div_le_one hg).mp (hx.trans hy.2)
  have h0 : (0:ℝ) ≤ k/G := by positivity
  have hlt : y - k/G ≤ 1/(G:ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hg]
    linarith only [show y*G < (k:ℝ)+1 from Nat.lt_floor_add_one _]
  refine ⟨_,⟨h0,hx.trans hy.2⟩,⟨k,hk,rfl⟩,?_,?_⟩
  · exact mul_le_mul_of_nonneg_left
      (strictMonoOn_cdf.monotoneOn ⟨h0,hx.trans hy.2⟩ hy hx) hT.le
  · have hh := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 2*T by positivity)
    rw [← mul_div_assoc, mul_one] at hh
    linarith only [(time_width hT h0 hx hy.2).2, hh]

end OracleCount
