module

public import LineUpper.Compare
public import LineUpper.Transport

/-! The transported sample is a rescaled copy of the sample on the line over one interval. -/

open MeasureTheory Set Filter
open scoped Classical Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount
variable {f φ γ : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {u v W : ℝ}

/-- The transported sample is a rescaled copy over the window. -/
theorem transport_copy (hf : SquareDensity f) (hc : Continuous f) (hD : Dens φ γ) (hW : 0 < W)
    (huv : u < v) (hpos : ∀ x ∈ Icc u v, 0 < f x) (ht : 1/2+(v-u)/W < 1)
    (hφ : ∀ x ∈ Icc u v, φ (1/2+(x-u)/W) = W*f x) (hp : ∀ y ∈ Ioo (0:ℝ) 1, 0 < φ y)
    (hm : prim φ (1/2) = ∫ x in Iic u, f x) {M : ℝ → ℝ} (hM : ∀ x, M x ∈ Icc (0:ℝ) 1)
    (hMe : ∀ x, prim φ (M x) = lineCDF f x) (X : Fin n → ℝ) :
    Copy f φ X (fun i => M (X i)) (u-W/2) W (1/2) (1/2+(v-u)/W) := by
  have hmem (y : ℝ) (hy : y ∈ Icc (1/2) (1/2+(v-u)/W)) : u-W/2+W*y ∈ Icc u v := by
    have h1 : W*y ≤ W*(1/2+(v-u)/W) := by gcongr; exact hy.2
    have h2 : W*(1/2+(v-u)/W) = W/2+(v-u) := by field_simp
    have h3 : W*(1/2) ≤ W*y := by gcongr; exact hy.1
    exact ⟨by linarith, by linarith⟩
  have hdens (y : ℝ) (hy : y ∈ Icc (1/2) (1/2+(v-u)/W)) : φ y = W*f (u-W/2+W*y) := by
    rw [← hφ _ (hmem y hy)]; congr 1; field_simp; ring
  have hcdf (y : ℝ) (hy : y ∈ Icc (1/2) (1/2+(v-u)/W)) : prim φ y = lineCDF f (u-W/2+W*y) := by
    have h1 := prim_sub hD.cont (1/2) y
    have h2 := intervalIntegral.smul_integral_comp_add_mul (a := 1/2) (b := y) f W (u-W/2)
    have h3 := lineCDF_sub hf u (u-W/2+W*y)
    rw [show u-W/2+W*(1/2) = u by ring, smul_eq_mul] at h2
    have h4 : (∫ x in (1/2:ℝ)..y, φ x) = W*∫ x in (1/2:ℝ)..y, f (u-W/2+W*x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hy.1] at hx
      exact hdens x ⟨hx.1, hx.2.trans hy.2⟩
    have h5 : lineCDF f u = ∫ x in Iic u, f x := rfl
    linarith
  have hst := hD.prim_strict hp
  have hlt (y : ℝ) (hy : y ∈ Icc (1/2) (1/2+(v-u)/W)) (x : ℝ) : M x < y ↔ x < u-W/2+W*y := by
    rw [← hst.lt_iff_lt (hM x) ⟨by linarith [hy.1], by linarith [hy.2]⟩, hMe, hcdf y hy]
    refine ⟨fun h => not_le.mp fun h' => h.not_ge (lineCDF_mono hf h'), fun h =>
      lineCDF_lt hf hc h (.inr (hpos _ (hmem y hy)))⟩
  refine ⟨hW, by norm_num, ht, hdens, fun l r hl hlr hr => ?_⟩
  have h1 := hlt l ⟨hl, hlr.trans hr⟩
  have h2 := hlt r ⟨hl.trans hlr, hr⟩
  rw [sampleMass_card, sampleMass_card]
  congr 2
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  rw [mem_Ico, mem_Ico, h2, ← not_lt, h1, not_lt]

end OracleCount
