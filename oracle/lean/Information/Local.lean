module

public import Information.Cells
public import Information.Truncate
public import Information.Classical

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
namespace OracleCount.Information
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {l r M b : ℝ} {n : ℕ}

theorem ext_mass (hf : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) :
    prim (ext f) r - prim (ext f) l = ∫ x in l..r, f x := by
  rw [prim_sub hf.dens.cont]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hlr.le]
  exact fun x hx => ext_eq ⟨hl.trans hx.1,hx.2.trans hr⟩

theorem normalized_bin (hf : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (n : ℕ) (M : ℝ) :
    let m := widthScale n
    let h := r-l
    let p := ∫ x in l..r, f x
    binMean f n M l r = ∫ X, min (m^2 * (SharpRisk.bias (ext f) l r / h) +
      (m * (sampleMass X l r - p) / h)^2) M ∂sampleLaw f n := by
  intro m h p
  rw [binMean, ← integral_div]
  apply integral_congr_ae
  filter_upwards with X
  have hh := sub_pos.mpr hlr
  have he : binLossOf f X l r = binLossOf (ext f) X l r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hlr.le]
    intro x hx
    dsimp only
    rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1, hx.2.trans hr⟩)]
  rw [he, binLossOf_bias hf.dens.cont _ hlr, massErr, ext_mass hf hl hlr hr,
    div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hh.le)]
  congr 1
  · unfold m h p; field_simp
  · field_simp

/-- Under half an expected observation, even count zero is at least p from the mean. -/
theorem tiny_bin (X : Fin n → ℝ) (hn : 0 < n) {p : ℝ} (hp : n*p ≤ 1/2) :
    p^2 ≤ (sampleMass X l r - p)^2 := by
  rw [sampleMass_card]
  generalize (Finset.univ.filter fun i => X i ∈ Set.Ico l r).card = k
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h
  have hu : 2*p ≤ (k:ℝ)/n := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hl : 0 ≤ (k:ℝ)/n := by positivity
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]

theorem pointwise_bin (hf : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hM : b ≤ M) (hM0 : 0 ≤ M)
    (h : ∀ X : Fin n → ℝ, b ≤ widthScale n ^ 2 * (SharpRisk.bias (ext f) l r / (r-l)) +
      (widthScale n * (sampleMass X l r - ∫ x in l..r, f x) / (r-l))^2) :
    b ≤ binMean f n M l r := by
  have := sampleLaw_prob hf n
  have hh := sub_pos.mpr hlr
  rw [binMean, le_div_iff₀ hh]
  calc
    _ = ∫ _ : Fin n → ℝ, b*(r-l) ∂sampleLaw f n := by simp
    _ ≤ _ := by
      refine integral_mono (integrable_const _) (clipped_bin_integrable hf n hM0 hl hlr hr) ?_
      intro X
      refine le_min ?_ (mul_le_mul_of_nonneg_right hM hh.le)
      have he : binLossOf f X l r = binLossOf (ext f) X l r := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hlr.le]
        intro x hx
        dsimp only
        rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1, hx.2.trans hr⟩)]
      rw [he, binLossOf_bias hf.dens.cont _ hlr, massErr, ext_mass hf hl hlr hr]
      apply (le_div_iff₀ hh).mp
      refine (h X).trans_eq ?_
      field_simp
end OracleCount.Information
