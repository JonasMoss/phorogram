module

public import JumpRisk.Line.Fits

/-! # Blocks with a cost linear in mass and variation

A block of length n^{-1/3} gets one bin if f varies little there, and is cut by variation
otherwise. The scaled risk is then at most n^{1/3} times (mass + (1+2M) variation) of the block. In
the first case the noise is the mass of the bin, not M, which is what makes the sum over all blocks
of the line finite. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open GeneralPilot hiding bias
open LineRisk HalfRisk SharpRisk

variable {f v : ℝ → ℝ} {M V z e τ d : ℝ} {n : ℕ}

namespace LineV
variable (h : LineV f M v V)
include h

/-- **One bin on the line.** -/
theorem bin_fit (hn : 0 < n) (hze : z < e)
    (hτ : ∀ x ∈ Ioo z e, ∀ y ∈ Ioo z e, x ≤ y → |f y - f x| ≤ τ) :
    Fits (sampleLaw n (tailLaw f)) f z e (n*τ^2*(e-z) + (below f e - below f z)/(e-z)) := by
  have hw := sub_pos.mpr hze
  set W := 4/3*(e-z) with hWe
  have hW : 0 < W := by positivity
  have w : Win f (z - W/8) W (1/8) (7/8) :=
    ⟨hW, by norm_num, by norm_num, by norm_num, fun h0 => by norm_num at h0⟩
  have e1 : z - W/8 + W*(1/8) = z := by ring
  have e2 : z - W/8 + W*(7/8) = e := by rw [hWe]; ring
  obtain ⟨-, hF, -⟩ := w.prim_emb h
  have h1 := (w.emb_bdens h).bin_fit (n := n) (z := 1/8) (e := 7/8) (τ := W*τ) hn
    (by norm_num) (by norm_num) (by norm_num) fun x hx y hy hxy => by
      have h2 {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (7/8)) : z - W/8 + W*x ∈ Ioo z e := by
        constructor
        · linarith [mul_lt_mul_of_pos_left hx.1 hW]
        · linarith [mul_lt_mul_of_pos_left hx.2 hW]
      rw [emb_mid (Ioo_subset_Icc_self hx), emb_mid (Ioo_subset_Icc_self hy), ← mul_sub, abs_mul,
        abs_of_pos hW]
      exact mul_le_mul_of_nonneg_left (hτ _ (h2 hx) _ (h2 hy) (by gcongr)) hW.le
  rw [hF _ ⟨by norm_num, le_rfl⟩, hF _ ⟨le_rfl, by norm_num⟩, e1, e2] at h1
  have h3 := fits_to_line w h le_rfl le_rfl h1
  rw [e1, e2] at h3
  refine h3.mono (le_of_eq ?_)
  have : e - z = 3/4*W := by rw [hWe]; ring
  rw [this]
  field_simp
  ring

theorem below_le (hze : z ≤ e) : below f e - below f z ≤ M*(e-z) := by
  rw [h.below_sub]
  have := intervalIntegral.integral_mono_on (μ := volume) hze (h.iint _ _)
    intervalIntegrable_const fun x _ => h.le x
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- **One block**, with a cost linear in its mass and its variation. -/
theorem block_fits (hn : 0 < n) (hze : z < e) (hτ : 0 < τ) :
    Fits (sampleLaw n (tailLaw f)) f z e ((below f e - below f z)/(e-z) +
      (n*(e-z)*τ + 2*M/τ)*(v e - v z)) := by
  have hM := h.M_nonneg
  have hw := sub_pos.mpr hze
  have hv : 0 ≤ v e - v z := sub_nonneg.mpr (h.mono hze.le)
  have hin {x : ℝ} (hx : x ∈ Ioo z e) : v z ≤ v x ∧ v x ≤ v e :=
    ⟨h.mono hx.1.le, h.mono hx.2.le⟩
  rcases le_or_gt (v e - v z) τ with h1 | h1
  · refine (h.bin_fit (τ := v e - v z) hn hze fun x hx y hy hxy =>
      (h.var x y hxy).trans (by linarith [(hin hx).1, (hin hy).2])).mono ?_
    have h2 : n*(v e - v z)^2*(e-z) ≤ n*(e-z)*τ*(v e - v z) := by
      calc _ = n*(e-z)*(v e - v z)*(v e - v z) := by ring
        _ ≤ _ := by gcongr
    have h3 : 0 ≤ 2*M/τ*(v e - v z) := by positivity
    linarith
  · refine (cut_fits (d := n*τ^2) hτ hM hze.le (h.mono.monotoneOn _)
      (fun x _ y _ => h.var x y) fun a b _ hab _ hf => (h.bin_fit hn hab hf).mono ?_).mono ?_
    · exact add_le_add le_rfl ((div_le_iff₀ (sub_pos.mpr hab)).mpr (h.below_le hab.le))
    have h4 : 1 ≤ (v e - v z)/τ := (one_le_div hτ).mpr h1.le
    have h5 : M*(1+(v e - v z)/τ) ≤ 2*M/τ*(v e - v z) :=
      (mul_le_mul_of_nonneg_left (by linarith : 1+(v e - v z)/τ ≤ 2*((v e - v z)/τ)) hM).trans_eq
        (by ring)
    have h6 : n*τ^2*(e-z) ≤ n*(e-z)*τ*(v e - v z) := by
      calc _ = n*(e-z)*τ*τ := by ring
        _ ≤ _ := by gcongr
    have h7 : 0 ≤ (below f e - below f z)/(e-z) :=
      div_nonneg (sub_nonneg.mpr (h.below_mono hze.le)) hw.le
    linarith

/-- **Many blocks** of length n^{-1/3}. -/
theorem chain_fits (hn : 0 < n) (z : ℝ) (m : ℕ) :
    Fits (sampleLaw n (tailLaw f)) f z (z + m*((n:ℝ)^(1/3:ℝ))⁻¹) ((n:ℝ)^(1/3:ℝ) *
      ((below f (z + m*((n:ℝ)^(1/3:ℝ))⁻¹) - below f z) +
        (1+2*M)*(v (z + m*((n:ℝ)^(1/3:ℝ))⁻¹) - v z))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set b := (n:ℝ)^(1/3:ℝ) with hb
  have hb0 : 0 < b := by positivity
  have hb3 : (n:ℝ) = b^3 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  induction m with
  | zero => simpa using fits_empty (sampleLaw n (tailLaw f)) f z
  | succ m ih =>
    have h1 : z + m*b⁻¹ < z + (m+1:ℕ)*b⁻¹ := by push_cast; gcongr; linarith
    refine (ih.join (h.block_fits hn h1 (inv_pos.mpr hb0))
      (le_add_of_nonneg_right (by positivity)) h1.le).mono (le_of_eq ?_)
    have h2 : z + (m+1:ℕ)*b⁻¹ - (z + m*b⁻¹) = b⁻¹ := by push_cast; ring
    rw [h2, hb3]
    field_simp
    ring

end LineV
end OracleCount.JumpRisk.OnLine
