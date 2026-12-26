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

/-- One bin on [0,1], with the noise in terms of the mass. -/
theorem bin_fit_unit (h : BDens f M) (hn : 0 < n) (hz : 0 ≤ z) (hze : z < e) (he : e ≤ 1)
    (hτ : ∀ x ∈ Ioo z e, ∀ y ∈ Ioo z e, x ≤ y → |f y - f x| ≤ τ) :
    Fits (iidLaw (densLaw f) n) f z e (n*τ^2*(e-z) + (prim f e - prim f z)/(e-z)) := by
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr hze
  obtain ⟨h1, h2⟩ := h.mass_var hn hz hze.le he
  have h3 := (integrable_const (bias f z e) (μ := iidLaw (densLaw f) n)).add (h1.div_const (e-z))
  refine ⟨fun _ => {(z,e)}, ae_of_all _ fun _ => Patch.singleton hze trivial trivial, ?_, ?_⟩
  · simp only [lossOf, Finset.sum_singleton, h.binLoss _ hze]; exact h3
  simp only [lossOf, Finset.sum_singleton, h.binLoss _ hze]
  rw [integral_add (integrable_const _) (h1.div_const _), integral_const, probReal_univ, one_smul,
    integral_div]
  have h4 : bias f z e ≤ τ^2*(e-z) := by
    refine (h.bias_le hze (f ((z+e)/2))).trans ?_
    have h5 := intervalIntegral.integral_mono_on_of_le_Ioo hze.le (h.sq_int (f ((z+e)/2)) z e)
      (intervalIntegrable_const (c := τ^2)) fun x hx => by
        have hm : (z+e)/2 ∈ Ioo z e := ⟨by linarith, by linarith⟩
        have h6 : |f x - f ((z+e)/2)| ≤ τ := by
          rcases le_total x ((z+e)/2) with h7 | h7
          · rw [abs_sub_comm]; exact hτ _ hx _ hm h7
          · exact hτ _ hm _ hx h7
        exact sq_le_sq' (by linarith [(abs_le.mp h6).1]) (abs_le.mp h6).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (e-z)] at h5
  calc _ ≤ (n:ℝ)*(τ^2*(e-z) + (prim f e - prim f z)/n/(e-z)) := by gcongr
    _ = _ := by field_simp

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
  have h1 := bin_fit_unit (n := n) (z := 1/8) (e := 7/8) (τ := W*τ) (w.emb_bdens h) hn
    (by norm_num) (by norm_num) (by norm_num) fun x hx y hy hxy => by
      have h2 {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (7/8)) : z - W/8 + W*x ∈ Ioo z e := by
        constructor
        · linarith [mul_lt_mul_of_pos_left hx.1 hW]
        · linarith [mul_lt_mul_of_pos_left hx.2 hW]
      rw [emb_mid (Ioo_subset_Icc_self hx), emb_mid (Ioo_subset_Icc_self hy), ← mul_sub, abs_mul,
        abs_of_pos hW]
      exact mul_le_mul_of_nonneg_left (hτ _ (h2 hx) _ (h2 hy) (by gcongr)) hW.le
  rw [hF _ ⟨by norm_num, le_rfl⟩, hF _ ⟨le_rfl, by norm_num⟩, e1, e2] at h1
  have h3 := h1.to_line w h le_rfl le_rfl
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

/-- Cutting by variation on the line. -/
theorem cut_fits (hn : 0 < n) (m : ℕ) : ∀ (z A : ℝ), z ≤ e →
    (∀ x ∈ Ioo z e, A ≤ v x ∧ v x ≤ A + (m+1)*τ) →
    Fits (sampleLaw n (tailLaw f)) f z e (n*τ^2*(e-z) + M*(m+1)) := by
  have hM := h.M_nonneg
  have one {z c A : ℝ} (hzc : z ≤ c) (hA : ∀ x ∈ Ioo z c, A ≤ v x ∧ v x ≤ A + τ) :
      Fits (sampleLaw n (tailLaw f)) f z c (n*τ^2*(c-z) + M) := by
    rcases hzc.eq_or_lt with rfl | hzc
    · exact (fits_empty _ f z).mono (by simpa using hM)
    · refine (h.bin_fit (τ := τ) hn hzc fun x hx y hy hxy =>
        (h.var x y hxy).trans (by linarith [(hA x hx).1, (hA y hy).2])).mono ?_
      have := (div_le_iff₀ (sub_pos.mpr hzc)).mpr (h.below_le hzc.le)
      linarith
  induction m with
  | zero => intro z A hze hA; simpa using one hze fun x hx => by simpa using hA x hx
  | succ m ih =>
    intro z A hze hA
    let S := insert z {x ∈ Ioo z e | v x ≤ A + τ}
    have hSe : ∀ x ∈ S, x ≤ e := by
      rintro x (rfl | hx)
      exacts [hze, hx.1.2.le]
    have hSb : BddAbove S := ⟨e, hSe⟩
    have hzS : z ∈ S := mem_insert _ _
    set c := sSup S
    have hzc : z ≤ c := le_csSup hSb hzS
    have hce : c ≤ e := csSup_le ⟨z, hzS⟩ hSe
    have h1 := one (A := A) hzc fun x hx => ⟨(hA x ⟨hx.1, hx.2.trans_le hce⟩).1, by
      obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨z, hzS⟩ hx.2
      rcases hy with rfl | hy
      · exact absurd hx.1 hxy.not_gt
      · exact (h.mono hxy.le).trans hy.2⟩
    have h2 := ih c (A+τ) hce fun x hx => ⟨by
      by_contra! hlt
      exact hx.1.not_ge (le_csSup hSb (Or.inr ⟨⟨hzc.trans_lt hx.1, hx.2⟩, hlt.le⟩)), by
        have := (hA x ⟨hzc.trans_lt hx.1, hx.2⟩).2
        push_cast at this
        linarith⟩
    refine (h1.join h2 hzc hce).mono (le_of_eq ?_)
    push_cast
    ring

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
  · let m := ⌊(v e - v z)/τ⌋₊
    have h2 := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one ((v e - v z)/τ))
    refine (h.cut_fits (τ := τ) hn m z (v z) hze.le fun x hx => ⟨(hin hx).1, by
      change v e - v z < ((m:ℝ)+1)*τ at h2
      linarith [(hin hx).2]⟩).mono ?_
    have h3 : (m:ℝ) ≤ (v e - v z)/τ := Nat.floor_le (by positivity)
    have h4 : 1 ≤ (v e - v z)/τ := (one_le_div hτ).mpr h1.le
    have h5 : M*((m:ℝ)+1) ≤ 2*M/τ*(v e - v z) :=
      (mul_le_mul_of_nonneg_left (by linarith : (m:ℝ)+1 ≤ 2*((v e - v z)/τ)) hM).trans_eq (by ring)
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
