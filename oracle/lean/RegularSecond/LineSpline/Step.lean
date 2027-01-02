module

public import RegularSecond.LineSpline.Variation

/-! # The bin averages of the slope have the same modulus -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {v : ℝ → ℝ} {C T δ x t : ℝ} {j : ℤ}

theorem mass_shift (v : ℝ → ℝ) (δ : ℝ) (j : ℤ) : mass v δ 0 (j + 1) = ∫ x in cell δ 0 j, v (x + δ) := by
  have h : cell δ 0 (j + 1) = Ioc ((0 + j * δ) + δ) ((0 + (j + 1) * δ) + δ) := by
    simp only [cell]; push_cast; congr 1 <;> ring
  rw [mass, h, cell]
  have hm := measurePreserving_add_right volume δ
  have := hm.setIntegral_preimage_emb (measurableEmbedding_addRight δ) v
    (Ioc ((0 + j * δ) + δ) ((0 + (j + 1) * δ) + δ))
  rw [← this]
  congr 2
  ext x; simp

theorem bin_shift (hδ : 0 < δ) (ht : t ∈ Ioc 0 δ) (hx : x ∈ cell δ 0 j) :
    bin δ 0 (x + t) = if (j + 1) * δ - t < x then j + 1 else j := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := ht
  rw [bin_eq_iff hδ]
  split_ifs with h
  · constructor
    · push_cast; linarith
    · push_cast; linarith
  · constructor <;> linarith [not_lt.mp h]

theorem jump_le (H : MemLp v 2 volume) (hδ : 0 < δ) (j : ℤ) :
    (mass v δ 0 (j + 1) / δ - mass v δ 0 j / δ) ^ 2 * δ ≤ ∫ x in cell δ 0 j, (v (x + δ) - v x) ^ 2 := by
  have h1 := sq_setInt_le (volume_cell_ne_top (h := δ) (a := 0) j)
    (((shift_memLp H δ).sub H).restrict _)
  rw [volume_cell hδ] at h1
  simp only [Pi.sub_apply] at h1
  rw [integral_sub (memLp_cell (shift_memLp H δ) δ j) (memLp_cell H δ j), ← mass_shift] at h1
  change (_ - mass v δ 0 j) ^ 2 ≤ _ at h1
  rw [← sub_div, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem Mod.step (H : Mod U v C T) (hU : IsDom U) (hδ : 0 < δ) (hT : δ ≤ T) :
    Mod U (avg v δ 0) C δ where
  meas := avg_meas v δ
  sq := memLp_avg hδ H.sq
  off x hx := by
    rw [avg, mass, setIntegral_eq_zero_of_forall_eq_zero, zero_div]
    exact fun y hy => H.off y fun hc => hx (hU.side hδ hy (mem_bin hδ x) hc)
  pos := H.pos
  shift t ht := by
    set g := avg v δ 0
    have hg : MemLp g 2 volume := memLp_avg hδ H.sq
    have i1 : Integrable (U.indicator fun x => (g (x + t) - g x) ^ 2) :=
      (((shift_memLp hg t).sub hg).integrable_sq).indicator hU.meas
    have i2 : Integrable (U.indicator fun x => (v (x + δ) - v x) ^ 2) :=
      (((shift_memLp H.sq δ).sub H.sq).integrable_sq).indicator hU.meas
    rw [← integral_indicator hU.meas]
    have s1 := hasSum_cells (a := 0) hδ i1
    have s2 := (hasSum_cells (a := 0) hδ i2).mul_left (t / δ)
    have key (j : ℤ) : ∫ x in cell δ 0 j, U.indicator (fun x => (g (x + t) - g x) ^ 2) x ≤
        t / δ * ∫ x in cell δ 0 j, U.indicator (fun x => (v (x + δ) - v x) ^ 2) x := by
      by_cases hj : (j + 1) * δ ∈ U
      · have hc (x : ℝ) (hx : x ∈ cell δ 0 j) : x ∈ U := by
          refine hU.side hδ (j := j) ?_ hx hj
          constructor <;> nlinarith
        have e1 : ∫ x in cell δ 0 j, U.indicator (fun x => (g (x + t) - g x) ^ 2) x =
            ∫ x in cell δ 0 j, (Ioc ((j + 1) * δ - t) ((j + 1) * δ)).indicator
              (fun _ => (mass v δ 0 (j + 1) / δ - mass v δ 0 j / δ) ^ 2) x := by
          refine setIntegral_congr_fun (measurableSet_cell δ 0 j) fun x hx => ?_
          simp only [indicator_of_mem (hc x hx), g, avg, bin_shift hδ ht hx, (bin_eq_iff hδ).mpr hx]
          have := hx.2
          by_cases h : (j + 1) * δ - t < x
          · rw [indicator_of_mem (show x ∈ Ioc _ _ from ⟨h, by linarith⟩)]; simp [h]
          · rw [indicator_of_notMem (notMem_Ioc_of_le (not_lt.mp h))]; simp [h]
        have hs : Ioc (((j:ℝ) + 1) * δ - t) ((j + 1) * δ) ⊆ cell δ 0 j := fun x hx =>
          ⟨by linarith [hx.1, ht.2], by linarith [hx.2]⟩
        rw [e1, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hs, setIntegral_const,
          Real.volume_real_Ioc_of_le (by linarith [ht.1]), smul_eq_mul]
        have e2 : ∫ x in cell δ 0 j, U.indicator (fun x => (v (x + δ) - v x) ^ 2) x =
            ∫ x in cell δ 0 j, (v (x + δ) - v x) ^ 2 :=
          setIntegral_congr_fun (measurableSet_cell δ 0 j) fun x hx => indicator_of_mem (hc x hx) _
        rw [e2]
        have := mul_le_mul_of_nonneg_left (jump_le H.sq hδ j) (div_pos ht.1 hδ).le
        refine le_trans (le_of_eq ?_) this
        field_simp; ring
      · have hc (x : ℝ) (hx : x ∈ cell δ 0 j) : x ∉ U := fun h => hj <| by
          refine hU.side hδ (j := j) hx ?_ h
          constructor <;> nlinarith
        rw [setIntegral_congr_fun (g := fun _ => 0) (measurableSet_cell δ 0 j) fun x hx =>
          indicator_of_notMem (hc x hx) _]
        simp only [integral_zero]
        exact mul_nonneg (div_pos ht.1 hδ).le (integral_nonneg fun x =>
          indicator_nonneg (fun _ _ => sq_nonneg _) _)
    refine (hasSum_le key s1 s2).trans ?_
    rw [integral_indicator hU.meas]
    calc _ ≤ t / δ * (C * δ) := mul_le_mul_of_nonneg_left (H.shift δ ⟨hδ, hT⟩) (div_pos ht.1 hδ).le
      _ = _ := by field_simp

end OracleCount.RegularSecond.LineSpline
