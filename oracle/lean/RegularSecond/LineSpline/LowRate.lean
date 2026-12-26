module

public import RegularSecond.LineSpline.Low
public import RegularSecond.LineFormula.SampleRate

/-! # Polynomial failure probability for a low loss in the window

Take every T-th integer within $m_0^{3/4}$ of m₀. Their risks are within $O(\sqrt{m_0}/n)$ of the
least one, and the level of the list is $\sqrt{\tfrac43\cdot\tfrac34}=1$. Neither the formula for the
gain nor a condition on the tails of f is needed. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
open OracleCount.RegularSecond.Formula (lev)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {Ω U : Set ℝ} {f f' v : ℝ → ℝ} {C c : ℝ} {m n : ℕ}

/-- **The least loss.** -/
theorem low_rate (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (D : Dens U (U.indicator f) v C)
    (hv : v =ᵐ[volume] f') (he : U.indicator f =ᵐ[volume] f) : ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ¬ ∃ m : ℕ, 0 < m ∧ m ∈ window (pr v) (1/100) n ∧
      lossAt f m X ≤ floorRisk (pr v) n - 99 / 100 * lineScale f f' n} ≤ ENNReal.ofReal ((n:ℝ)^(-α)) := by
  classical
  have hA := D.energy_pos
  set Cr := bc v C + (∫ x, U.indicator f x ^ 2) + 1 with hCrd
  have hR0 : 0 ≤ ∫ x, U.indicator f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hCr : 0 < Cr := by have := bc_nonneg (v := v) (C := C); positivity
  obtain ⟨B, hB, hE⟩ := near_error hA hCr
  obtain ⟨e, he0, he1⟩ : ∃ e > (0:ℝ), e ≤ 1 / 400 := ⟨1 / 400, by norm_num, le_rfl⟩
  obtain ⟨ω, hω, -, T, hT, α, hα, hS⟩ := hf.sample_lower_rate hΩ (ε := e) (d := 1 / 2) (ρ := 1 / 16) he0
    (by norm_num) (by norm_num) (by norm_num) (by nlinarith)
  refine ⟨α, hα, ?_⟩
  have eM (n : ℕ) : lineCount f' n = bestCount (pr v) n := by rw [pr_count, count_congr hv.symm]
  filter_upwards [hS, (tendsto_bestCount hA).eventually (exists_list hω he0 (by linarith)
      (Nat.ceil_pos.mpr hT)), hE, line_pos D, line_small D (B + 16) (show (0:ℝ) < 1 / 400 by norm_num),
    ((tendsto_rpow_atTop (show (0:ℝ) < 1 / 100 by norm_num)).comp (tendsto_bestCount hA)).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with n h1 ⟨S, s1, s2, s3, s4, s5⟩ h2 h4 h5 hw hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← scale_congr he.symm hv.symm] at h4 h5
  have hM := bestCount_pos hA hn
  rw [eM] at h1
  set M := bestCount (pr v) n
  set γ := lineScale f f' n
  have pos (m : ℕ) (hm : m ∈ S) : 0 < m := CloseTo.pos hA hn (s1 m hm).2.2
  let G (m : ℕ) : ℝ × ℝ := (1 / (m:ℝ), 0)
  have hinj : Set.InjOn G S := fun m _ k _ h => by
    have := congrArg (fun x : ℝ × ℝ => 1 / x.1) h
    simp only [G, one_div_one_div] at this
    exact_mod_cast this
  have hc : (S.image G).card = S.card := Finset.card_image_of_injOn hinj
  have h6 := h1 (S.image G) (fun g hg => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hg
      have : (0:ℝ) < m := by exact_mod_cast pos m hm
      refine ⟨one_div_pos.mpr this, ?_⟩
      simp only [G, one_div_one_div, eM]
      exact (s1 m hm).2.1)
    (fun g hg g' hg' hne => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg'
      simp only [G, one_div_one_div]
      exact (Nat.le_ceil T).trans (s2 m hm k hk fun h => hne (by rw [h])))
    (by rwa [hc]) (by rwa [hc])
  rw [hc] at h6
  refine (measure_mono fun X hX => ?_).trans h6
  intro g hg
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hg
  simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hX
  have hwin : m ∈ window (pr v) (1 / 100) n := by
    apply mem_window.mpr
    refine (s1 m hm).1.trans ?_
    rw [rpow_add hM, mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  have k1 := hX m (pos m hm) hwin
  have hcl : CloseTo (pr v) n m := (s1 m hm).2.2
  have r1 := (le_abs_self _).trans (risk_near D (pos m hm) hn)
  have r2 := h2 m hcl
  rw [show riskAt (U.indicator f) n m = riskAt f n m from risk_congr he n m] at r1
  have r3 := (gap_near hA hn hcl).2
  rw [gap] at r3
  change _ ≤ Cr * _ at r1
  have hrp : 0 ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  have r4 : 4 * ((m:ℝ) - M) ^ 2 / (M * n) ≤ 16 * (√M / n) := by
    have : ((m:ℝ) - M) ^ 2 ≤ (2 * M ^ (3 / 4 : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (s1 m hm).1 2
    have e1 : (M ^ (3 / 4 : ℝ)) ^ 2 = M * √M := by
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hM.le, ← rpow_one_add' hM.le (by norm_num)]
      norm_num
    rw [mul_pow, e1] at this
    calc _ ≤ 4 * (2 ^ 2 * (M * √M)) / (M * n) := by gcongr
      _ = _ := by field_simp; ring
  have r5 := mul_le_mul_of_nonneg_right s5 h4.le
  have r6 : e * γ ≤ 1 / 400 * γ := by gcongr
  change riskAt f n m - lossAt f m X < _
  linarith

end OracleCount.RegularSecond.LineSpline
