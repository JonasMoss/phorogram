module

public import RegularSecond.LineSpline.Reduce
public import RegularSecond.LineFormula.Sample

/-! # The least loss is as low as the formula says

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

/-- The list. -/
theorem exists_list {ω e : ℝ} (hω : 0 < ω) (he : 0 < e) (he1 : e ≤ 1) {T : ℕ} (hT : 0 < T) :
    ∀ᶠ b : ℝ in atTop, ∃ S : Finset ℕ,
      (∀ m ∈ S, |(m:ℝ) - b| ≤ 2 * b ^ (3 / 4 : ℝ) ∧ |(m:ℝ) - b| ≤ ω * b ∧ |(m:ℝ) - b| ≤ b / 2) ∧
      (∀ m ∈ S, ∀ k ∈ S, m ≠ k → (T:ℝ) ≤ |(k:ℝ) - m|) ∧ b ^ (1 / 2 : ℝ) ≤ S.card ∧
      (S.card : ℝ) ≤ b ^ (1 - 2 * (1 / 16) : ℝ) ∧ 1 - e ≤ lev b S.card := by
  classical
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have t1 := tendsto_rpow_atTop (show (0:ℝ) < 1 / 4 by norm_num)
  filter_upwards [t1.eventually_ge_atTop (2 / ω), t1.eventually_ge_atTop (2 * T), eventually_ge_atTop 1,
    t1.eventually_ge_atTop 4, tendsto_log_atTop.eventually_ge_atTop (4 / 3 * log (2 * T) / e),
    tendsto_log_atTop.eventually_gt_atTop 0] with b h1 h2 h3 h4 h5 hl
  have hb : 0 < b := by linarith
  set q := b ^ (3 / 4 : ℝ) with hq
  set r := b ^ (1 / 4 : ℝ)
  have hq1 : 1 ≤ q := one_le_rpow h3 (by norm_num)
  have eq : b = q * r := by rw [hq, ← rpow_add hb]; norm_num
  have eh : q = b ^ (1 / 2 : ℝ) * r := by rw [hq, ← rpow_add hb]; norm_num
  set N := ⌊q / T⌋₊
  have hN1 : (N:ℝ) ≤ q / T := Nat.floor_le (by positivity)
  have hqT : 2 ≤ q / T := by
    rw [le_div_iff₀ hT']
    have : 1 ≤ b ^ (1 / 2 : ℝ) := one_le_rpow h3 (by norm_num)
    rw [eh]; nlinarith
  have hN2 : q / (2 * T) ≤ N := by
    have : q / T ≤ N + 1 := (Nat.lt_floor_add_one (q / T)).le
    have e1 : q / (2 * T) = q / T / 2 := by field_simp
    rw [e1]; linarith
  let g (i : ℕ) : ℕ := ⌈b⌉₊ + i * T
  have hg : Function.Injective g := fun i j h => by
    simp only [g, Nat.add_left_cancel_iff] at h; exact Nat.eq_of_mul_eq_mul_right hT h
  have hcard : ((Finset.range N).image g).card = N := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_range]
  refine ⟨(Finset.range N).image g, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    have hi : (i:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hi).le
    have k1 := Nat.le_ceil b
    have k2 := (Nat.ceil_lt_add_one hb.le).le
    have k3 : (i:ℝ) * T ≤ q := by
      calc _ ≤ q / T * T := by gcongr; exact hi.trans hN1
        _ = q := by field_simp
    have k0 : 0 ≤ (i:ℝ) * T := by positivity
    have k4 : |((g i : ℕ) : ℝ) - b| ≤ 2 * q := by
      simp only [g]; push_cast
      rw [abs_of_nonneg (by linarith)]; linarith
    refine ⟨k4, k4.trans ?_, k4.trans ?_⟩
    · rw [div_le_iff₀ hω] at h1
      calc 2 * q ≤ r * ω * q := by gcongr
        _ = ω * (q * r) := by ring
        _ = _ := by rw [← eq]
    · have : 4 * q ≤ b := by rw [eq]; nlinarith
      linarith
  · intro m hm k hk hmk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    have hij : j ≠ i := fun h => hmk (by rw [h])
    have h6 : (1:ℝ) ≤ |(j:ℝ) - i| := by
      have : (1:ℤ) ≤ |(j:ℤ) - i| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hij))
      exact_mod_cast this
    have : ((g j : ℕ) : ℝ) - (g i : ℕ) = (j - i) * T := by simp only [g]; push_cast; ring
    rw [this, abs_mul, abs_of_pos hT']
    exact le_mul_of_one_le_left hT'.le h6
  · rw [hcard]
    refine le_trans ?_ hN2
    rw [le_div_iff₀ (by positivity)]
    conv_rhs => rw [eh]
    gcongr
  · rw [hcard]
    refine hN1.trans ((div_le_self (by positivity) hT1).trans ?_)
    exact rpow_le_rpow_of_exponent_le h3 (by norm_num)
  · rw [hcard, lev]
    refine le_sqrt_of_sq_le ?_
    have h7 : 3 / 4 * log b - log (2 * T) ≤ log N := by
      rw [← log_rpow hb, ← log_div (by positivity) (by positivity)]
      exact log_le_log (by positivity) hN2
    rw [div_le_iff₀ he] at h5
    have h8 : 1 - e ≤ 4 / 3 * (log N / log b) := by
      rw [mul_div_assoc', le_div_iff₀ hl]; linarith
    nlinarith

/-- **The least loss.** -/
theorem low_likely (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') (D : Dens U (U.indicator f) v C)
    (hv : v =ᵐ[volume] f') (he : U.indicator f =ᵐ[volume] f) : Likely f fun n X => ∃ m : ℕ, 0 < m ∧
      lossAt f m X ≤ floorRisk (pr v) n - 99 / 100 * lineScale f f' n := by
  classical
  have hA := D.energy_pos
  set Cr := bc v C + (∫ x, U.indicator f x ^ 2) + 1 with hCrd
  have hR0 : 0 ≤ ∫ x, U.indicator f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hCr : 0 < Cr := by have := bc_nonneg (v := v) (C := C); positivity
  obtain ⟨B, hB, hE⟩ := near_error hA hCr
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he0, he1, heε⟩ : ∃ e > (0:ℝ), e ≤ 1 / 400 ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hne
    · exact ⟨1 / 400, by norm_num, le_rfl, le_top⟩
    · have h0 := ENNReal.toReal_pos hε.ne' hne
      refine ⟨min (1 / 400) ε.toReal, by positivity, min_le_left _ _, ?_⟩
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ENNReal.ofReal_toReal hne).le
  obtain ⟨ω, hω, -, T, hT, hS⟩ := hf.sample_lower hΩ (ε := e) (d := 1 / 2) (ρ := 1 / 16) he0
    (by norm_num) (by norm_num) (by norm_num) (by nlinarith)
  have eM (n : ℕ) : lineCount f' n = bestCount (pr v) n := by rw [pr_count, count_congr hv.symm]
  filter_upwards [hS, (tendsto_bestCount hA).eventually (exists_list hω he0 (by linarith)
      (Nat.ceil_pos.mpr hT)), hE, line_pos D, line_small D (B + 16) (show (0:ℝ) < 1 / 400 by norm_num),
    eventually_ge_atTop 1] with n h1 ⟨S, s1, s2, s3, s4, s5⟩ h2 h4 h5 hn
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
  refine (measure_mono fun X hX => ?_).trans (h6.trans heε)
  intro g hg
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hg
  simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hX
  have k1 := hX m (pos m hm)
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
