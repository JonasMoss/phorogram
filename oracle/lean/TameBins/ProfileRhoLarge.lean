module

public import TameBins.ProfileRhoLaw
public import TameBins.FewMain
public import TameBins.SparseStepMain
import Mathlib.Tactic

/-!
# `ρ 0 lam ≤ C lam^(-1/3)`

The window in the example is cut into intervals of length one in `log x`. Each of them meets
`O(lam^(2/3))` bins in mean, by `few_goal`, and holds `lam` observations.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Rho
open Real (exp log)
open OracleCount (Bins meets meetBins)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place Frame)

variable {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {ρ : ℕ → ℝ → ℝ} {k : ℕ}
  {M η z r₀ Y α β s lam₀ lam₁ : ℝ} {r₁ : EReal}

theorem spot_pos (s : ℝ) (n : ℕ) (lam : ℝ) : 0 < spot s n lam := Real.exp_pos _

/-- Cells of length one in `log x`. -/
theorem cells_few : ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (n : ℕ) (v L : ℝ), 1 < s → 1 ≤ v →
    strength (ex s) n 0 (exp v) ≤ L → ∀ K : ℕ,
      MeetD univ (ex s) n (Ioo (exp v) (exp (v + K))) (K * (C * (7 * L) ^ (2 / 3 : ℝ))) := by
  obtain ⟨C, hC, h1⟩ := few_goal
  refine ⟨C, hC, fun s n v L hs hv hL K => ?_⟩
  have hd := density_ex hs
  induction K with
  | zero => simpa using MeetD.tally hd univ n MeasurableSet.empty
  | succ K ih =>
    set w : ℝ := v + (K - 1 : ℕ)
    have hw : v ≤ w := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hw1 : exp 1 ≤ exp w := Real.exp_le_exp.2 (hv.trans hw)
    have h2 : MeetD univ (ex s) n (Ioo (exp w) (exp (w + 2))) (C * (7 * L) ^ (2 / 3 : ℝ)) := by
      refine (h1 _ _ hd (isDomain_univ _) _ _ (ex s (exp w)) (Real.exp_le_exp.2 (by linarith))
        ⟨fun x hx => ex_pos hs (hw1.trans hx.1.le), ex_smooth.mono fun x hx => hw1.trans_lt hx.1,
          .inr ((ex_anti hs).mono fun x hx => hw1.trans hx.1.le)⟩
        (fun x hx => ex_anti hs hw1 (hw1.trans hx.1.le) hx.1.le) n).mono subset_rfl ?_
      have h3 : (exp (w + 2) - exp w) * ex s (exp w) =
          (exp 1 ^ 2 - 1) * (exp w * ex s (exp w)) := by
        have h : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [Real.exp_add, h]; ring
      have h4 : n * (exp w * ex s (exp w)) ≤ L := by
        have : strength (ex s) n 0 (exp w) ≤ strength (ex s) n 0 (exp v) := by
          rcases hw.eq_or_lt with h | h
          · rw [h]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [strength]
          · exact (strength_lt hs hn (Real.exp_le_exp.2 hv) (Real.exp_lt_exp.2 h)).le
        rw [strength, sub_zero] at this
        exact this.trans hL
      have h5 : 0 ≤ n * (exp w * ex s (exp w)) :=
        mul_nonneg n.cast_nonneg (mul_nonneg (Real.exp_pos _).le (hd.nonneg _))
      have h6 : exp 1 ^ 2 - 1 ≤ 7 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have h7 : 0 ≤ exp 1 ^ 2 - 1 := by nlinarith [Real.exp_one_gt_d9]
      rw [h3, mul_left_comm]
      gcongr
    refine (ih.union h2).mono (fun x hx => ?_) (by push_cast; linarith)
    by_cases h3 : x < exp (v + K)
    · exact .inl ⟨hx.1, h3⟩
    · push Not at h3
      right
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · refine ⟨by simpa [w] using hx.1, hx.2.trans_le (Real.exp_le_exp.2 ?_)⟩
        simp only [w]; norm_num
      · have h4 : w = v + K - 1 := by simp only [w]; rw [Nat.cast_pred hK]; ring
        refine ⟨(Real.exp_lt_exp.2 (by linarith)).trans_le h3, hx.2.trans_le (Real.exp_le_exp.2 ?_)⟩
        push_cast; linarith

theorem allAt_le (f : ℝ → ℝ) (r₀ : ℝ) (r₁ : EReal) (α β : ℝ) (X : Fin n → ℝ) (P : Bins) :
    allAt f r₀ r₁ (Ioo α β) X P ≤ meets X P (between f n r₀ r₁ α β) := by
  classical
  rw [allAt, meets, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun e he => ?_) (Finset.finite_toSet _)
  obtain ⟨h1, i, h2, h3, h4, -⟩ := he
  simp only [meetBins, Finset.coe_filter, mem_ofPred_eq]
  exact ⟨h1, i, h2, h3, h4⟩

/-- The number of observations is at least `lam₀` times the length in `log x`. -/
theorem far_ge (hs : 1 < s) (hn : 1 ≤ n) (h0 : 0 < lam₀) (h1 : lam₀ < lam₁) (h2 : lam₁ < M)
    (h : M ≤ n * (s - 1)) : lam₀ * (log (spot s n lam₀) - log (spot s n lam₁)) ≤
      far s M lam₀ n - far s M lam₁ n := by
  obtain ⟨b1, b2, b3⟩ := far_bounds hs hn h0 h1 h2
  have hF := frame_ex hs hn (by linarith) h
  have h3 := le_spot hs (h0.trans h1) (h2.le.trans h)
  have h4 : spot s n lam₁ < spot s n lam₀ := by
    rw [← strength_lt_iff hs hn h3 (le_spot hs h0 (by linarith)), strength_spot hs h0 (by linarith),
      strength_spot hs (h0.trans h1) (by linarith)]
    exact h1
  have h5 := spot_pos s n lam₁
  rw [← total_one hF b1 b2.le b3, total, between_ex hs hn h0 h1 h2 h,
    ← Real.log_div (spot_pos _ _ _).ne' h5.ne', ← integral_one_div_of_pos h5 (spot_pos _ _ _),
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le h4.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun x hx => ?_
  · refine (IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc ?_) Ioo_subset_Icc_self)
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id fun x hx =>
      (h5.trans_le hx.1).ne')
  · exact (((density_ex hs).integrable.const_mul _).const_mul _).integrableOn
  · rw [← between_ex hs hn h0 h1 h2 h, mem_between hs hn h0 h1 h2 h] at hx
    have h6 := hx.2.1.le
    have h7 := (facts hx.1).1
    rw [strength, sub_zero] at h6
    rw [mul_one_div, div_le_iff₀ h7]
    linarith

theorem long_ex (hs : 1 < s) (h0 : 0 < lam₀) (h1 : lam₀ < lam₁) :
    Tendsto (fun n : ℕ => log (spot s n lam₀) - log (spot s n lam₁)) atTop atTop := by
  have h2 : 0 < 1 / s := by positivity
  have h3 := sub_pos.2 (Real.rpow_lt_rpow (one_div_pos.2 (h0.trans h1)).le
    (one_div_lt_one_div_of_lt h0 h1) h2)
  refine (((tendsto_rpow_atTop h2).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (sub_pos.2 hs))).atTop_mul_const h3).congr fun n => ?_
  have h4 : 0 ≤ n * (s - 1) := mul_nonneg n.cast_nonneg (sub_pos.2 hs).le
  rw [spot, spot, Real.log_exp, Real.log_exp, div_eq_mul_one_div (n * (s - 1)) lam₀,
    div_eq_mul_one_div (n * (s - 1)) lam₁,
    Real.mul_rpow h4 (one_div_pos.2 h0).le, Real.mul_rpow h4 (one_div_pos.2 (h0.trans h1)).le,
    ← mul_sub]; rfl

/-- **Large strength** (Lemma 14). -/
theorem Approx.large (h : Approx ρ) :
    ∃ C : ℝ, ∀ lam : ℝ, 0 < lam → ρ 0 lam ≤ C * lam ^ (-(1 / 3) : ℝ) := by
  obtain ⟨C, hC, h1⟩ := cells_few
  have hs : (1 : ℝ) < 5 / 4 := by norm_num
  have hs' : (5 / 4 : ℝ) < 3 / 2 := by norm_num
  have hd := density_ex hs
  refine ⟨8 * (C * 14 ^ (2 / 3 : ℝ)), fun lam hl => ?_⟩
  refine le_of_avg (s := 5 / 4) (M := 2 * lam) hl (by linarith)
    ((h.cont 0).mono fun x hx => hl.trans_le hx.1) fun b hb => ?_
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨n, h2, hn, h3, h4⟩ := (((long_ex hs hl hb.1).eventually_ge_atTop 1).and
    (h.example_law hs hs' hl hb.1 hb.2 0 hη (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  set V := log (spot (5 / 4) n lam) - log (spot (5 / 4) n b) with hV
  have h5 := far_ge hs hn hl hb.1 hb.2 h3
  have hb0 : 0 < b := hl.trans hb.1
  have h6 := le_spot hs hb0 (hb.2.le.trans h3)
  set c := C * (7 * (2 * lam)) ^ (2 / 3 : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have h7 := h1 (5 / 4) n (log (spot (5 / 4) n b)) (2 * lam) hs (facts h6).2.1 (by
    rw [Real.exp_log (spot_pos _ _ _), strength_spot hs hb0 (hb.2.le.trans h3)]; exact hb.2.le) ⌈V⌉₊
  rw [← hc] at h7
  have hK : (0 : ℝ) < ⌈V⌉₊ := (one_pos.trans_le h2).trans_le (Nat.le_ceil V)
  have hK1 : (⌈V⌉₊ : ℝ) ≤ 2 * V := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans h2)]
  have h8 := Sparse.Step.meet_markov hd (isDomain_univ _) h7
    (show (0 : ℝ) < 4 * (⌈V⌉₊ * c) by positivity)
  have h9 := ENNReal.toReal_le_of_le_ofReal (by positivity) h8
  have h10 : ⌈V⌉₊ * c / (4 * (⌈V⌉₊ * c)) = 1 / 4 := by field_simp
  rw [h10] at h9
  obtain ⟨X, P, ⟨a1, a2⟩, -⟩ := exists_fit hd (isDomain_univ _) (Q := fun _ => True)
    ((fail_and hd).trans_lt ((add_le_add h9 h4).trans_lt (by norm_num))) (by simp)
  rw [tallyAt, ite_eq_left rfl] at a2
  have h11 : (allAt (ex (5 / 4)) (spot (5 / 4) n (2 * lam)) ⊤ (Ioo (far (5 / 4) (2 * lam) b n)
      (far (5 / 4) (2 * lam) lam n)) X P : ℝ) ≤ 4 * (⌈V⌉₊ * c) := by
    refine le_trans ?_ a1
    refine Nat.cast_le.2 ((allAt_le _ _ _ _ _ X P).trans ?_)
    rw [between_ex hs hn hl hb.1 hb.2 h3]
    have h12 : Ioo (spot (5 / 4) n b) (spot (5 / 4) n lam) ⊆
        Ioo (exp (log (spot (5 / 4) n b))) (exp (log (spot (5 / 4) n b) + ⌈V⌉₊)) := by
      rw [Real.exp_log (spot_pos _ _ _)]
      refine Ioo_subset_Ioo_right ?_
      rw [← Real.exp_log (spot_pos (5 / 4) n lam), Real.exp_le_exp]
      linarith [Nat.le_ceil V]
    classical
    rw [meets, meets]
    refine Finset.card_le_card fun e he => ?_
    simp only [meetBins, Finset.mem_filter] at he ⊢
    exact ⟨he.1, he.2.imp fun i hi => ⟨hi.1, h12 hi.2⟩⟩
  have h13 : lam * V * (avg (5 / 4) lam b (ρ 0) - η) ≤ lam * V * (8 * c / lam) := by
    have h14 : (far (5 / 4) (2 * lam) lam n - far (5 / 4) (2 * lam) b n) *
        (avg (5 / 4) lam b (ρ 0) - η) ≤ 8 * V * c := by
      have := mul_le_mul_of_nonneg_right hK1 hc0.le
      linarith [(abs_le.1 a2).1]
    rw [show lam * V * (8 * c / lam) = 8 * V * c by field_simp]
    rcases le_total 0 (avg (5 / 4) lam b (ρ 0) - η) with h15 | h15
    · exact (mul_le_mul_of_nonneg_right h5 h15).trans h14
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h15).trans (by positivity)
  have h16 := le_of_mul_le_mul_left h13 (by positivity)
  have h17 : 8 * c / lam = 8 * (C * 14 ^ (2 / 3 : ℝ)) * lam ^ (-(1 / 3) : ℝ) := by
    rw [hc, show (7 : ℝ) * (2 * lam) = 14 * lam by ring, Real.mul_rpow (by norm_num) hl.le,
      show (-(1 / 3) : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub_one hl.ne']
    ring
  linarith

end TameBins.Profile.Rho
