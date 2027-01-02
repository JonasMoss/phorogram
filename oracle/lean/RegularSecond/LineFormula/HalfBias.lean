module

public import RegularSecond.LineFormula.Main
public import RegularSecond.LineSpline.Variation
public import RegularSecond.LineSpline.Reduce

/-! # The bias under (S)

The L²-modulus of f' is O(δ^{1/2}), so the bias of f' is O(h), and that of f is Ah²/12+O(h^{5/2}). -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineH1
open LineFormula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- The bias of f'. -/
theorem bias_half (hs : HalfSmooth Ω f') : ∃ C > (0:ℝ), ∀ h a, Fits Ω h a → h ≤ 1 →
    bias f' h a ≤ C * h := by
  obtain ⟨U, P⟩ : ∃ U, LineSpline.Pair Ω U := by
    rcases hΩ with rfl | rfl
    · exact ⟨univ, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨Ioi 0, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨v, C, D, hv⟩ := LineSpline.exists_dens P hf hs
  have hC := D.mod.pos
  refine ⟨2 * C + 1, by positivity, fun h a H h1 => ?_⟩
  have hh := H.1
  have e1 : bias f' h a = bias v h a := by
    have hm (j) : RegularSecond.mass f' h a j = RegularSecond.mass v h a j :=
      integral_congr_ae (ae_restrict_of_ae (hv.mono fun x hx => hx.symm))
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    simp only [avg, hx, hm]
  have key : bias v h a ≤ 2 * C * h := by
    rcases H.2 with hU | rfl
    · have hU' : U = univ := by
        rcases P with h | h
        · exact h.2
        · have h1 : (-1:ℝ) ∈ Ici (0:ℝ) := h.1 ▸ hU ▸ mem_univ _
          norm_num at h1
      subst hU'
      have M : LineSpline.Mod univ (fun x => v (x + a)) C 1 :=
        ⟨D.mod.meas.comp (measurable_id.add_const a), LineSpline.shift_memLp D.mod.sq a,
          fun x hx => absurd trivial hx, hC, fun t ht => by
            have h2 := D.mod.shift t ht
            rw [setIntegral_univ] at h2 ⊢
            rw [← integral_add_right_eq_self (fun x => (v (x + t) - v x) ^ 2) a] at h2
            refine le_of_eq_of_le (integral_congr_ae (.of_forall fun x => ?_)) h2
            simp only [add_right_comm]⟩
      refine le_of_eq_of_le ?_ (M.var (.inl rfl) hh h1)
      have hb (x : ℝ) : bin h a (x + a) = bin h 0 x := by unfold bin; simp
      have hm (j : ℤ) : RegularSecond.mass v h a j = RegularSecond.mass (fun x => v (x + a)) h 0 j := by
        unfold RegularSecond.mass cell
        rw [← intervalIntegral.integral_of_le (by nlinarith),
          ← intervalIntegral.integral_of_le (by nlinarith),
          intervalIntegral.integral_comp_add_right (f := v) a]
        congr 1 <;> ring
      rw [bias, ← integral_add_right_eq_self _ a]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [LineSpline.dev, avg, hb, hm]
    · exact D.mod.var D.dom hh h1
  rw [e1]; linarith

/-- **The risk under (S)**, up to an error of order $\sqrt{m_0}/n$. -/
theorem risk_half (hs : HalfSmooth Ω f') : ∃ W > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ h a, Fits Ω h a →
    |1 / h - lineCount f' n| ≤ lineCount f' n / 2 →
      |risk f n h a - smooth (lineCount f' n) n (1 / h)| ≤ W * (√(lineCount f' n) / n) := by
  obtain ⟨C, hC, hb⟩ := bias_half hΩ hf hs
  obtain ⟨C₀, hC₀, hcube⟩ := cube_le hΩ hf
  have hA := slope_pos hΩ hf
  have hQ := sq_pos hf
  have hc3 := count_cube hΩ hf
  set A := ∫ x, f' x ^ 2
  set Q := ∫ x, f x ^ 2 with hQd
  refine ⟨8 * (A + 3 * C) * C₀⁻¹ + Q, by positivity, ?_⟩
  filter_upwards [scale_facts hΩ hf 2] with n ⟨hn, hb1, hb2, _, _⟩ h a H hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcu := hcube n
  have hc3 := hc3 n
  set b := lineCount f' n
  have hb0 : 0 < b := by linarith
  have hh := H.1
  have hw := abs_le.mp hw
  have x1 : b / 2 ≤ 1 / h := by linarith [hw.1]
  have h2 : h ≤ 2 / b := by
    rw [le_div_iff₀ hb0]
    have := mul_le_mul_of_nonneg_left x1 hh.le
    rw [mul_one_div_cancel hh.ne'] at this; linarith
  have h1 : h ≤ 1 := h2.trans (by rw [div_le_one hb0]; exact hb2)
  have hs0 : 0 < √h := sqrt_pos.mpr hh
  have hss : √h * √h = h := mul_self_sqrt hh.le
  have hs1 : √h ≤ 1 := sqrt_le_one.mpr h1
  have k1 := bias_expand hΩ hf H hs0
  have k2 := hb h a H h1
  have k0 := bias_nonneg f' h a
  have k3 : |bias f h a - h ^ 2 / 12 * A| ≤ (A + 3 * C) * (h ^ 2 * √h) := by
    refine k1.trans ?_
    have : (2 + 1 / √h) * (h ^ 2 * bias f' h a) ≤ 3 * C * (h ^ 2 * √h) := by
      calc _ ≤ (1 / √h + 1 / √h + 1 / √h) * (h ^ 2 * (C * h)) := by
            have : 1 ≤ 1 / √h := (one_le_div hs0).mpr hs1
            gcongr; linarith
        _ = 3 * C * (h ^ 2 * (h / √h)) := by ring
        _ = _ := by rw [show h / √h = √h by rw [div_eq_iff hs0.ne', hss]]
    linarith
  have k4 : h ^ 2 * √h ≤ 8 * C₀⁻¹ * (√b / n) := by
    have a1 : √h ≤ 2 / √b := by
      calc √h ≤ √(4 / b) := sqrt_le_sqrt (h2.trans (by gcongr; norm_num))
        _ = 2 / √b := by
            rw [sqrt_div (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    have hsb : √b * √b = b := mul_self_sqrt hb0.le
    have hsb0 : 0 < √b := by positivity
    calc _ ≤ (2 / b) ^ 2 * (2 / √b) := by gcongr
      _ = 8 * √b / b ^ 3 := by field_simp; nlinarith
      _ = _ := by rw [hcu]; field_simp
  have e1 : h ^ 2 / 12 * A = b ^ 3 / (2 * (1 / h) ^ 2 * n) := by rw [hc3]; field_simp; norm_num
  rw [e1] at k3
  have e2 : risk f n h a - smooth b n (1 / h) =
      (bias f h a - b ^ 3 / (2 * (1 / h) ^ 2 * n)) - (Q - bias f h a) / n := by
    rw [risk_bias hΩ hf hh hn, smooth, ← hQd]; ring
  have k5 : 0 ≤ (Q - bias f h a) / n ∧ (Q - bias f h a) / n ≤ Q * (√b / n) := by
    have b1 : bias f h a ≤ Q := bias_le_sq' hh hf.sq
    have b2 := bias_nonneg f h a
    refine ⟨div_nonneg (by linarith) hn'.le, ?_⟩
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    exact (by linarith : Q - bias f h a ≤ Q).trans (le_mul_of_one_le_right hQ.le (one_le_sqrt.mpr hb1.le))
  rw [e2]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg k5.1]
  have : (A + 3 * C) * (h ^ 2 * √h) ≤ (A + 3 * C) * (8 * C₀⁻¹ * (√b / n)) := by gcongr
  linarith [k5.2]

end LineH1
end OracleCount.RegularSecond
