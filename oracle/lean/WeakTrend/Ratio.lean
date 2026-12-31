module

public import WeakTrend.TwoPoint
import Mathlib.Tactic

/-! # The best worst ratio of two risks

Two densities 1 ± b_n w that cannot be told apart, and two reference risks R_n, R'_n that are both
(D + o(1)) b_n². `ratio_tendsto`: the best worst ratio of the risk of an estimator to the reference
risk tends to ∫w²/D. The reference is the risk of an oracle, with free cuts or on a grid. -/

open MeasureTheory Set Finset Filter OracleCount.GeneralPilot
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {b R R' : ℕ → ℝ} {K D : ℝ} {w : ℝ → ℝ}

theorem weak_zero (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n => |b n|) atTop (𝓝 0) := by
  have h := hb.abs
  rw [abs_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hn))

theorem weak_sq (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ) * b n ^ 2) atTop (𝓝 0) := by
  have h := hb.pow 2
  rw [zero_pow two_ne_zero] at h
  exact h.congr fun n => by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- The error in the comparison of the two signs. -/
theorem sep_zero (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0)) (w : ℝ → ℝ) :
    Tendsto (fun n : ℕ => (1+b n ^ 2*power w)^n - 1) atTop (𝓝 0) := by
  have hp := power_nonneg w
  have h1 : Tendsto (fun n : ℕ => Real.exp ((n:ℝ) * (b n ^ 2*power w)) - 1) atTop (𝓝 0) := by
    have := (Real.continuous_exp.tendsto 0).comp (f := fun n : ℕ => (n:ℝ) * b n ^ 2 * power w)
      (by simpa using (weak_sq hb).mul_const (power w))
    refine (show Tendsto _ _ (𝓝 (Real.exp 0 - 1)) from this.sub_const 1).congr ?_ |>.trans (by simp)
    intro n; simp only [Function.comp, mul_assoc]
  refine squeeze_zero (fun n => sub_nonneg.mpr (one_le_pow₀ (by
    have : 0 ≤ b n ^ 2*power w := by positivity
    linarith))) (fun n => ?_) h1
  have h2 : 1 + b n ^ 2*power w ≤ Real.exp (b n ^ 2*power w) := by
    linarith [Real.add_one_le_exp (b n ^ 2*power w)]
  rw [Real.exp_natCast_mul]
  gcongr

/-- The worst ratio of the risk of an estimator to the reference risks R and R', over the densities
f and g. -/
def worst {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f g : ℝ → ℝ) (R R' : ℝ) {n : ℕ}
    (q : (Fin n → ℝ) → Ω → ℝ → ℝ) : ℝ≥0∞ :=
  max (estRisk P f q / ENNReal.ofReal R) (estRisk P g q / ENNReal.ofReal R')

theorem risk_bounds (h0 : ∀ n, b n ≠ 0) (hR : Tendsto (fun n => R n / b n ^ 2) atTop (𝓝 D))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, (D-η)*b n ^ 2 < R n ∧ R n < (D+η)*b n ^ 2 := by
  filter_upwards [hR.eventually_const_lt (show D-η < D by linarith),
    hR.eventually_lt_const (show D < D+η by linarith)] with n a1 a2
  have hb2 : 0 < b n ^ 2 := by have := h0 n; positivity
  exact ⟨(lt_div_iff₀ hb2).mp a1, (div_lt_iff₀ hb2).mp a2⟩

/-- **No estimator has a worst ratio below ∫w²/D - ε.** The bound is uniform over all estimators and
seeds. -/
theorem worst_lower (hh : Shape K w) (hw : 0 < power w) (hD : 0 < D) (h0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    (hR : Tendsto (fun n => R n / b n ^ 2) atTop (𝓝 D))
    (hR' : Tendsto (fun n => R' n / b n ^ 2) atTop (𝓝 D))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (q : (Fin n → ℝ) → Ω → ℝ → ℝ), Est q →
      ENNReal.ofReal (power w/D-ε) ≤ worst P (tilt w (b n)) (tilt w (-b n)) (R n) (R' n) q := by
  set S := power w
  have hS1 : 0 < S/D + 2*S := by positivity
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ η*(S/D + 2*S) ≤ ε*D :=
    ⟨min (1/4) (ε*D/(S/D + 2*S)), by positivity, min_le_left _ _, by
      rw [← le_div_iff₀ hS1]; exact min_le_right _ _⟩
  have hsmall : Tendsto (fun n => |b n| * K) atTop (𝓝 0) := by
    simpa using (weak_zero hb).mul_const K
  filter_upwards [risk_bounds h0 hR hη0, risk_bounds h0 hR' hη0,
    (sep_zero hb w).eventually_lt_const (sq_pos_of_pos hη0),
    hsmall.eventually_lt_const one_pos] with n h1 h1' h2 h3
  intro Ω _ P _ q hq
  have hb2 : 0 < b n ^ 2 := by have := h0 n; positivity
  have h4 := two_point (P := P) hh h3 hq hη0
  have h5 : ((1+b n ^ 2*S)^n - 1)/η ≤ η := by rw [div_le_iff₀ hη0, ← sq]; exact h2.le
  have key (f : ℝ → ℝ) (r : ℝ) (a2 : r < (D+η)*b n ^ 2)
      (h : ENNReal.ofReal (b n ^ 2*S*(1 - (((1+b n ^ 2*S)^n - 1)/η + η))) ≤ estRisk P f q) :
      ENNReal.ofReal (S/D-ε) ≤ estRisk P f q / ENNReal.ofReal r := by
    by_cases hr : 0 < r
    · rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hr).ne') (.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_mul' hr.le]
      refine (ENNReal.ofReal_le_ofReal ?_).trans h
      have a3 : b n ^ 2*S*(1-2*η) ≤ b n ^ 2*S*(1 - (((1+b n ^ 2*S)^n - 1)/η + η)) := by
        gcongr; linarith
      refine le_trans ?_ a3
      rcases le_total (S/D-ε) 0 with h6 | h6
      · exact (mul_nonpos_of_nonpos_of_nonneg h6 hr.le).trans
          (mul_nonneg (by positivity) (by linarith))
      · calc (S/D-ε)*r ≤ (S/D-ε)*((D+η)*b n ^ 2) := by gcongr
          _ = b n ^ 2*((S/D-ε)*(D+η)) := by ring
          _ ≤ b n ^ 2*(S*(1-2*η)) := by
            refine mul_le_mul_of_nonneg_left ?_ hb2.le
            have e : S/D*D = S := by field_simp
            nlinarith [mul_pos hε hη0]
          _ = _ := by ring
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hr)]
      have h7 : 0 < estRisk P f q := by
        refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) ?_)) h
        linarith
      rw [ENNReal.div_zero h7.ne']; exact le_top
  rcases le_max_iff.mp h4 with h | h
  · exact (key _ _ h1.2 h).trans (le_max_left _ _)
  · exact (key _ _ h1'.2 h).trans (le_max_right _ _)

/-- **One bin has a worst ratio at most ∫w²/D + ε.** -/
theorem worst_upper (hh : Shape K w) (hw : 0 < power w) (hD : 0 < D) (h0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    (hR : Tendsto (fun n => R n / b n ^ 2) atTop (𝓝 D))
    (hR' : Tendsto (fun n => R' n / b n ^ 2) atTop (𝓝 D))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P], worst P (tilt w (b n)) (tilt w (-b n)) (R n) (R' n)
        (fun (_ : Fin n → ℝ) _ _ => 1) ≤ ENNReal.ofReal (power w/D+ε) := by
  set S := power w
  have hS1 : 0 < S/D + ε := by positivity
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ D/2 ∧ η*(S/D + ε) ≤ ε*D :=
    ⟨min (D/2) (ε*D/(S/D + ε)), by positivity, min_le_left _ _, by
      rw [← le_div_iff₀ hS1]; exact min_le_right _ _⟩
  have hsmall : Tendsto (fun n => |b n| * K) atTop (𝓝 0) := by
    simpa using (weak_zero hb).mul_const K
  filter_upwards [risk_bounds h0 hR hη0, risk_bounds h0 hR' hη0,
    hsmall.eventually_lt_const one_pos] with n h1 h1' h3
  intro Ω _ P _
  have hb2 : 0 < b n ^ 2 := by have := h0 n; positivity
  have key (s r : ℝ) (h : |s| * K < 1) (hs2 : s^2 = b n ^ 2) (a1 : (D-η)*b n ^ 2 < r) :
      estRisk P (tilt w s) (fun (_ : Fin n → ℝ) _ _ => 1) / ENNReal.ofReal r ≤
        ENNReal.ofReal (S/D+ε) := by
    have hr : 0 < r := lt_trans (mul_pos (by linarith) hb2) a1
    rw [one_risk hh h, ← ENNReal.ofReal_div_of_pos hr, hs2]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr).mpr ?_)
    have e : S/D*D = S := by field_simp
    calc b n ^ 2*S ≤ b n ^ 2*((S/D+ε)*(D-η)) := by gcongr; nlinarith
      _ = (S/D+ε)*((D-η)*b n ^ 2) := by ring
      _ ≤ _ := by gcongr
  exact max_le (key _ _ h3 rfl h1.1) (key _ _ (by rwa [abs_neg]) (neg_sq _) h1'.1)

/-- **The best worst ratio over all estimators tends to ∫w²/D.** -/
theorem ratio_tendsto (hh : Shape K w) (hw : 0 < power w) (hD : 0 < D) (h0 : ∀ n, b n ≠ 0)
    (hb : Tendsto (fun n : ℕ => √(n:ℝ) * b n) atTop (𝓝 0))
    (hR : Tendsto (fun n => R n / b n ^ 2) atTop (𝓝 D))
    (hR' : Tendsto (fun n => R' n / b n ^ 2) atTop (𝓝 D))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    Tendsto (fun n => ⨅ q : {q : (Fin n → ℝ) → Ω → ℝ → ℝ // Est q},
      worst P (tilt w (b n)) (tilt w (-b n)) (R n) (R' n) q.1)
      atTop (𝓝 (ENNReal.ofReal (power w/D))) := by
  have hc : Tendsto (fun ε : ℝ => ENNReal.ofReal (power w/D-ε)) (𝓝 0)
      (𝓝 (ENNReal.ofReal (power w/D))) :=
    ENNReal.tendsto_ofReal (by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_sub (power w/D))
  have hc' : Tendsto (fun ε : ℝ => ENNReal.ofReal (power w/D+ε)) (𝓝 0)
      (𝓝 (ENNReal.ofReal (power w/D))) :=
    ENNReal.tendsto_ofReal (by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_add (power w/D))
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ε, h1, h2⟩ := (((hc.mono_left nhdsWithin_le_nhds).eventually_const_lt ha).and hp).exists
    filter_upwards [worst_lower hh hw hD h0 hb hR hR' h2] with n h3
    exact h1.trans_le (le_iInf fun q => h3 Ω P q.1 q.2)
  · obtain ⟨ε, h1, h2⟩ := (((hc'.mono_left nhdsWithin_le_nhds).eventually_lt_const ha).and hp).exists
    filter_upwards [worst_upper hh hw hD h0 hb hR hR' h2] with n h3
    exact ((iInf_le _ ⟨fun _ _ _ => 1, measurable_const⟩).trans (h3 Ω P)).trans_lt h1

end OracleCount.WeakTrend
