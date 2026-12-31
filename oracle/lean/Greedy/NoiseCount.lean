import Greedy.NoisePeak
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Calm peaks are rarer than cuts

With M allowed cuts per unit of length, `peak_rare` says that M log M times the probability of a calm
two-sided peak at a fixed time tends to zero. A path below a line on both sides has probability of
order 1/M up to powers of log M and e^√(log M). Calmness on log M scales gives exp(-c (log M)^(7/8)).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace GrownNoise

/-- Number of steps on each side. -/
def steps (M : ℝ) : ℕ := ⌊M / Real.log M⌋₊
/-- The first step at which the path is asked to be calm. -/
def first (M : ℝ) : ℕ := ⌈√M⌉₊
/-- Number of scales. -/
def blocks (M : ℝ) : ℕ := Nat.log 4 (steps M / first M)
/-- The slope that is allowed at a peak. -/
def slope (M : ℝ) : ℝ := √(Real.log M / M)
/-- How calm the path has to be. -/
def calm (C M : ℝ) : ℝ := √(Real.log (Real.log M)) / 8 + C

/-- The scales fit, and there are at least (log M)/8 of them. -/
theorem scales : ∃ L : ℝ, ∀ M : ℝ, L ≤ Real.log M → 0 < M →
    0 < first M ∧ first M * 4^blocks M ≤ steps M ∧ Real.log M / 8 ≤ blocks M ∧
      M / Real.log M / 2 ≤ steps M ∧ (steps M:ℝ) ≤ M / Real.log M ∧ 0 < steps M := by
  have h1 : ∀ᶠ l : ℝ in atTop, 8 * Real.exp 2 * l ≤ Real.exp (l/4) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_div_const (show (0:ℝ) < 4 by norm_num))).eventually_le_const
      (show (0:ℝ) < 1/(32 * Real.exp 2) by positivity)
    filter_upwards [h] with l hl
    simp only [Function.comp, id, pow_one, Real.exp_neg] at hl
    rw [← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)] at hl
    linarith
  obtain ⟨L, hL⟩ := eventually_atTop.mp h1
  refine ⟨max L 4, fun M hM hM0 => ?_⟩
  set l := Real.log M with hl
  have h4 : 4 ≤ l := (le_max_right _ _).trans hM
  have hexp := hL l ((le_max_left _ _).trans hM)
  have hl0 : 0 < l := by linarith
  have eM : M = Real.exp l := (Real.exp_log hM0).symm
  obtain ⟨r, hr0, hr⟩ : ∃ r, 0 < r ∧ r = Real.exp (l/2) := ⟨_, Real.exp_pos _, rfl⟩
  have hrM : √M = r := by
    rw [eM, hr, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have hr2 : M = r * r := by rw [← hrM, Real.mul_self_sqrt hM0.le]
  have e1 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have e4 : Real.exp (l/4) ≤ r := by rw [hr]; exact Real.exp_le_exp.mpr (by linarith)
  have hrl : 8 * l ≤ r := by nlinarith
  have hf0 : 0 < first M := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hM0)
  have hf1 : (first M:ℝ) ≤ 2 * r := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg M)
    rw [hrM] at this
    have e : (first M:ℝ) = (⌈√M⌉₊:ℝ) := rfl
    rw [e, hrM]; linarith
  have hq0 : 0 ≤ M / l := by positivity
  have hq : 2 ≤ M / l := by rw [le_div_iff₀ hl0, hr2]; nlinarith
  have hs1 : (steps M:ℝ) ≤ M / l := Nat.floor_le hq0
  have hs2 : M / l / 2 ≤ steps M := by
    have : M / l < (steps M:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hfs : first M ≤ steps M := by
    have : (first M:ℝ) ≤ steps M := by
      refine hf1.trans (le_trans ?_ hs2)
      rw [div_div, le_div_iff₀ (by positivity), hr2]; nlinarith
    exact_mod_cast this
  have hdiv : steps M / first M ≠ 0 := (Nat.div_pos hfs hf0).ne'
  refine ⟨hf0, ?_, ?_, hs2, hs1, by omega⟩
  · exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 4 hdiv)).trans (Nat.mul_div_le _ _)
  · by_contra hn
    push Not at hn
    have h5 : steps M < first M * 4^(blocks M + 1) := by
      have h6 : steps M / first M < 4^(blocks M + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hf0).mp h6
    have h7 : (steps M:ℝ) < first M * 4^(blocks M + 1) := by exact_mod_cast h5
    have h8 : (4:ℝ)^(blocks M + 1) ≤ Real.exp 2 * Real.exp (l/4) := by
      have : (4:ℝ) ≤ Real.exp 2 := by
        have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)
        norm_num at this; linarith
      calc (4:ℝ)^(blocks M + 1) ≤ (Real.exp 2)^(blocks M + 1) := by gcongr
        _ = Real.exp (2 * (blocks M + 1)) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
        _ ≤ Real.exp (2 + l/4) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := Real.exp_add _ _
    have h9 : (steps M:ℝ) < 2 * r * (Real.exp 2 * Real.exp (l/4)) :=
      h7.trans_le (mul_le_mul hf1 h8 (by positivity) (by positivity))
    have h10 := hs2.trans h9.le
    rw [div_div, div_le_iff₀ (by positivity), hr2] at h10
    have e5 : r = Real.exp (l/4) * Real.exp (l/4) := by rw [hr, ← Real.exp_add]; ring_nf
    have h11 : r ≤ 4 * Real.exp 2 * Real.exp (l/4) * l := by
      refine le_of_mul_le_mul_left ?_ hr0
      linarith
    rw [e5] at h11
    have h12 : Real.exp (l/4) ≤ 4 * Real.exp 2 * l := by
      refine le_of_mul_le_mul_left ?_ (Real.exp_pos (l/4))
      linarith
    have := mul_pos (Real.exp_pos 2) hl0
    linarith

/-- The final comparison, with y = (log M)^(1/8). -/
theorem power_exp (D p : ℝ) (hp : 0 < p) {η : ℝ} (hη : 0 < η) : ∀ᶠ y : ℝ in atTop,
    D * y^24 * Real.exp (4*y^4) * Real.exp (-(p*y^7)) ≤ η := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 24).const_mul |D|).eventually_le_const
    (show |D| * 0 < η by simpa using hη)
  filter_upwards [h, eventually_ge_atTop 1, eventually_ge_atTop (5/p)] with y hy h1 h2
  rw [div_le_iff₀ hp] at h2
  have h3 : 4*y^4 + -(p*y^7) ≤ -y := by
    have a1 : y ≤ y^4 := le_self_pow₀ h1 (by norm_num)
    have a2 : y ≤ y^3 := le_self_pow₀ h1 (by norm_num)
    have a3 : 5 * y^4 ≤ p * y^3 * y^4 := mul_le_mul_of_nonneg_right
      (by nlinarith) (by positivity)
    have a4 : p * y^3 * y^4 = p*y^7 := by ring
    linarith
  rw [mul_assoc, ← Real.exp_add]
  refine le_trans ?_ hy
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity))
    (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (by positivity)

/-- The chance of staying below the line on one side. -/
theorem below_prob {a₀ : ℝ} (ha : 0 ≤ a₀) : ∃ (D L : ℝ), 0 ≤ D ∧ ∀ M : ℝ, L ≤ Real.log M → 0 < M →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal X P →
      P.real {ω | walk X ω ∈ Below (steps M) (a₀ * √(Real.log M)) (slope M)} ≤
        D * Real.log M * Real.exp (2 * √(Real.log M)) / √M := by
  obtain ⟨L, hL⟩ := scales
  refine ⟨Real.exp 1 * (2*(a₀+4) + 3), max L 1, by positivity, fun M hM hM0 Ω _ P X hX => ?_⟩
  obtain ⟨-, -, -, hs2, hs1, hN⟩ := hL M ((le_max_left _ _).trans hM) hM0
  set l := Real.log M with hl
  have h1 : 1 ≤ l := (le_max_right _ _).trans hM
  have hl0 : 0 < l := by linarith
  have hN' : (0:ℝ) < steps M := by exact_mod_cast hN
  have hM1 : 1 ≤ M := by
    rw [← Real.exp_log hM0]; exact Real.one_le_exp (by rw [← hl]; linarith)
  have hθ : slope M * √(steps M:ℝ) ≤ 1 := by
    rw [slope, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_one.mpr ?_
    calc l / M * steps M ≤ l / M * (M / l) := by gcongr
      _ = 1 := by field_simp
  have b1 := below_drift hX hN (a := a₀ * √l) (b := 1 + 2*√l) (Real.sqrt_nonneg _) hθ
    (by linarith [Real.sqrt_nonneg l])
  have b2 := below_flat hX hN (a := a₀ * √l) (b := 2*√l) (by positivity) (by positivity)
  have hsq : √l * √l = l := Real.mul_self_sqrt hl0.le
  have e1 : Real.exp (-(2*√l)^2/2) = 1/M^2 := by
    have : -(2*√l)^2/2 = -(l + l) := by nlinarith
    rw [this, Real.exp_neg, Real.exp_add, hl, Real.exp_log hM0, one_div, sq]
  have e2 : (1 + 2*√l - 1) = 2*√l := by ring
  rw [e2, e1] at b1
  rw [e1] at b2
  have hr0 : 0 < √M := Real.sqrt_pos.mpr hM0
  have hr1 : 1 ≤ √M := Real.one_le_sqrt.mpr hM1
  have hrr : √M * √M = M := Real.mul_self_sqrt hM0.le
  have b3 : (a₀ * √l + 2*(2*√l)) / √(steps M:ℝ) ≤ 2*(a₀+4)*l / √M := by
    have h2 : √M / (2 * √l) ≤ √(steps M:ℝ) := by
      refine Real.le_sqrt_of_sq_le ((le_of_eq ?_).trans
        ((show M / l / 4 ≤ M / l / 2 by gcongr; norm_num).trans hs2))
      rw [div_pow, mul_pow, Real.sq_sqrt hM0.le, Real.sq_sqrt hl0.le]; field_simp; norm_num
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN') hr0]
    calc _ = 2 * (a₀ + 4) * l * (√M / (2 * √l)) := by
          rw [← mul_div_assoc, eq_div_iff (by positivity)]
          calc _ = 2 * (a₀+4) * (√l * √l) * √M := by ring
            _ = _ := by rw [hsq]
      _ ≤ _ := by gcongr
  have b4 : (steps M:ℝ) * (2 * (1/M^2)) ≤ 2 / √M := by
    have : (steps M:ℝ) ≤ M := hs1.trans (div_le_self hM0.le h1)
    calc _ ≤ M * (2 * (1/M^2)) := by gcongr
      _ = 2 / M := by field_simp
      _ ≤ _ := by
        refine div_le_div_of_nonneg_left zero_le_two hr0 ?_
        nlinarith
  have b5 : 1/M^2 ≤ Real.exp (1 + 2*√l) * (1 / √M) := by
    have a1 : 1/M^2 ≤ 1/√M := by
      refine div_le_div_of_nonneg_left zero_le_one hr0 ?_
      nlinarith
    have a2 : 1 ≤ Real.exp (1 + 2*√l) := Real.one_le_exp (by positivity)
    exact a1.trans (le_mul_of_one_le_left (by positivity) a2)
  calc _ ≤ Real.exp (1 + 2*√l) * (2*(a₀+4)*l / √M + 2 / √M) +
        Real.exp (1 + 2*√l) * (1 / √M) := by
        refine b1.trans (add_le_add (mul_le_mul_of_nonneg_left (b2.trans (add_le_add b3 b4))
          (Real.exp_pos _).le) b5)
    _ = Real.exp (1 + 2*√l) * (2*(a₀+4)*l + 3) / √M := by ring
    _ ≤ Real.exp (1 + 2*√l) * ((2*(a₀+4) + 3)*l) / √M := by gcongr; nlinarith
    _ = _ := by rw [Real.exp_add]; ring

/-- **Calm peaks are rare.** -/
theorem peak_rare {a₀ C : ℝ} (ha : 0 ≤ a₀) (hC : 0 ≤ C) {η : ℝ} (hη : 0 < η) : ∃ L : ℝ, ∀ M : ℝ,
    L ≤ Real.log M → 0 < M → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ},
      IsPreBrownianReal X P → ∀ k : ℕ, steps M ≤ k →
        M * Real.log M * P.real {ω | Peak (steps M) (first M) (blocks M) (a₀ * √(Real.log M))
          (slope M) (calm C M) (before X k ω) (after X k ω)} ≤ η := by
  obtain ⟨L₁, h₁⟩ := scales
  obtain ⟨D, L₂, hD, h₂⟩ := below_prob ha
  obtain ⟨p, hp, h₃⟩ := tail_lower
  set p' := p * Real.exp (-(8*C^2)) / 8
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (power_exp (2*D^2) p' (by positivity) hη)
  refine ⟨max (max L₁ L₂) (max 1 (max Y 1 ^ 8)), fun M hM hM0 Ω _ P X hX k hk => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := hM
  obtain ⟨s1, s2, s3, -, -, -⟩ := h₁ M m1 hM0
  set l := Real.log M
  have hl0 : 0 < l := by linarith
  obtain ⟨y, hy0, hyl, hyY, hylog⟩ : ∃ y : ℝ, 0 < y ∧ y^8 = l ∧ Y ≤ y ∧
      Real.exp (-(Real.log l / 8)) = 1 / y := by
    have e : (Real.exp (Real.log l / 8))^8 = l := by
      rw [← Real.exp_natCast_mul]; push_cast
      rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0), Real.exp_log hl0]
    refine ⟨Real.exp (Real.log l / 8), Real.exp_pos _, e, (le_max_left Y 1).trans ?_, ?_⟩
    · exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (Real.exp_pos _).le (by rw [e]; exact m4)
    · rw [Real.exp_neg, one_div]
  have hc0 : 0 ≤ calm C M := by unfold calm; positivity
  have h4 := peak_prob hX hk s1 s2 hc0 (s := D * l * Real.exp (2*√l) / √M)
    fun Z hZ => h₂ M m2 hM0 hZ
  set δ := γ.real (Iio (-(2*calm C M)))
  have hδ1 : δ ≤ 1 := measureReal_le_one
  have hδ : p * Real.exp (-(8*C^2)) / y ≤ δ := by
    refine le_trans ?_ (h₃ (2*calm C M) (by positivity))
    have hll : 0 ≤ Real.log l := Real.log_nonneg m3
    have e1 : (2*calm C M)^2 ≤ Real.log l / 8 + 8*C^2 := by
      have e2 : √(Real.log l) ^ 2 = Real.log l := Real.sq_sqrt hll
      have e3 : calm C M = √(Real.log l) / 8 + C := rfl
      rw [e3]
      nlinarith [sq_nonneg (√(Real.log l) / 8 - C)]
    calc _ = p * (Real.exp (-(8*C^2)) * Real.exp (-(Real.log l / 8))) := by rw [hylog]; ring
      _ = p * Real.exp (-(Real.log l / 8 + 8*C^2)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr
  have hq : (1 - δ)^blocks M ≤ Real.exp (-(p' * y^7)) := by
    have a1 : (1-δ)^blocks M ≤ (Real.exp (-δ))^blocks M :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) _
    refine a1.trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have a2 : p' * y^7 = (l/8) * (p * Real.exp (-(8*C^2)) / y) := by
      rw [← hyl]; simp only [p']; field_simp
    have a3 : (l/8) * (p * Real.exp (-(8*C^2)) / y) ≤ blocks M * δ :=
      mul_le_mul s3 hδ (by positivity) (by positivity)
    linarith
  have hsl : √l = y^4 := by
    rw [← hyl, show y^8 = (y^4)^2 by ring, Real.sqrt_sq (by positivity)]
  have hrr : √M ^ 2 = M := Real.sq_sqrt hM0.le
  refine le_trans ?_ (hY y hyY)
  calc _ ≤ M * l * (2 * ((1 - δ)^blocks M * (D * l * Real.exp (2*√l) / √M)^2)) := by gcongr
    _ ≤ M * l * (2 * (Real.exp (-(p' * y^7)) * (D * l * Real.exp (2*√l) / √M)^2)) := by gcongr
    _ = 2*D^2 * l^3 * (Real.exp (2*√l) * Real.exp (2*√l)) * Real.exp (-(p' * y^7)) := by
      rw [div_pow, hrr]; field_simp
    _ = _ := by rw [← Real.exp_add, hsl, ← hyl]; ring_nf

end GrownNoise
