module

public import Tolerance.Levels
public import Tolerance.NetFit
public import Tolerance.Moves
import Mathlib.Tactic

/-! # One interval

`window_step`: if a partition has many up-crossings in the steep pieces of an interval and few
bins, then new knots lower its loss by a constant times √(T/h) h³. The window length h is any
sequence with T h → 0 and n h ≥ 1792². The constants do not depend on the allowed probability δ of
failure. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk SharpCount Threshold

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T lo hi l r : ℝ}

/-- Markov's inequality and an almost sure statement, as one measurable event. -/
theorem good_set {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℝ} {δ a : ℝ} (h0 : ∀ X, 0 ≤ V X) (hi : Integrable V μ) (hV : ∫ X, V X ∂μ ≤ δ*a)
    (ha : 0 < a) {P : Ω → Prop} (hP : ∀ᵐ X ∂μ, P X) :
    ∃ E, MeasurableSet E ∧ μ.real Eᶜ ≤ δ ∧ ∀ X ∈ E, P X ∧ V X ≤ a := by
  refine ⟨(toMeasurable μ {X | ¬ (P X ∧ V X ≤ a)})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_,
    fun X hX => ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]
    have h1 : μ.real {X | ¬ (P X ∧ V X ≤ a)} ≤ μ.real {X | 1*a ≤ V X} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hP] with X hX hX'
      have h2 : ¬ (P X ∧ V X ≤ a) := hX'
      change 1*a ≤ V X
      rw [one_mul]
      by_contra! h3
      exact h2 ⟨hX, h3.le⟩
    have h2 := markov_scale (s := 1) (Eventually.of_forall h0) hi hV ha one_pos
    rw [div_one] at h2
    exact h1.trans h2
  · by_contra h
    exact hX (subset_toMeasurable _ _ h)

/-- The fitted count moves little in a short cell. -/
theorem fit_cell (hD : Dens f g) (hB : FreePartition B) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (sp : Spot f lo hi l r) {E η : ℝ}
    (hE : HasEnergyOn (timeCurve f X B T) (prim f l) (prim f r) E) (hη : n*(E*η) ≤ 1) {y z : ℝ}
    (hz : z ∈ Icc l r) (hy : y ∈ Icc l r) (hzy : z ≤ y) (ht : prim f y - prim f z ≤ η) :
    |fitAt f X B y - fitAt f X B z| ≤ 1 := by
  rcases hzy.eq_or_lt with h | h
  · subst h; simp
  have h1 := (hD.lt_iff' (sp.fpos hz)).mpr h
  have h2 := hE.increment (hD.mono hz.1) h1 (hD.mono hy.2)
  rw [← fit_curve hD hB hT hn (Icc_subset_Icc sp.left sp.right hy) (sp.fpos hy),
    ← fit_curve hD hB hT hn (Icc_subset_Icc sp.left sp.right hz) (sp.fpos hz), ← mul_sub]
  refine abs_le_one_iff_mul_self_le_one.mpr ?_
  rw [← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine le_trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (Nat.cast_nonneg n)) hη
  exact mul_le_mul_of_nonneg_left ht hE.nonneg

/-- The numerical end of the argument: many near observations give many patterns. -/
theorem many_patterns {p₀ c₃ ε Y Z lam near ν pat κ : ℝ} (hp : 0 < p₀) (hp1 : p₀ ≤ 1)
    (hc : 0 < c₃) (hε : ε = p₀*c₃/96) (hY : 0 < Y) (hl : 1 ≤ lam) (hpat : 0 ≤ pat)
    (hκ : κ ≤ 2*ε*Y) (hZ : Z ≤ ε*Y) (h1 : c₃/2*(lam*Y) ≤ near) (h2 : near ≤ 2*lam*ν + κ + Z)
    (h3 : p₀/2*ν ≤ log 2*pat + κ + Z) : p₀*c₃/32*Y ≤ pat := by
  have e1 : κ + Z ≤ c₃/32*Y := by
    have : p₀*c₃/96*Y ≤ c₃/96*Y := by gcongr; exact mul_le_of_le_one_left hc.le hp1
    rw [hε] at hκ hZ; linarith
  have e2 : c₃/32*Y ≤ c₃/32*(lam*Y) := by
    gcongr; exact le_mul_of_one_le_left hY.le hl
  have e3 : lam*(c₃/8*Y) ≤ lam*ν := by
    have : 0 ≤ lam*(c₃*Y) := by positivity
    linarith
  have e4 : c₃/8*Y ≤ ν := le_of_mul_le_mul_left e3 (by linarith)
  have e5 : log 2*pat ≤ 1*pat := by
    gcongr
    linarith [Real.log_two_lt_d9]
  have e6 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ p₀/2)
  rw [hε] at hκ hZ
  linarith

/-- The conditions on n for one interval. -/
theorem eventually_conditions {h : ℕ → ℝ} (hh : ∀ᶠ n : ℕ in atTop, 0 < h n ∧ 1792^2 ≤ n*h n)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*h n) atTop (𝓝 0)) {w₀ T₀ ε κ D : ℝ} (hw₀ : 0 < w₀)
    (hε : 0 < ε) (hκ : 0 < κ) (hD : 1 ≤ D) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < h n ∧
      1792^2 ≤ n*h n ∧ (n:ℝ)^(1/3:ℝ)*h n ≤ w₀ ∧ 1 ≤ (n:ℝ)^(1/3:ℝ) ∧ T₀ ≤ (n:ℝ)^(1/3:ℝ) ∧
      log (36+4*(n:ℝ)^2) ≤ ε*(n:ℝ)^(1/3:ℝ) ∧
      2*(1+log (D*√n)) ≤ κ*(n:ℝ)^(1/3:ℝ) := by
  have h1 : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  filter_upwards [hh, hw.eventually_le_const hw₀, large_root 1, large_root T₀,
    eventually_gt_atTop 0, h1.eventually_le_const (show 0 < min (ε/4) (κ/4) by positivity),
    large_root (2*log 40/ε), large_root (4*(1+log D)/κ)] with n ⟨a1, a2⟩ a3 a4 a5 a6 a7 a8 a9
  have hn : (1:ℝ) ≤ n := by exact_mod_cast a6
  have hn0 : (0:ℝ) < n := by linarith
  set T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by linarith
  rw [div_le_iff₀ hT] at a7
  rw [div_le_iff₀' hε] at a8
  rw [div_le_iff₀' hκ] at a9
  have b1 : log (n:ℝ) ≤ ε/4*T := a7.trans (by gcongr; exact min_le_left _ _)
  have b2 : log (n:ℝ) ≤ κ/4*T := a7.trans (by gcongr; exact min_le_right _ _)
  refine ⟨a6, a1, a2, a3, a4, a5, ?_, ?_⟩
  · have : log (36+4*(n:ℝ)^2) ≤ log (40*(n:ℝ)^2) := by
      refine Real.log_le_log (by positivity) ?_
      nlinarith [one_le_pow₀ hn (n := 2)]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    push_cast at this
    linarith
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hn0.le]
    have : 0 ≤ κ*T := by positivity
    linarith

end OracleCount.Tolerance
