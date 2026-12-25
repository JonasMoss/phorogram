module

public import CantorBins.SlowWave
import Mathlib.Tactic

/-!
# One step of the construction

`step h β a u J` multiplies the slope `h` by `1 + a u(J x)` where `h ≤ β`, and changes nothing where
`h ≥ 2 β`. With `a = 1` the new slope is zero at most places where `h ≤ β`. With `a = 1 - ρ` it is
`ρ h` there. No intervals have to be named or divided.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins

/-- 1 up to 1 and 0 from 2 on. -/
def cut (s : ℝ) : ℝ := pos2 (1 - pos2 (s - 1))

theorem cut_nonneg (s : ℝ) : 0 ≤ cut s := pos2_nonneg _

theorem cut_le (s : ℝ) : cut s ≤ 1 := by
  refine (pos2_mono (y := 1) (by linarith [pos2_nonneg (s - 1)])).trans ?_
  rw [pos2_of_nonneg zero_le_one]; norm_num

theorem cut_one {s : ℝ} (h : s ≤ 1) : cut s = 1 := by
  rw [cut, pos2_of_nonpos (by linarith : s - 1 ≤ 0), sub_zero, pos2_of_nonneg zero_le_one, one_pow]

theorem cut_zero {s : ℝ} (h : 2 ≤ s) : cut s = 0 := by
  refine pos2_of_nonpos ?_
  rw [pos2_of_nonneg (by linarith)]
  nlinarith

/-- **The new slope.** -/
def step (h : ℝ → ℝ) (β a : ℝ) (u : ℝ → ℝ) (J : ℕ) (x : ℝ) : ℝ :=
  h x * (1 + a * (cut (h x / β) * u (J * x)))

variable {h u : ℝ → ℝ} {η M β a x : ℝ} {J : ℕ}

theorem Germs.cut (hg : Germs h) (β : ℝ) : Germs fun x => cut (h x / β) := by
  have h1 := (hg.mul (germs_const β⁻¹)).add (germs_const (-1))
  have h2 := ((h1.pos2.mul (germs_const (-1))).add (germs_const 1)).pos2
  have : (fun x => CantorBins.cut (h x / β)) =
      fun x => CantorBins.pos2 (CantorBins.pos2 (h x * β⁻¹ + -1) * -1 + 1) := by
    ext x; rw [CantorBins.cut]; ring_nf
  rwa [this]

theorem smooth_cut (hd : ContDiff ℝ 1 h) (β : ℝ) : ContDiff ℝ 1 fun x => cut (h x / β) :=
  contDiff_pos2.comp (contDiff_const.sub (contDiff_pos2.comp
    ((hd.div_const β).sub contDiff_const)))

theorem step_smooth (hu : Wave η u M) (hd : ContDiff ℝ 1 h) : ContDiff ℝ 1 (step h β a u J) :=
  hd.mul (contDiff_const.add (contDiff_const.mul ((smooth_cut hd β).mul
    (hu.smooth.comp (by fun_prop)))))

theorem step_germs (hu : Wave η u M) (hg : Germs h) : Germs (step h β a u J) :=
  hg.mul ((germs_const 1).add ((germs_const a).mul ((hg.cut β).mul (hu.germs J))))

/-- The factor lies above `1 - a`. -/
theorem step_ge (hu : Wave η u M) (ha : 0 ≤ a) (h0 : 0 ≤ h x) :
    (1 - a) * h x ≤ step h β a u J x := by
  have h1 := cut_nonneg (h x / β)
  have h2 := cut_le (h x / β)
  have h3 : -1 ≤ cut (h x / β) * u (J * x) := by nlinarith [hu.ge (J * x)]
  have h4 := mul_le_mul_of_nonneg_left h3 ha
  rw [step, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) h0

theorem step_frozen (hβ : 0 < β) (h1 : 2 * β ≤ h x) : step h β a u J x = h x := by
  rw [step, cut_zero ((le_div_iff₀ hβ).2 h1)]; ring

theorem step_low (hβ : 0 < β) (h1 : h x ≤ β) (h2 : u (J * x) = -1) :
    step h β a u J x = (1 - a) * h x := by
  rw [step, cut_one ((div_le_one hβ).2 h1), h2]; ring

theorem step_up (ha : 0 ≤ a) (h0 : 0 ≤ h x) (h1 : 0 ≤ u (J * x)) : h x ≤ step h β a u J x := by
  have := mul_nonneg ha (mul_nonneg (cut_nonneg (h x / β)) h1)
  exact le_mul_of_one_le_right h0 (by linarith)

/-- The changed part is small. -/
theorem part_le (hu : Wave η u M) (hβ : 0 < β) (h0 : 0 ≤ h x) :
    |h x * (cut (h x / β) * u (J * x))| ≤ 2 * β * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu.le 0)
  rcases le_total (2 * β) (h x) with h1 | h1
  · rw [cut_zero ((le_div_iff₀ hβ).2 h1), zero_mul, mul_zero, abs_zero]; positivity
  · rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (cut_nonneg _)]
    refine mul_le_mul h1 ?_ (mul_nonneg (cut_nonneg _) (abs_nonneg _)) (by positivity)
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le _)).trans (hu.le _)

theorem step_change (hu : Wave η u M) (hβ : 0 < β) (ha : 0 ≤ a) (ha1 : a ≤ 1) (h0 : 0 ≤ h x) :
    |step h β a u J x - h x| ≤ 2 * β * M := by
  rw [show step h β a u J x - h x = a * (h x * (cut (h x / β) * u (J * x))) by rw [step]; ring,
    abs_mul, abs_of_nonneg ha]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans (part_le hu hβ h0)

/-- **For large `J` the integrals of the slope change little.** -/
theorem step_prim (hu : Wave η u M) (hd : ContDiff ℝ 1 h) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ x ∈ Icc (0 : ℝ) 1,
      |prim (step h β a u J) x - prim h x| ≤ ε := by
  obtain ⟨J₀, hJ⟩ := wave_cancel hu (hd.mul (smooth_cut hd β)) hε
  refine ⟨J₀, fun J h1 a ha ha1 x hx => ?_⟩
  have h2 := hJ J h1 x hx
  have h3 : prim (step h β a u J) x - prim h x =
      a * ∫ t in (0 : ℝ)..x, h t * cut (h t / β) * u (J * t) := by
    rw [prim, prim, ← intervalIntegral.integral_sub
      ((step_smooth hu hd).continuous.intervalIntegrable _ _)
      (hd.continuous.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [step]; ring
  rw [h3, abs_mul, abs_of_nonneg ha]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans h2

/-- The two steps with `a = 1` and `a = 1 - ρ` are close if `ρ` is small. -/
theorem step_two (hu : Wave η u M) (hd : ContDiff ℝ 1 h) (h0 : ∀ x, 0 ≤ h x) (hβ : 0 < β) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : (∀ x, |step h β (1 - ρ) u J x - step h β 1 u J x| ≤ ρ * (2 * β * M)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |prim (step h β (1 - ρ) u J) x - prim (step h β 1 u J) x| ≤
        ρ * (2 * β * M) := by
  have h1 (x : ℝ) : |step h β (1 - ρ) u J x - step h β 1 u J x| ≤ ρ * (2 * β * M) := by
    rw [show step h β (1 - ρ) u J x - step h β 1 u J x =
      -(ρ * (h x * (cut (h x / β) * u (J * x)))) by simp only [step]; ring, abs_neg, abs_mul,
      abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_left (part_le hu hβ (h0 x)) hρ
  refine ⟨h1, fun x hx => ?_⟩
  rw [prim, prim, ← intervalIntegral.integral_sub
    ((step_smooth hu hd).continuous.intervalIntegrable _ _)
    ((step_smooth hu hd).continuous.intervalIntegrable _ _)]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
    (C := ρ * (2 * β * M)) (f := fun t => step h β (1 - ρ) u J t - step h β 1 u J t)
    fun t _ => h1 t
  rw [sub_zero, abs_of_nonneg hx.1] at h2
  exact h2.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (h1 0)) hx.2)

/-- Every interval that is not too short has a point where `u (J x)` is at the top of the bump. -/
theorem exists_top (hu : Wave η u M) (hJ : 1 ≤ J) {b c : ℝ} (hbc : 1 / (J : ℝ) ≤ c - b) :
    ∃ x ∈ Icc b c, 0 ≤ u (J * x) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  refine ⟨⌈b * J⌉ / J, ⟨(le_div_iff₀ hJ').2 (Int.le_ceil _), (div_le_iff₀ hJ').2 ?_⟩, ?_⟩
  · have h1 := (Int.ceil_lt_add_one (b * J)).le
    rw [div_le_iff₀ hJ'] at hbc
    linarith
  · rw [mul_div_cancel₀ _ hJ'.ne']
    have := hu.periodic.zsmul ⌈b * J⌉ 0
    rw [zero_add, zsmul_eq_mul, mul_one] at this
    rw [this]; exact hu.top

end CantorBins
