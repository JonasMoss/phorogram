module

public import TwoNormal.HalfHits
public import TwoNormal.HalfCond
public import TwoNormal.Interface
import Mathlib.Tactic

/-!
# The zone around the bump

`Zoned n p`: the bump lies in the zone. Then the zone has the probability `2 * reach n p`, the law
to the left and to the right of it is uniform, and the law in the zone, scaled to the width of the
bump, is `zoneLaw n`. It does not depend on `p`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins
open OracleCount (iidLaw inside sub)
open TameBins.FlatPiece (uniformLaw Restricts)

variable {n : ℕ} {p : ℝ}

/-- The bump is low and lies in the zone, and the zone lies in the interval. -/
structure Zoned (n : ℕ) (p : ℝ) : Prop where
  pos : 0 < p
  le_one : p ≤ 1
  width : 0 < θ n
  small : θ n < 1
  mass : 1 ≤ n * θ n
  half : reach n p < 1 / 2

theorem bump_abs (x : ℝ) : |Bumps.bump x| ≤ 1 := by
  by_cases h : x ∈ Ioo (0 : ℝ) 1
  · have g (y : ℝ) : 0 ≤ expNegInvGlue y ∧ expNegInvGlue y ≤ 1 := by
      refine ⟨expNegInvGlue.nonneg y, ?_⟩
      rw [expNegInvGlue]; split_ifs with h
      · exact zero_le_one
      · rw [Real.exp_le_one_iff, neg_nonpos, inv_nonneg]; exact (not_le.1 h).le
    rw [Bumps.bump, abs_mul, abs_of_nonneg (mul_nonneg (g _).1 (g _).1)]
    refine (mul_le_of_le_one_right (mul_nonneg (g _).1 (g _).1) ?_).trans
      ((mul_le_of_le_one_right (g _).1 (g _).2).trans (g _).2)
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  · rw [Bumps.bump_zero h]; simp

namespace Zoned
variable (h : Zoned n p)
include h

theorem reach_pos : 0 < reach n p := div_pos (Real.rpow_pos_of_pos h.width _) h.pos

theorem root : 1 ≤ √(n * θ n) := Real.one_le_sqrt.2 h.mass

/-- The bump is less wide than the zone. -/
theorem inner : θ n / p < reach n p := by
  refine div_lt_div_of_pos_right ?_ h.pos
  conv_lhs => rw [← Real.rpow_one (θ n)]
  exact Real.rpow_lt_rpow_of_exponent_gt h.width h.small (by norm_num)

theorem dens_nonneg (x : ℝ) : 0 ≤ 1 + Bumps.bump x / √(n * θ n) := by
  have h1 : |Bumps.bump x / √(n * θ n)| ≤ 1 := by
    rw [abs_div, abs_of_pos (one_pos.trans_le h.root)]
    exact div_le_one_of_le₀ ((bump_abs x).trans h.root) (Real.sqrt_nonneg _)
  linarith [(abs_le.1 h1).1]

/-- The law of the whole flat interval `p = 1` has the same zone. -/
theorem one : Zoned n 1 where
  pos := one_pos
  le_one := le_rfl
  width := h.width
  small := h.small
  mass := h.mass
  half := lt_of_le_of_lt (by
    unfold reach
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg h.width.le _) h.pos h.le_one) h.half

end Zoned

theorem theta_tendsto : Tendsto θ atTop (𝓝 0) := by
  simp only [funext fun n => show θ n = (Real.log n)⁻¹ from one_div _]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem reach_tendsto (p : ℝ) : Tendsto (fun n => reach n p) atTop (𝓝 0) := by
  have h := (theta_tendsto.rpow_const (p := 1 / 4) (.inr (by norm_num))).div_const p
  rwa [Real.zero_rpow (by norm_num), zero_div] at h

/-- **For large `n` the bump lies in the zone.** -/
theorem zoned_eventually (hp : 0 < p) (hp1 : p ≤ 1) : ∀ᶠ n in atTop, Zoned n p := by
  filter_upwards [eventually_gt_atTop 1, theta_tendsto.eventually (gt_mem_nhds one_pos),
    (reach_tendsto p).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n h1 h2 h3
  have hn : (1 : ℝ) < n := by exact_mod_cast h1
  have hl := Real.log_pos hn
  refine ⟨hp, hp1, one_div_pos.2 hl, h2, ?_, h3⟩
  rw [θ, mul_one_div, le_div_iff₀ hl, one_mul]
  exact Real.log_le_self (by linarith)

/-! ### The law off the zone -/

theorem flatLaw_apply {A : Set ℝ} (hA : MeasurableSet A) (hs : A ⊆ Ico 0 1) :
    flatLaw n p A = ∫⁻ t in A, ENNReal.ofReal
      (1 + Bumps.bump ((t - 1 / 2) * p / θ n) / √(n * θ n)) := by
  rw [flatLaw, withDensity_apply _ hA, uniformLaw, Measure.restrict_restrict hA,
    inter_eq_left.2 hs]

theorem flat_off (h : Zoned n p) {A : Set ℝ} (hA : MeasurableSet A) (hs : A ⊆ Ico 0 1)
    (hd : ∀ t ∈ A, t < 1 / 2 - reach n p ∨ 1 / 2 + reach n p ≤ t) : flatLaw n p A = volume A := by
  rw [flatLaw_apply hA hs, setLIntegral_congr_fun (g := fun _ => 1) hA fun t ht => ?_]
  · simp
  have h1 := h.reach_pos
  have h2 := h.inner
  simp only
  rw [Bumps.bump_zero, zero_div, add_zero, ENNReal.ofReal_one]
  rintro ⟨h3, h4⟩
  rw [div_lt_one h.width] at h4
  rw [div_lt_iff₀ h.pos] at h2
  have h5 : 0 < t - 1 / 2 := by
    by_contra h5
    have := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h5) h.pos.le) h.width.le
    linarith
  rcases hd t ht with h6 | h6
  · linarith
  · have := mul_le_mul_of_nonneg_right (show reach n p ≤ t - 1 / 2 by linarith) h.pos.le
    linarith

/-! ### The law in the zone -/

/-- The zone. -/
def zone (n : ℕ) (p : ℝ) : Set ℝ := Ico (1 / 2 - reach n p) (1 / 2 + reach n p)

theorem measurable_zone : MeasurableSet (zone n p) := measurableSet_Ico

/-- The density in the zone for `p = 1`, not normalized. -/
def zoneMass (n : ℕ) : Measure ℝ := (volume.restrict (zone n 1)).withDensity fun t =>
  ENNReal.ofReal (1 + Bumps.bump ((t - 1 / 2) / θ n) / √(n * θ n))

/-- **The law in the zone**, for `p = 1`. -/
def zoneLaw (n : ℕ) : Measure ℝ := (zoneMass n univ)⁻¹ • zoneMass n

theorem zoneMass_univ (h : Zoned n p) : zoneMass n univ = ENNReal.ofReal (2 * reach n 1) := by
  have h1 := h.one.reach_pos
  have h2 := h.one.inner
  rw [div_one] at h2
  have hc : Continuous fun t : ℝ => 1 + Bumps.bump ((t - 1 / 2) / θ n) / √(n * θ n) := by
    have := Bumps.bump_smooth.continuous; fun_prop
  have hle : (1 : ℝ) / 2 - reach n 1 ≤ 1 / 2 + reach n 1 := by linarith
  rw [zoneMass, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, zone,
    ← ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc (a := 1 / 2 - reach n 1) (b := 1 / 2 + reach n 1)).mono_set
        Ico_subset_Icc_self) (.of_forall fun t => h.dens_nonneg _),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by
      have := Bumps.bump_smooth.continuous; fun_prop) _ _), intervalIntegral.integral_div]
  have e := intervalIntegral.integral_comp_div (a := -reach n 1) (b := reach n 1) Bumps.bump
    h.width.ne'
  have e2 := intervalIntegral.integral_comp_sub_right (a := 1 / 2 - reach n 1)
    (b := 1 / 2 + reach n 1) (fun t => Bumps.bump (t / θ n)) (1 / 2)
  have e3 : ∫ t in (-reach n 1 / θ n)..(reach n 1 / θ n), Bumps.bump t = 0 := by
    refine Bumps.bump_prim (div_nonpos_of_nonpos_of_nonneg (by linarith) h.width.le) fun h3 => ?_
    have := (div_le_one h.width).1 h3.2
    linarith
  rw [e2, show (1 : ℝ) / 2 - reach n 1 - 1 / 2 = -reach n 1 by ring,
    show (1 : ℝ) / 2 + reach n 1 - 1 / 2 = reach n 1 by ring, e, e3]
  rw [smul_zero, zero_div, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  congr 1; ring

theorem zoneLaw_prob (h : Zoned n p) : IsProbabilityMeasure (zoneLaw n) := ⟨by
  have h1 : zoneMass n univ ≠ 0 := by
    rw [zoneMass_univ h]; simpa using h.one.reach_pos
  have h2 : zoneMass n univ ≠ ∞ := by rw [zoneMass_univ h]; exact ENNReal.ofReal_ne_top
  rw [zoneLaw, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h1 h2]⟩

theorem zoneMass_mul (h : Zoned n p) (t : Set ℝ) :
    zoneMass n univ * zoneLaw n t = zoneMass n t := by
  have h1 : zoneMass n univ ≠ 0 := by
    rw [zoneMass_univ h]; simpa using h.one.reach_pos
  have h2 : zoneMass n univ ≠ ∞ := by rw [zoneMass_univ h]; exact ENNReal.ofReal_ne_top
  rw [zoneLaw, smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h1 h2, one_mul]

theorem reach_eq (hp : p ≠ 0) : reach n 1 = p * reach n p := by
  unfold reach; field_simp

/-- The place where the scaling starts. -/
def foot (p : ℝ) : ℝ := 1 / 2 - 1 / (2 * p)

theorem scale_eq (hp : p ≠ 0) (x : ℝ) : (x - foot p) / (1 / p) = p * (x - 1 / 2) + 1 / 2 := by
  unfold foot; field_simp; ring

/-- Scaling does not change the law in the zone. -/
theorem flat_zone (h : Zoned n p) {t : Set ℝ} (ht : MeasurableSet t) :
    flatLaw n p (zone n p ∩ (fun x => (x - foot p) / (1 / p)) ⁻¹' t) =
      ENNReal.ofReal (1 / p) * zoneMass n t := by
  have hp := h.pos
  have h1 := h.reach_pos
  have h2 := h.half
  set φ : ℝ → ℝ := fun x => (x - foot p) / (1 / p)
  have hφ : Measurable φ := by fun_prop
  have hz : zone n p = φ ⁻¹' zone n 1 := by
    ext x
    simp only [φ, zone, mem_preimage, scale_eq hp.ne', mem_Ico, reach_eq (n := n) hp.ne']
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith
  have hsub : zone n p ⊆ Ico 0 1 := Ico_subset_Ico (by linarith) (by linarith)
  have hm : volume.map φ = ENNReal.ofReal (1 / p) • volume := by
    have e : φ = (fun x => x + (1 / 2 - p / 2)) ∘ fun x => p * x := by
      funext x; simp only [φ, scale_eq hp.ne', Function.comp]; ring
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hp.ne',
      Measure.map_smul _ (by fun_prop), map_add_right_eq_self, abs_of_pos (inv_pos.2 hp), one_div]
  have hd : Measurable fun y : ℝ => ENNReal.ofReal (1 + Bumps.bump ((y - 1 / 2) / θ n) /
      √(n * θ n)) := by
    have := Bumps.bump_smooth.continuous; fun_prop
  rw [flatLaw_apply (measurable_zone.inter (hφ ht)) (inter_subset_left.trans hsub), hz,
    ← preimage_inter]
  have e : ∀ x : ℝ, ENNReal.ofReal (1 + Bumps.bump ((x - 1 / 2) * p / θ n) / √(n * θ n)) =
      (fun y => ENNReal.ofReal (1 + Bumps.bump ((y - 1 / 2) / θ n) / √(n * θ n))) (φ x) := by
    intro x
    simp only [φ, scale_eq hp.ne']
    congr 4; ring
  simp only [e]
  rw [← setLIntegral_map (measurable_zone.inter ht) hd hφ, hm, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, zoneMass, withDensity_apply _ ht,
    Measure.restrict_restrict ht, inter_comm]

theorem flat_zone_mass (h : Zoned n p) : flatLaw n p (zone n p) =
    ENNReal.ofReal (2 * reach n p) := by
  have h1 := flat_zone h MeasurableSet.univ
  rw [preimage_univ, inter_univ] at h1
  rw [h1, zoneMass_univ h, ← ENNReal.ofReal_mul (one_div_pos.2 h.pos).le, reach_eq h.pos.ne']
  congr 1; have := h.pos.ne'; field_simp

theorem flatLaw_prob (h : Zoned n p) : IsProbabilityMeasure (flatLaw n p) := ⟨by
  have h1 := h.reach_pos
  have h2 := h.half
  have e : flatLaw n p univ = flatLaw n p (Ico 0 1) := by
    refine (measure_eq_measure_of_null_sdiff (subset_univ _) ?_).symm
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [uniformLaw, Measure.restrict_apply (MeasurableSet.univ.diff measurableSet_Ico)]
    simp
  have e1 : Ico (0 : ℝ) 1 = Ico 0 (1 / 2 - reach n p) ∪ (zone n p ∪ Ico (1 / 2 + reach n p) 1) := by
    rw [zone, Ico_union_Ico_eq_Ico (by linarith) (by linarith),
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  rw [e, e1, measure_union _ (measurable_zone.union measurableSet_Ico),
    measure_union _ measurableSet_Ico, flat_zone_mass h,
    flat_off h measurableSet_Ico (Ico_subset_Ico_right (by linarith)) fun t ht => .inl ht.2,
    flat_off h measurableSet_Ico (Ico_subset_Ico_left (by linarith)) fun t ht => .inr ht.1,
    Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_one]
  · congr 1; ring
  · rw [disjoint_left]; rintro x ⟨_, a⟩ ⟨b, _⟩; linarith
  · rw [disjoint_left]; rintro x ⟨_, a⟩ (⟨b, _⟩ | ⟨b, _⟩) <;> linarith⟩

theorem flat_ae (n : ℕ) (p : ℝ) : ∀ᵐ t ∂flatLaw n p, t ∈ Ico (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

/-! ### Samples -/

/-- **The sample in the zone** is iid from `zoneLaw n`. -/
theorem zone_restricts (h : Zoned n p) (m : ℕ) :
    Restricts m (flatLaw n p) (zoneLaw n) (zone n p) (foot p) (1 / p) := by
  have := flatLaw_prob h
  have := zoneLaw_prob h
  refine restricts_of (fun t ht => ?_) m
  have h1 := flat_zone h MeasurableSet.univ
  rw [preimage_univ, inter_univ] at h1
  rw [flat_zone h ht, h1, mul_assoc, zoneMass_mul h]

/-- The sample in an interval off the zone is uniform. -/
theorem side_restricts (h : Zoned n p) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hd : ∀ t ∈ Ico a b, t < 1 / 2 - reach n p ∨ 1 / 2 + reach n p ≤ t) (m : ℕ) :
    Restricts m (flatLaw n p) uniformLaw (Ico a b) a (b - a) := by
  have := flatLaw_prob h
  have g := sub_pos.2 hab
  refine restricts_of (fun t ht => ?_) m
  have hm : Measurable fun x : ℝ => (x - a) / (b - a) := by fun_prop
  have hsub : Ico a b ⊆ Ico 0 1 := Ico_subset_Ico ha hb
  have h1 := uniform_scaled ha hab hb ht
  rw [flat_off h (measurableSet_Ico.inter (hm ht)) (inter_subset_left.trans hsub)
    fun t ht => hd t ht.1, flat_off h measurableSet_Ico hsub hd]
  rw [uniformLaw, Measure.restrict_apply (measurableSet_Ico.inter (hm ht)),
    Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 (inter_subset_left.trans hsub),
    inter_eq_left.2 hsub] at h1
  exact h1

end TwoNormal
