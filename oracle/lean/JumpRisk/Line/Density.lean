module

public import JumpRisk.LineStatements
public import JumpRisk.Oracle.Main

/-! # Densities of bounded variation on the line

`LineV f M v V`: a density on the line with values in [0,M] whose increments are bounded by those of
a bounded monotone function v. Every density of bounded variation has this form. A density of
bounded variation on the half-line has it after it is set to zero on the negative side. The integral
in the limit is finite, since (f|f'|)^{2/3} is at most f² + |f'|. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.OnLine
open LineRisk HalfRisk

/-- A density on the line whose increments are bounded by those of a bounded monotone function. -/
structure LineV (f : ℝ → ℝ) (M : ℝ) (v : ℝ → ℝ) (V : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ M
  int : Integrable f
  total : ∫ x, f x = 1
  mono : Monotone v
  var : ∀ x y, x ≤ y → |f y - f x| ≤ v y - v x
  bdd : ∀ x, |v x| ≤ V

variable {f v p : ℝ → ℝ} {M V : ℝ}

/-- The slope of a bounded monotone function is integrable. -/
theorem mono_slope (hp : Monotone p) (hb : ∀ x, |p x| ≤ V) : Integrable (deriv p) := by
  have hi (a b : ℝ) : IntervalIntegrable (deriv p) volume a b :=
    (hp.monotoneOn _).intervalIntegrable_deriv
  refine integrable_of_intervalIntegral_norm_bounded (a := fun n : ℕ => -(n:ℝ))
    (b := fun n : ℕ => (n:ℝ)) (l := atTop) (2*V) (fun n => (hi _ _).1)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun n => ?_)
  have h1 := (hp.monotoneOn (uIcc (-(n:ℝ)) n)).intervalIntegral_deriv_mem_uIcc
  have h2 : (-(n:ℝ)) ≤ n := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [uIcc_of_le (sub_nonneg.mpr (hp h2))] at h1
  have h3 : ∀ x, ‖deriv p x‖ = deriv p x := fun x => Real.norm_of_nonneg hp.deriv_nonneg
  simp only [h3]
  linarith [h1.2, (abs_le.mp (hb n)).2, (abs_le.mp (hb (-(n:ℝ)))).1]

/-- Weighted means: the integrand of the limit is at most f² + |f'|. -/
theorem rate_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a*b)^(2/3:ℝ) ≤ a^2 + b := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1/3) (w₂ := 2/3) (p₁ := a^2) (p₂ := b)
    (by norm_num) (by norm_num) (sq_nonneg a) hb (by norm_num)
  have e : (a^2)^(1/3:ℝ) = a^(2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  rw [e, ← Real.mul_rpow ha hb] at h
  linarith [sq_nonneg a]

namespace LineV
variable (h : LineV f M v V)
include h

theorem M_nonneg : 0 ≤ M := (h.nonneg 0).trans (h.le 0)

theorem sq : Integrable fun x => f x ^ 2 := by
  refine (h.int.const_mul M).mono' (h.meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (h.le x) (h.nonneg x)

theorem density : SquareDensity f := ⟨h.nonneg, h.int, h.total, h.sq⟩

/-- Two monotone functions with difference f. -/
theorem parts : (Monotone fun x => (v x + f x)/2) ∧ (Monotone fun x => (v x - f x)/2) := by
  constructor <;> intro x y hxy <;> have := abs_le.mp (h.var x y hxy) <;> dsimp only <;> linarith

theorem parts_bdd (x : ℝ) : |(v x + f x)/2| ≤ V + M ∧ |(v x - f x)/2| ≤ V + M := by
  have h1 := abs_le.mp (h.bdd x)
  have h2 := h.nonneg x
  have h3 := h.le x
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem diff_parts : ∀ᵐ x, HasDerivAt f
    (deriv (fun x => (v x + f x)/2) x - deriv (fun x => (v x - f x)/2) x) x := by
  filter_upwards [h.parts.1.ae_differentiableAt, h.parts.2.ae_differentiableAt] with x h1 h2
  refine (h1.hasDerivAt.sub h2.hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply]; ring

theorem slope_int : Integrable (deriv f) := by
  refine ((mono_slope h.parts.1 fun x => (h.parts_bdd x).1).sub
    (mono_slope h.parts.2 fun x => (h.parts_bdd x).2)).congr ?_
  filter_upwards [h.diff_parts] with x hx using hx.deriv.symm

theorem rate_meas : Measurable (rate f) :=
  (h.meas.mul (continuous_abs.measurable.comp (measurable_deriv f))).pow_const _

theorem rate_nn (x : ℝ) : 0 ≤ rate f x :=
  Real.rpow_nonneg (mul_nonneg (h.nonneg x) (abs_nonneg _)) _

/-- **The integral in the limit is finite.** -/
theorem rate_int : Integrable (rate f) := by
  refine (h.sq.add h.slope_int.norm).mono' h.rate_meas.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (h.rate_nn x)]
  exact rate_young (h.nonneg x) (abs_nonneg _)

end LineV

/-! ### The two classes of densities -/

/-- A monotone function that bounds the increments of a function of bounded variation. -/
theorem exists_mono (hf : BoundedVariationOn f univ) : ∃ (v : ℝ → ℝ) (V : ℝ), Monotone v ∧
    (∀ x y, x ≤ y → |f y - f x| ≤ v y - v x) ∧ ∀ x, |v x| ≤ V :=
  ⟨variationOnFromTo f univ 0, _,
    monotoneOn_univ.mp (variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn (mem_univ 0)),
    fun x y hxy => variationOnFromTo.abs_sub_le_sub_of_le hf.locallyBoundedVariationOn
      (mem_univ 0) (mem_univ x) (mem_univ y) hxy,
    fun _ => variationOnFromTo.abs_le_eVariationOn hf⟩

theorem meas_of_var (hv : Monotone v) (h : ∀ x y, x ≤ y → |f y - f x| ≤ v y - v x) :
    Measurable f := by
  have h1 : Monotone fun x => v x + f x := fun x y hxy => by
    have := abs_le.mp (h x y hxy); dsimp only; linarith
  have h2 : f = (fun x => v x + f x) - v := funext fun x => by simp
  rw [h2]; exact h1.measurable.sub hv.measurable

theorem le_of_var (h : ∀ x y, x ≤ y → |f y - f x| ≤ v y - v x) (hb : ∀ x, |v x| ≤ V) (x : ℝ) :
    f x ≤ |f 0| + 2*V := by
  have h0 := abs_le.mp (hb 0)
  have h1 := abs_le.mp (hb x)
  rcases le_total 0 x with hx | hx
  · linarith [(abs_le.mp (h 0 x hx)).2, le_abs_self (f 0)]
  · linarith [(abs_le.mp (h x 0 hx)).1, le_abs_self (f 0)]

theorem int_of_total {u : ℝ → ℝ} (h : ∫ x, u x = 1) : Integrable u := by
  by_contra h0
  rw [integral_undef h0] at h
  exact zero_ne_one h

theorem of_line (h : LineBV f) : ∃ (M : ℝ) (v : ℝ → ℝ) (V : ℝ), LineV f M v V := by
  obtain ⟨v, V, hv, h1, h2⟩ := exists_mono h.bv
  exact ⟨_, v, V, meas_of_var hv h1, h.nonneg, le_of_var h1 h2, int_of_total h.total, h.total,
    hv, h1, h2⟩

/-- On the half-line the jump at 0 is a jump like any other. -/
theorem of_half (h : HalfBV f) : ∃ (M : ℝ) (v : ℝ → ℝ) (V : ℝ), LineV (HalfRisk.cut f) M v V := by
  let g : ℝ → ℝ := f ∘ fun x => max 0 x
  have hg : BoundedVariationOn g univ := ne_top_of_le_ne_top h.bv
    (eVariationOn.comp_le_of_monotoneOn f (fun x : ℝ => max 0 x)
      (fun x _ y _ hxy => max_le_max le_rfl hxy) fun x _ => le_max_left 0 x)
  obtain ⟨v, V, hv, h1, h2⟩ := exists_mono hg
  have hg0 (x : ℝ) : 0 ≤ g x := h.nonneg _ (le_max_left _ _)
  have hgM := le_of_var h1 h2
  set M := |g 0| + 2*V
  have hM : 0 ≤ M := (hg0 0).trans (hgM 0)
  have hge {x : ℝ} (hx : 0 ≤ x) : HalfRisk.cut f x = g x := by
    simp only [g, Function.comp]; rw [cut_eq hx, max_eq_right hx]
  have hcut (x : ℝ) : HalfRisk.cut f x ∈ Icc 0 M := by
    rcases le_or_gt 0 x with hx | hx
    · rw [hge hx]; exact ⟨hg0 x, hgM x⟩
    · rw [cut_neg hx]; exact ⟨le_rfl, hM⟩
  let s : ℝ → ℝ := (Ici (0:ℝ)).indicator fun _ => M
  have hs1 {x : ℝ} (hx : 0 ≤ x) : s x = M := indicator_of_mem (mem_Ici.mpr hx) _
  have hs0 {x : ℝ} (hx : x < 0) : s x = 0 := indicator_of_notMem (notMem_Ici.mpr hx) _
  have hsM (x : ℝ) : s x ∈ Icc 0 M := by
    rcases le_or_gt 0 x with hx | hx
    · rw [hs1 hx]; exact ⟨hM, le_rfl⟩
    · rw [hs0 hx]; exact ⟨le_rfl, hM⟩
  have hvar (x y : ℝ) (hxy : x ≤ y) :
      |HalfRisk.cut f y - HalfRisk.cut f x| ≤ (v y + s y) - (v x + s x) := by
    have h3 := hv hxy
    rcases le_or_gt 0 x with hx | hx
    · rw [hge hx, hge (hx.trans hxy), hs1 hx, hs1 (hx.trans hxy)]
      linarith [h1 x y hxy]
    · rw [cut_neg hx, hs0 hx, sub_zero, abs_of_nonneg (hcut y).1]
      rcases le_or_gt 0 y with hy | hy
      · rw [hs1 hy]; linarith [(hcut y).2]
      · rw [cut_neg hy, hs0 hy]; linarith
  have hmono : Monotone fun x => v x + s x := fun x y hxy =>
    sub_nonneg.mp ((abs_nonneg _).trans (hvar x y hxy))
  have ht : ∫ x, HalfRisk.cut f x = 1 := (integral_indicator measurableSet_Ici).trans h.total
  refine ⟨M, fun x => v x + s x, V + M, meas_of_var hmono hvar, fun x => (hcut x).1,
    fun x => (hcut x).2, int_of_total ht, ht, hmono, hvar, fun x => ?_⟩
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (h2 x)).1, (abs_le.mp (h2 x)).2, (hsM x).1, (hsM x).2]

/-! ### The oracle loss as a loss with knots in a set, and samples on the half-line -/

theorem oracle_eq_knot (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) :
    lineOracle f X = lineKnotLoss f X univ := by
  have : Nonempty {C : Bins // LineFit X C} := (exists_lineFit X).elim fun B hB => ⟨⟨B, hB⟩⟩
  exact (lineKnotLoss_univ f X).antisymm
    (le_ciInf fun C => lineKnotLoss_le f C.2 fun _ _ => ⟨mem_univ _, mem_univ _⟩)

/-- Observations from a density on the half-line are nonnegative. -/
theorem half_nonneg (hp : IsProbabilityMeasure (halfLaw f)) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw n (halfLaw f), ∀ i, 0 ≤ X i := by
  have h1 : ∀ᵐ x ∂halfLaw f, 0 ≤ x :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => halfLaw f) i).quasiMeasurePreserving.ae h1

end OracleCount.JumpRisk.OnLine
