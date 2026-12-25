module

public import TameBins.ExampleSmooth
public import TameBins.ExampleSteps

/-!
# Step functions are the densities without slope

For a density in the class the following are equivalent (`tfae_step`): `f' = 0` everywhere, the
probability that `f'(X) ≠ 0` is zero, and `f` has finitely many pieces, all of them constant. Here
`deriv f x = 0` at a point where `f` has no derivative.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f : ℝ → ℝ}

/-- `f` has finitely many pieces, all of them constant, possibly zero. -/
def IsStep (f : ℝ → ℝ) : Prop := ∃ Z : Finset ℝ, ∀ a b, a < b → (∀ z ∈ Z, z ∉ Ioo a b) →
  (∀ x ∈ Ioo a b, f x = 0) ∨ ∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, f x = c

theorem exists_gap (Z : Finset ℝ) (x : ℝ) : ∃ b, x < b ∧ ∀ z ∈ Z, z ∉ Ioo x b := by
  have h2 : ∀ᶠ y in 𝓝 x, y ∉ (Z.erase x : Finset ℝ) :=
    (Z.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (mem_nhdsWithin_of_mem_nhds h2)
  exact ⟨b, hb, fun z hz hz' => h hz' (Finset.mem_erase.2 ⟨hz'.1.ne', hz⟩)⟩

/-- Next to a flat piece `deriv f` is zero, whether or not `f` has a derivative there. -/
theorem deriv_eq_zero_of_flat {a b c : ℝ} (hab : a < b) (h : ∀ x ∈ Ioo a b, f x = c) :
    deriv f a = 0 := by
  by_contra h0
  have hd := (differentiableAt_of_deriv_ne_zero h0).hasDerivAt
  have near : ∀ᶠ x in 𝓝[>] a, f x = c := by
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx using h x hx
  have hfa : f a = c := tendsto_nhds_unique (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (near.mono fun x hx => hx.symm))
  have h1 : HasDerivWithinAt f 0 (Ioi a) a :=
    (hasDerivWithinAt_const a (Ioi a) c).congr_of_eventuallyEq near hfa
  exact h0 ((uniqueDiffWithinAt_Ioi a).eq_deriv _ hd.hasDerivWithinAt h1)

theorem IsStep.deriv_eq_zero (h : IsStep f) (x : ℝ) : deriv f x = 0 := by
  obtain ⟨Z, hZ⟩ := h
  obtain ⟨b, hb, hb'⟩ := exists_gap Z x
  rcases hZ x b hb hb' with h | ⟨c, _, h⟩
  exacts [deriv_eq_zero_of_flat hb h, deriv_eq_zero_of_flat hb h]

theorem isStep_of_deriv (hf : Shape f) (h : ∀ x, deriv f x = 0) : IsStep f := by
  obtain ⟨Z, hZ⟩ := hf.pieces
  refine ⟨Z, fun a b hab hb => ?_⟩
  rcases hZ a b hab hb with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
    exact absurd (h x) (h1.slope x hx)

theorem slopeMass_eq_zero (h : ∀ x, deriv f x = 0) : slopeMass f = 0 := by
  simp [slopeMass, h]

/-- A slope at one point has a positive probability. -/
theorem slopeMass_pos (hf : Shape f) (h : ∃ x, deriv f x ≠ 0) : 0 < slopeMass f := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨b, hb, hb'⟩ := exists_gap Z x
  have hc : Curved f x b := by
    rcases hZ x b hb hb' with h | ⟨c, _, h⟩ | h
    · exact absurd (deriv_eq_zero_of_flat hb h) hx
    · exact absurd (deriv_eq_zero_of_flat hb h) hx
    · exact h
  have hfin : IsFiniteMeasure (law f) := by
    refine ⟨?_⟩
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hf.density.integrable.lintegral_lt_top
  refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
  have h1 : law f {x | deriv f x ≠ 0} = 0 := (measureReal_eq_zero_iff).1 h0.symm
  have h2 := measure_mono_null (show Ioo x b ⊆ _ from fun y hy => hc.slope y hy) h1
  rw [law, withDensity_apply_eq_zero hf.density.meas.ennreal_ofReal] at h2
  have h3 := measure_mono_null (show Ioo x b ⊆ {y | ENNReal.ofReal (f y) ≠ 0} ∩ Ioo x b from
    fun y hy => ⟨(ENNReal.ofReal_pos.2 (hc.pos y hy)).ne', hy⟩) h2
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
  linarith

/-- **No slope anywhere, a slope of probability zero, and a step function: these are the same.** -/
theorem tfae_step (hf : Shape f) :
    List.TFAE [∀ x, deriv f x = 0, slopeMass f = 0, IsStep f] := by
  tfae_have 1 → 2 := slopeMass_eq_zero
  tfae_have 2 → 1 := fun h => by
    by_contra h1
    exact (slopeMass_pos hf (not_forall.1 h1)).ne' h
  tfae_have 1 → 3 := isStep_of_deriv hf
  tfae_have 3 → 1 := IsStep.deriv_eq_zero
  tfae_finish

/-- The condition `∃ x, deriv f x ≠ 0` of the theorems excludes the step functions and nothing
else. -/
theorem exists_slope_iff (hf : Shape f) : (∃ x, deriv f x ≠ 0) ↔ ¬IsStep f := by
  have h : (∀ x, deriv f x = 0) ↔ IsStep f := (tfae_step hf).out 1 3
  rw [← h]
  push Not
  rfl

/-- A density in the class has finitely many poles, so the sum in `ell` is a finite sum. -/
theorem poles_finite (hf : Shape f) : (poles f).Finite := by
  obtain ⟨Z, hZ⟩ := hf.pieces
  refine Z.finite_toSet.subset fun z hz => by_contra fun hzZ => hz ?_
  obtain ⟨a, b, hab, h⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hzZ)
  have near := isOpen_Ioo.mem_nhds hab
  rcases hZ a b (hab.1.trans hab.2) (fun y hy hy' => h hy' hy) with h1 | ⟨c, _, h1⟩ | h1
  · exact ⟨0, by filter_upwards [near] with x hx using (h1 x hx).le⟩
  · exact ⟨c, by filter_upwards [near] with x hx using (h1 x hx).le⟩
  · have := (h1.smooth.continuousOn.continuousAt near).eventually_lt_const (lt_add_one (f z))
    exact ⟨f z + 1, this.mono fun x hx => hx.le⟩

/-! ## The normal density has no flat interval, so `Flats` holds with `K = 0` -/

theorem normal_flats (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (J : Fin 0 → Set ℝ) :
    Flats (gaussianPDFReal μ v) J := by
  refine flats_of_slope {μ} (fun x hx => Or.inl ?_) J
  have hv' : (0 : ℝ) < v := by positivity
  rw [(normal_deriv μ v x).deriv]
  exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero (sub_ne_zero.2 (Finset.mem_singleton.not.1 hx))
    hv'.ne')) (gaussianPDFReal_pos μ v x hv).ne'

end TameBins
