module

public import CountClt.Envelope
public import Mathlib.Tactic

/-! # Sloped densities

The class of densities for the normal limit of the bin count: positive on [0,1], and increasing or
decreasing with slopes between two positive bounds. No derivative is needed. `sloped_of_contDiff`:
the C¹ densities without critical points are in the class. -/

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- f increases on [0,1] with slopes between 1/Λ and Λ. -/
def SlopeIn (Λ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → (y - x)/Λ ≤ f y - f x ∧ f y - f x ≤ Λ*(y - x)

/-- A positive density on [0,1], increasing or decreasing with slopes between two positive
bounds. -/
structure Sloped (f : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  slope : ∃ Λ : ℝ, 0 < Λ ∧ (SlopeIn Λ f ∨ SlopeIn Λ fun x => -f x)
  mass : (∫ x in (0:ℝ)..1, f x) = 1

variable {f g : ℝ → ℝ} {Λ : ℝ}

theorem SlopeIn.one_le (h : SlopeIn Λ f) (hΛ : 0 < Λ) : 1 ≤ Λ := by
  obtain ⟨h1, h2⟩ := h 0 1 le_rfl zero_le_one le_rfl
  have h3 := h1.trans h2
  rw [div_le_iff₀ hΛ] at h3
  nlinarith

theorem SlopeIn.congr (h : SlopeIn Λ f) (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = f x) : SlopeIn Λ g :=
  fun x y hx hxy hy => by
    rw [hg x ⟨hx, hxy.trans hy⟩, hg y ⟨hx.trans hxy, hy⟩]; exact h x y hx hxy hy

theorem Sloped.congr (h : Sloped f) (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = f x) : Sloped g where
  pos x hx := by rw [hg x hx]; exact h.pos x hx
  slope := by
    obtain ⟨Λ, hΛ, h1 | h1⟩ := h.slope
    · exact ⟨Λ, hΛ, .inl (h1.congr hg)⟩
    · exact ⟨Λ, hΛ, .inr (h1.congr fun x hx => by rw [hg x hx])⟩
  mass := by
    refine (intervalIntegral.integral_congr fun x hx => hg x ?_).trans h.mass
    rwa [uIcc_of_le zero_le_one] at hx

theorem Sloped.lip (h : Sloped f) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |f y - f x| ≤ Λ*(y - x) := by
  obtain ⟨Λ, hΛ, h1⟩ := h.slope
  refine ⟨Λ, hΛ, fun x y hx hxy hy => ?_⟩
  have h0 : 0 ≤ (y-x)/Λ := div_nonneg (sub_nonneg.mpr hxy) hΛ.le
  rcases h1 with h1 | h1
  · have := h1 x y hx hxy hy
    exact abs_le.mpr ⟨by linarith, this.2⟩
  · have := h1 x y hx hxy hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Sloped.lipOn (h : Sloped f) : ∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 1) := by
  obtain ⟨Λ, hΛ, h1⟩ := h.lip
  refine ⟨⟨Λ, hΛ.le⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  change |f x - f y| ≤ Λ*|x-y|
  rcases le_total x y with h2 | h2
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h2)]
    exact h1 x y hx.1 h2 hy.2
  · rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    exact h1 y x hy.1 h2 hx.2

/-- The class is a part of H¹. -/
theorem Sloped.h1 (h : Sloped f) : H1Density f := by
  obtain ⟨K, hK⟩ := h.lipOn
  refine ⟨?_, ?_, fun x hx => (h.pos x hx).le, h.mass⟩
  · rw [← uIcc_of_le zero_le_one] at hK
    exact hK.absolutelyContinuousOnInterval
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine Measure.integrableOn_of_bounded (M := (K:ℝ)^2) (by simp)
      ((measurable_deriv f).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hK
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2

instance {f : ℝ → ℝ} [h : Fact (Sloped f)] : IsProbabilityMeasure (densLaw f) := h.out.h1.prob

/-- **Values outside [0,1] do not matter.** So one can take a continuous f: the law and both
extreme counts stay the same. -/
theorem Sloped.exists_cont (h : Sloped f) :
    ∃ g, Continuous g ∧ Sloped g ∧ densLaw g = densLaw f ∧
      ∀ n : ℕ, loCount (n := n) g = loCount f ∧ hiCount (n := n) g = hiCount f := by
  obtain ⟨K, hK⟩ := h.lipOn
  obtain ⟨g, hg, he⟩ := hK.extend_real
  have h1 (x) (hx : x ∈ Icc (0:ℝ) 1) : g x = f x := (he hx).symm
  exact ⟨g, hg.continuous, h.congr h1, densLaw_congr h1, fun _ => counts_congr h1⟩

theorem Sloped.bounds (h : Sloped f) (hf : Continuous f) : ∃ lo hi Λ, Bounds f lo hi Λ := by
  obtain ⟨Λ, -, h1⟩ := h.lip
  exact exists_bounds hf h.pos ⟨Λ, h1⟩

theorem slopeIn_of_deriv (hf : ContDiff ℝ 1 f) (h1 : ∀ x ∈ Icc (0:ℝ) 1, 0 < deriv f x) :
    ∃ Λ : ℝ, 0 < Λ ∧ SlopeIn Λ f := by
  have hc : ContinuousOn (deriv f) (Icc 0 1) := (hf.continuous_deriv le_rfl).continuousOn
  have hne : (Icc (0:ℝ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hm := h1 a ha
  refine ⟨max (deriv f a)⁻¹ (deriv f b), lt_max_of_lt_left (inv_pos.mpr hm), ?_⟩
  intro x y hx hxy hy
  have hd : DifferentiableOn ℝ f (interior (Icc 0 1)) :=
    (hf.differentiable one_ne_zero).differentiableOn
  have hs := interior_subset (s := Icc (0:ℝ) 1)
  have mx : x ∈ Icc (0:ℝ) 1 := ⟨hx, hxy.trans hy⟩
  have my : y ∈ Icc (0:ℝ) 1 := ⟨hx.trans hxy, hy⟩
  have h2 := (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn hd
    (fun z hz => hmin (hs hz)) x mx y my hxy
  have h3 := (convex_Icc (0:ℝ) 1).image_sub_le_mul_sub_of_deriv_le hf.continuous.continuousOn hd
    (fun z hz => hmax (hs hz)) x mx y my hxy
  have h4 := sub_nonneg.mpr hxy
  constructor
  · refine le_trans ?_ h2
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hm (le_max_left _ _)) h4
  · exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h4)

/-- **The C¹ densities with f > 0 and f' ≠ 0 on [0,1] are in the class.** -/
theorem sloped_of_contDiff (hf : ContDiff ℝ 1 f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, deriv f x ≠ 0) (hm : (∫ x in (0:ℝ)..1, f x) = 1) : Sloped f := by
  refine ⟨h0, ?_, hm⟩
  have hc : ContinuousOn (deriv f) (Icc 0 1) := (hf.continuous_deriv le_rfl).continuousOn
  have h2 : (∀ x ∈ Icc (0:ℝ) 1, 0 < deriv f x) ∨ ∀ x ∈ Icc (0:ℝ) 1, deriv f x < 0 := by
    by_contra! h
    obtain ⟨⟨x, hx, h3⟩, y, hy, h4⟩ := h
    obtain ⟨z, hz, h5⟩ := isPreconnected_Icc.intermediate_value hx hy hc ⟨h3, h4⟩
    exact h1 z hz h5
  rcases h2 with h2 | h2
  · obtain ⟨Λ, hΛ, h⟩ := slopeIn_of_deriv hf h2
    exact ⟨Λ, hΛ, .inl h⟩
  · obtain ⟨Λ, hΛ, h⟩ := slopeIn_of_deriv (f := fun x => -f x) hf.neg fun x hx => by
      rw [deriv.fun_neg]; exact neg_pos.mpr (h2 x hx)
    exact ⟨Λ, hΛ, .inr h⟩

/-- The class is not empty. -/
theorem sloped_example : Sloped fun x => 1/2 + x where
  pos x hx := by linarith [hx.1]
  slope := ⟨1, one_pos, .inl fun x y _ _ _ => by constructor <;> linarith⟩
  mass := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num

end OracleCount.CLT
