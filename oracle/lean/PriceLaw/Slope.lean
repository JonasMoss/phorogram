module

public import Budget.Main
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! # The price constant near zero, and its slopes

`PriceLaw c` says s^{-5/6} (P(s) - P(0)) → c as s → 0+. It is a hypothesis in this folder. The
number c is positive by `priceP_order`. P is concave, so its slopes are close to (5/6) c s^{-1/6}
(`price_slope`), also the one-sided ones. The argument `above_law` works for every function with
such a law, and `Shape` uses it for G* too. -/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open Budget

variable {φ : ℝ → ℝ} {c p s ε : ℝ}

/-- The cost of a small price per bin has an exact asymptotic order. The library
`PriceLimit` proves this for some c > 0. -/
def PriceLaw (c : ℝ) : Prop :=
  Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (priceP s - SharpRisk.sharpC)) (𝓝[>] 0) (𝓝 c)

/-- The limit is positive, since P(s) - P(0) has the order s^{5/6}. -/
theorem PriceLaw.pos (h : PriceLaw c) : 0 < c := by
  obtain ⟨c', K, hc, h1, -⟩ := priceP_order
  refine hc.trans_le (ge_of_tendsto h ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)]
    with s hs hs1
  have hs' : 0 < s := hs
  have h2 := mul_le_mul_of_nonneg_left (h1 s hs' hs1) (Real.rpow_nonneg hs'.le (-(5/6)))
  rwa [mul_left_comm, ← Real.rpow_add hs', neg_add_cancel, Real.rpow_zero, mul_one] at h2

/-! ### Lines above a function -/

/-- The line through (s, φ(s)) with slope p lies above φ on [0,∞). -/
def Above (φ : ℝ → ℝ) (s p : ℝ) : Prop := ∀ r, 0 ≤ r → φ r ≤ φ s + p * (r - s)

/-- A one-sided derivative of a concave function is the slope of a line above it: right side. -/
theorem above_right (hφ : ConcaveOn ℝ (Ici 0) φ) (hs : 0 < s)
    (h : HasDerivWithinAt φ p (Ioi s) s) : Above φ s p := fun r hr => by
  rcases lt_trichotomy r s with h1 | rfl | h1
  · have h2 : p ≤ (φ s - φ r) / (s - r) := by
      rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at h
      refine le_of_tendsto h ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field]
      exact hφ.slope_anti_adjacent (mem_Ici.2 hr) (mem_Ici.2 (hs.le.trans (le_of_lt hy))) h1 hy
    rw [le_div_iff₀ (sub_pos.2 h1)] at h2
    linarith
  · simp
  · have h2 := hφ.slope_le_of_hasDerivWithinAt_Ioi (mem_Ici.2 hs.le) (mem_Ici.2 hr) h1 h
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h1)] at h2
    linarith

/-- The left side. -/
theorem above_left (hφ : ConcaveOn ℝ (Ici 0) φ) (hs : 0 < s)
    (h : HasDerivWithinAt φ p (Iio s) s) : Above φ s p := fun r hr => by
  rcases lt_trichotomy r s with h1 | rfl | h1
  · have h2 := hφ.le_slope_of_hasDerivWithinAt_Iio (mem_Ici.2 hr) (mem_Ici.2 hs.le) h1 h
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h1)] at h2
    linarith
  · simp
  · have h2 : (φ r - φ s) / (r - s) ≤ p := by
      rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio] at h
      refine ge_of_tendsto h ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hs)] with y hy hy0
      rw [slope_comm, slope_def_field]
      exact hφ.slope_anti_adjacent (mem_Ici.2 (le_of_lt hy0)) (mem_Ici.2 hr) hy h1
    rw [div_le_iff₀ (sub_pos.2 h1)] at h2
    linarith

/-- One chord of the power 5/6. -/
theorem chord_limit (c : ℝ) : Tendsto (fun η : ℝ => ((1+η)^(5/6:ℝ) * c - c) / η) (𝓝[≠] 0)
    (𝓝 (5/6*c)) := by
  have h1 : HasDerivAt (fun x : ℝ => x^(5/6:ℝ) * c) (5/6*c) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := 5/6) (Or.inl one_ne_zero)).mul_const c
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  refine h2.congr fun η => ?_
  rw [Real.one_rpow, one_mul, smul_eq_mul, div_eq_inv_mul _ η]

/-- The scaled chord between s and (1+η)s tends to the chord of the power. -/
theorem chord_law (h : Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (φ s - φ 0)) (𝓝[>] 0) (𝓝 c))
    {η : ℝ} (hη : -1 < η) :
    Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (φ ((1+η)*s) - φ s) / η) (𝓝[>] 0)
      (𝓝 (((1+η)^(5/6:ℝ) * c - c) / η)) := by
  have hη' : 0 < 1 + η := by linarith
  have h1 : Tendsto (fun s : ℝ => (1+η)*s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Tendsto (fun s : ℝ => (1+η)*s) (𝓝 0) (𝓝 ((1+η)*0)) := tendsto_id.const_mul _
      rw [mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hη' hs
  refine ((((h.comp h1).const_mul ((1+η)^(5/6:ℝ))).sub h).div_const η).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have h3 : (1+η)^(5/6:ℝ) * ((1+η)*s)^(-(5/6):ℝ) = s^(-(5/6):ℝ) := by
    rw [Real.mul_rpow hη'.le hs'.le, ← mul_assoc, ← Real.rpow_add hη', add_neg_cancel,
      Real.rpow_zero, one_mul]
  simp only [Function.comp_apply]
  rw [← mul_assoc, h3]; ring

/-- **The slopes follow from the law.** If s^{-5/6} (φ(s) - φ(0)) → c, then all lines above φ that
touch it at a small s have slope close to (5/6) c s^{-1/6}. -/
theorem above_law (h : Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (φ s - φ 0)) (𝓝[>] 0) (𝓝 c))
    (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p, Above φ s p → |s^(1/6:ℝ) * p - 5/6*c| ≤ ε := by
  have h1 := Metric.tendsto_nhds.1 (chord_limit c) (ε/2) (half_pos hε)
  obtain ⟨a, ha, ha0⟩ := ((h1.filter_mono (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi 0) =>
    (mem_Ioi.1 hx).ne')).and self_mem_nhdsWithin).exists
  obtain ⟨b, ⟨hb, hb0⟩, hb1⟩ := (((h1.filter_mono (nhdsWithin_mono 0 fun x (hx : x ∈ Iio 0) =>
    (mem_Iio.1 hx).ne)).and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num)))).exists
  have ha0' : 0 < a := ha0
  have hb0' : b < 0 := hb0
  filter_upwards [Metric.tendsto_nhds.1 (chord_law h (by linarith : -1 < a)) (ε/2) (half_pos hε),
    Metric.tendsto_nhds.1 (chord_law h hb1) (ε/2) (half_pos hε), self_mem_nhdsWithin]
    with s h2 h3 hs p hp
  have hs' : 0 < s := hs
  rw [Real.dist_eq, abs_lt] at ha hb h2 h3
  have hw : 0 < s^(-(5/6):ℝ) := by positivity
  have hsp : s^(1/6:ℝ) = s^(-(5/6):ℝ) * s := by
    nth_rw 3 [← Real.rpow_one s]
    rw [← Real.rpow_add hs']; norm_num
  have key (η : ℝ) (hη : -1 < η) :
      s^(-(5/6):ℝ) * (φ ((1+η)*s) - φ s) ≤ s^(1/6:ℝ) * p * η := by
    have h4 := hp ((1+η)*s) (mul_nonneg (by linarith) hs'.le)
    rw [hsp]
    refine (mul_le_mul_of_nonneg_left (show _ ≤ p*(η*s) by linarith) hw.le).trans_eq (by ring)
  have k1 := (div_le_iff₀ ha0').2 (key a (by linarith))
  have k2 := (le_div_iff_of_neg hb0').2 (key b hb1)
  exact abs_le.2 ⟨by linarith [ha.1, h2.1], by linarith [hb.2, h3.2]⟩

/-! ### The slopes of P -/

theorem PriceLaw.zero (h : PriceLaw c) :
    Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (priceP s - priceP 0)) (𝓝[>] 0) (𝓝 c) := by
  rw [priceP_zero]; exact h

/-- The right derivative of P. -/
def rightP (s : ℝ) : ℝ := derivWithin priceP (Ioi s) s

theorem rightP_above (hs : 0 < s) : Above priceP s (rightP s) := by
  have h1 := (priceP_concave.neg.differentiableWithinAt_Ioi_of_mem_interior
    (by rwa [interior_Ici] : s ∈ interior (Ici (0:ℝ)))).neg
  rw [neg_neg] at h1
  exact above_right priceP_concave hs h1.hasDerivWithinAt

theorem rightP_eq (h : DifferentiableAt ℝ priceP s) : rightP s = deriv priceP s :=
  h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi s)

/-- **The slope of P near zero** is (5/6) c s^{-1/6}, for the derivative and for both one-sided
derivatives. -/
theorem price_slope (h : PriceLaw c) (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p,
    HasDerivAt priceP p s ∨ HasDerivWithinAt priceP p (Ioi s) s ∨
      HasDerivWithinAt priceP p (Iio s) s → |s^(1/6:ℝ) * p - 5/6*c| ≤ ε := by
  filter_upwards [above_law h.zero hε, self_mem_nhdsWithin] with s h1 hs p hp
  refine h1 p ?_
  rcases hp with hp | hp | hp
  · exact above_right priceP_concave hs hp.hasDerivWithinAt
  · exact above_right priceP_concave hs hp
  · exact above_left priceP_concave hs hp

theorem rightP_law (h : PriceLaw c) :
    Tendsto (fun s : ℝ => s^(1/6:ℝ) * rightP s) (𝓝[>] 0) (𝓝 (5/6*c)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [above_law h.zero (half_pos hε), self_mem_nhdsWithin] with s h1 hs
  rw [Real.dist_eq]
  exact (h1 _ (rightP_above hs)).trans_lt (half_lt_self hε)

end OracleCount.PriceLimit
