module

public import GridH1.CountOrder
public import GridH1.SpotLower
public import GridH1.ZeroOrder

/-! # The order of the number of bins on a grid, for f in H¹[0,1] with zeros

The lower bound n^{4/15} G^{1/5} holds for every f in H¹[0,1] that is not constant, without a
condition on the zeros of f. With the upper bound for zeros of exponent below 2 both counts have
this order. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ}

/-- The lower bound in probability, for a density on the line that may have zeros. -/
theorem lower_dens_all (hf : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  have := hf.prob
  obtain ⟨c₁, D, hc₁, hD, h1⟩ := spot_coarse hf hne hδ
  obtain ⟨c₂, hc₂, h2⟩ := lower_small hf hne hD hδ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [h1, h2] with n h1 h2 G hG hGn
  have hJ := gridOrder_nonneg (n := n) (G := G)
  rcases le_total (D*(n:ℝ)^(1/3:ℝ)) G with h | h
  · refine (measureReal_mono fun X hX => ?_).trans (h1 G h hGn)
    exact lt_of_lt_of_le hX (mul_le_mul_of_nonneg_right (min_le_left _ _) hJ)
  · refine (measureReal_mono fun X hX => ?_).trans (h2 G hG h)
    exact lt_of_lt_of_le hX (mul_le_mul_of_nonneg_right (min_le_right _ _) hJ)

/-- **Lower bound in probability**, for every f in H¹[0,1] that is not constant. -/
theorem grid_lower_probability_all (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  obtain ⟨x, hx, hx'⟩ := hne
  have h1 := lower_dens_all h.dens ⟨x, hx, by rwa [ext_eq hx]⟩ hδ
  simpa only [(ext_counts f _ _).1, h.law_ext] using h1

/-- **Lower bound in mean**, for every f in H¹[0,1] that is not constant. -/
theorem grid_lower_mean (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n := by
  have hp := h.prob
  obtain ⟨c, hc, h1⟩ := grid_lower_probability_all h hne (δ := 1/2) (by norm_num)
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [h1] with n h1 G hG hGn
  have hi := (counts_integrable h.dens n G).1
  have hm := (GridH1.counts_measurable h.dens.cont n G).1
  rw [(ext_counts f n G).1, h.law_ext] at hi
  rw [(ext_counts f n G).1] at hm
  set J := (n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)
  have hJ : 0 ≤ J := by positivity
  have h3 := h1 G hG hGn
  have h4 : {X : Fin n → ℝ | gridMinOf f G X < c*J} = {X | c*J ≤ gridMinOf f G X}ᶜ := by
    ext X; simp
  rw [h4, probReal_compl_eq_one_sub (measurableSet_le measurable_const hm)] at h3
  have h5 := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw (densLaw f) n)
    (Eventually.of_forall fun X => (counts_range f G X).1) hi (c*J)
  refine le_trans ?_ h5
  have h6 : 0 ≤ c*J := by positivity
  change _ ≤ _ * (iidLaw (densLaw f) n).real _
  nlinarith

/-- **Order of both counts, with zeros.** For f in H¹[0,1] that is not constant and whose zeros have
exponents below 2, the means of the least and of the largest number of occupied bins of minimizers
on the grid have the order n^{4/15} G^{1/5}, uniformly for n^{1/3} ≤ G ≤ n^{3/4}. -/
theorem grid_count_order_zero (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hzero : ∀ z ∈ Icc (0:ℝ) 1, f z = 0 → PowerZero f (deriv f) z) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
    (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ∧
    (∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n) ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  have hp := h.prob
  obtain ⟨c, hc, h1⟩ := grid_lower_mean h hne
  obtain ⟨C, hC, h2⟩ := grid_upper_zero h hzero one_pos
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h1] with n h1 G hG hGn
  have hi := counts_integrable h.dens n G
  rw [(ext_counts f n G).1, (ext_counts f n G).2, h.law_ext] at hi
  exact ⟨h1 G hG hGn, integral_mono hi.1 hi.2 fun X => (counts_range f G X).2.1,
    h2 n G hG (by rwa [one_mul])⟩

end OracleCount.GridH1
