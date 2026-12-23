module

public import GridH1.LowerCoarse
public import GridH1.LowerSmall
public import GridH1.VisitBound

/-! # The order of the number of bins on a grid, for f in H¹[0,1] with f > 0

For n^{1/3} ≤ G ≤ n^{3/4} the least and the largest number of occupied bins of the minimizers on
the grid with G cells have the order n^{4/15} G^{1/5}, in mean and in probability. The upper bound
holds for every such f, the lower bound if f is not constant. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam : ℝ}

/-- The lower bound in probability, for a density on the line. -/
theorem lower_dens (hf : PosDens f g lam) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  have := hf.prob
  obtain ⟨c₁, D, hc₁, hD, h1⟩ := lower_coarse hf hne (visitBound hf) hδ
  obtain ⟨c₂, hc₂, h2⟩ := lower_small hf.toDens hne hD hδ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [h1, h2] with n h1 h2 G hG hGn
  have hJ := gridOrder_nonneg (n := n) (G := G)
  rcases le_total (D*(n:ℝ)^(1/3:ℝ)) G with h | h
  · refine (measureReal_mono fun X hX => ?_).trans (h1 G h hGn)
    exact lt_of_lt_of_le hX (mul_le_mul_of_nonneg_right (min_le_left _ _) hJ)
  · refine (measureReal_mono fun X hX => ?_).trans (h2 G hG h)
    exact lt_of_lt_of_le hX (mul_le_mul_of_nonneg_right (min_le_right _ _) hJ)

/-- A positive density in H¹[0,1] is bounded below on the line after extension. -/
theorem _root_.OracleCount.H1Density.posDens (h : H1Density f)
    (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    ∃ lam, PosDens (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) lam := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
    ⟨0, by simp⟩ h.dens.cont.continuousOn
  refine ⟨ext f x₀, { h.dens with pos := ?_, low := fun x => ?_ }⟩
  · rw [ext_eq hx₀]; exact h0 x₀ hx₀
  · have h1 := hmin (clip_mem x)
    have h2 : ext f (max 0 (min x 1)) = ext f x := by rw [ext_eq (clip_mem x)]; rfl
    exact h2 ▸ h1

theorem ext_counts (f : ℝ → ℝ) (n G : ℕ) : gridMinOf (n := n) (ext f) G = gridMinOf f G ∧
    gridMaxOf (n := n) (ext f) G = gridMaxOf f G := counts_congr fun _ hx => ext_eq hx

/-- **Lower bound in probability.** -/
theorem grid_lower_probability (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  obtain ⟨lam, hf⟩ := h.posDens h0
  obtain ⟨x, hx, hx'⟩ := hne
  have h1 := lower_dens hf ⟨x, hx, by rwa [ext_eq hx]⟩ hδ
  simpa only [(ext_counts f _ _).1, h.law_ext] using h1

/-- **Upper bound in mean**, for all n. The uniform density is included. -/
theorem grid_upper_mean (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ n G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  obtain ⟨lam, hf⟩ := h.posDens h0
  simpa only [(ext_counts f _ _).2, h.law_ext] using max_upper hf (visitBound hf)

/-- **Order of both counts.** For f in H¹[0,1] with f > 0 on [0,1] and f not constant, the means of
the least and of the largest number of occupied bins of minimizers on the grid have the order
n^{4/15} G^{1/5}, uniformly for n^{1/3} ≤ G ≤ n^{3/4}. -/
theorem grid_count_order (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
    (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ∧
    (∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n) ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  have hp := h.prob
  obtain ⟨c, hc, h1⟩ := grid_lower_probability h h0 hne (δ := 1/2) (by norm_num)
  obtain ⟨C, hC, h2⟩ := grid_upper_mean h h0
  refine ⟨c/2, C, half_pos hc, hC, ?_⟩
  filter_upwards [h1] with n h1 G hG hGn
  have hi := counts_integrable h.dens n G
  have hm := (GridH1.counts_measurable h.dens.cont n G).1
  rw [(ext_counts f n G).1, (ext_counts f n G).2, h.law_ext] at hi
  rw [(ext_counts f n G).1] at hm
  refine ⟨?_, integral_mono hi.1 hi.2 fun X => (counts_range f G X).2.1, h2 n G hG hGn⟩
  set J := (n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)
  have hJ : 0 ≤ J := by positivity
  have h3 := h1 G hG hGn
  have h4 : {X : Fin n → ℝ | gridMinOf f G X < c*J} = {X | c*J ≤ gridMinOf f G X}ᶜ := by
    ext X; simp
  rw [h4, probReal_compl_eq_one_sub (measurableSet_le measurable_const hm)] at h3
  have h5 := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw (densLaw f) n)
    (Eventually.of_forall fun X => (counts_range f G X).1) hi.1 (c*J)
  refine le_trans ?_ h5
  have h6 : 0 ≤ c*J := by positivity
  change _ ≤ _ * (iidLaw (densLaw f) n).real _
  nlinarith

end OracleCount.GridH1
