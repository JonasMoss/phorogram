module

public import GridFine.FineLower
public import GridFine.UpperFine
public import GridCounts.GridOrder

/-! The order of the smallest number of occupied bins on the uniform grid with
G cells, for the density 1/2 + x and n^{1/3} ≤ G ≤ n^{8/9}. It is n^{4/15}
G^{1/5}, in mean and in probability from below. -/

open MeasureTheory Set Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- For every δ > 0 there is c > 0 such that for large n and every grid with
n^{3/4} ≤ G ≤ n^{8/9} all minimizers have at least c n^{4/15} G^{1/5} occupied
bins with probability at least 1-δ. -/
theorem grid_min_lower_fine {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : ℕ, (n:ℝ)^(3/4:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(8/9:ℝ) →
    (iidLaw linearLaw n).real
      {X | gridMinCount G X < c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ))} ≤ δ := by
  obtain ⟨c,hc,h⟩ := grid_min_fine hδ
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn G hG hGn
  refine hn G ?_ ?_
  · calc (n:ℝ)^3 = ((n:ℝ)^(3/4:ℝ))^4 := by
          rw [← rpow_mul_natCast (by positivity),← rpow_natCast]; norm_num
      _ ≤ _ := by gcongr
  · calc (G:ℝ)^9 ≤ ((n:ℝ)^(8/9:ℝ))^9 := by gcongr
      _ = _ := by rw [← rpow_mul_natCast (by positivity),← rpow_natCast]; norm_num

/-- A lower bound with probability one half gives a lower bound for the mean. -/
theorem mean_of_half {n G : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : (iidLaw linearLaw n).real {X | gridMinCount G X < x} ≤ 1/2) :
    x/2 ≤ ∫ X, gridMinCount G X ∂iidLaw linearLaw n := by
  let P := iidLaw linearLaw n
  have h2 : x*P.real {X | x ≤ gridMinCount G X} ≤ ∫ X, gridMinCount G X ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (gridMinCount_nonneg G))
      (gridMinCount_integrable n G) _
  have h3 : 1 ≤ P.real {X | gridMinCount G X < x} + P.real {X | x ≤ gridMinCount G X} := by
    have : (univ : Set (Fin n → ℝ)) =
        {X | gridMinCount G X < x} ∪ {X | x ≤ gridMinCount G X} := by
      ext X; simp [lt_or_ge]
    calc 1 = P.real univ := (probReal_univ).symm
      _ ≤ _ := by rw [this]; exact measureReal_union_le _ _
  calc x/2 = x*(1/2) := by ring
    _ ≤ x*P.real {X | x ≤ gridMinCount G X} := mul_le_mul_of_nonneg_left (by linarith) hx
    _ ≤ _ := h2

/-- **The order on fine grids.** The constants do not depend on n and G. -/
theorem fine_grid_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
    (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(8/9:ℝ) →
    c*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) ≤ ∫ X, gridMinCount G X ∂iidLaw linearLaw n ∧
    ∫ X, gridMinCount G X ∂iidLaw linearLaw n ≤ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) := by
  obtain ⟨c₁,C₁,hc₁,hC₁,h₁⟩ := grid_count_order
  obtain ⟨c₂,hc₂,h₂⟩ := grid_min_lower_fine (δ := 1/2) (by norm_num)
  obtain ⟨C₂,hC₂,N,h₃⟩ := grid_min_upper_fine
  refine ⟨min c₁ (c₂/2),max C₁ C₂,by positivity,by positivity,?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop (max N 1)] with n hn₁ hn₂ hN G hG hGn
  have hJ : 0 ≤ (n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ) := by positivity
  rcases le_total (G:ℝ) ((n:ℝ)^(3/4:ℝ)) with h|h
  · obtain ⟨r1,r2,r3⟩ := hn₁ G hG h
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hJ).trans r1,
      (r2.trans r3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ)⟩
  · constructor
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hJ).trans ?_
      have := mean_of_half (by positivity) (hn₂ G h hGn)
      linarith
    · refine (h₃ n G ((le_max_left _ _).trans hN) h (hGn.trans ?_)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hJ)
      have h1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hN
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le h1 (by norm_num)

end OracleCount.GridFine
