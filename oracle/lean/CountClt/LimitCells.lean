module

public import SharpCount.SampleTube
import Mathlib.Tactic

/-! # Summing over finitely many cells of a window

The version of `sum_cells` for a window with M cells, where M does not depend on n. All cells have
their likely property at once, up to a small probability. A cell with energy above one is bounded
with Lemma 2 of `oracle/notes/sharp-count-lean.md`. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot SharpRisk SharpCount

/-- The sum over M cells of length h, on the complement of an unlikely event. The numbers A and s
are free. -/
theorem window_cells : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Good : ℝ → Finset ℝ → Prop) (ε₀ ν : ℝ),
    Likely Good ε₀ ν → ∀ (f g : ℝ → ℝ), Dens f g → ∀ (n : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 →
    ∀ (t₀ h : ℝ) (M : ℕ), 0 ≤ t₀ → 0 < h → h ≤ 1/2 → t₀+M*h ≤ 1 → 1 ≤ (n:ℝ)*h →
    1/√((n:ℝ)*h) < ε₀ → ∀ A s : ℝ, 1 ≤ A → 0 < s →
    ∃ Bad : Set (Fin n → ℝ), (iidLaw (densLaw f) n).real Bad ≤ C*M*(ν + 1/(A^2*s)) ∧
      ∀ X ∉ Bad, Reg f X ∧ (∀ i, 0 < f (X i)) ∧ ∀ B, FreePartition B → ∀ E : ℝ,
        HasEnergyOn (timeCurve f X B T) t₀ (t₀+M*h) E → ∀ a, 1/T ≤ a → ∀ Z : Set ℝ → ℝ,
        (∀ p q r, p ≤ q → q ≤ r → Z (Ioc p r) ≤ Z (Ioc p q) + Z (Ioc q r)) →
        (∀ S, Z S ≤ max (upsTime f X B S) (tubeTime a T f X B S)) → ∀ δ : ℝ, 0 ≤ δ →
        (∀ p, 0 ≤ p → p+h ≤ 1 → HasEnergyOn (timeCurve f X B T) p (p+h) 1 →
          Good (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) →
          Z (Ioc p (p+h)) ≤ √((n:ℝ)*h)*δ) →
        Z (Ioc t₀ (t₀+M*h)) ≤ √((n:ℝ)*h)*(M*δ + C*A*E + s) := by
  obtain ⟨C₁, hC₁, hfail⟩ := cell_failure
  obtain ⟨C₂, hC₂, H⟩ := cell_bounds
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro Good ε₀ ν hG f g hD n T hT hn t₀ h M ht0 hh hh2 ht1 hnh hε A s hA hs
  have := hD.prob
  let μ := iidLaw (densLaw f) n
  have hn0 : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  have hν : 0 ≤ ν := by
    obtain ⟨F, -, h2, -⟩ := hfail Good ε₀ ν hG f g hD n 0 h hn0 le_rfl hh (by linarith) hh2 hnh hε
    have := measureReal_nonneg.trans h2
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have hcell (j : ℕ) (hj : j < M) : 0 ≤ t₀+j*h ∧ t₀+j*h+h ≤ 1 := by
    have h1 : ((j:ℕ):ℝ)+1 ≤ M := by exact_mod_cast hj
    exact ⟨by positivity, by nlinarith⟩
  choose Q V h0 _ _ hV hb using H f g hD n T hT hn h hh hh2 hnh
  have hF (j : ℕ) : ∃ F : Set (Fin n → ℝ), μ.real F ≤ C₁*ν ∧ (j < M → ∀ X ∉ F,
      Good (1/√((n:ℝ)*h)) (windowJumps (t₀+j*h) h (times f X))) := by
    by_cases hj : j < M
    · obtain ⟨F, -, h2, h3⟩ := hfail Good ε₀ ν hG f g hD n (t₀+j*h) h hn0 (hcell j hj).1 hh
        (hcell j hj).2 hh2 hnh hε
      exact ⟨F, h2, fun _ => h3⟩
    · exact ⟨∅, by rw [measureReal_empty]; positivity, fun h => (hj h).elim⟩
  choose F hFp hFg using hF
  let W (X : Fin n → ℝ) := ∑ j ∈ Finset.range M, V (t₀+j*h) X
  have hW0 (X) : 0 ≤ W X := Finset.sum_nonneg fun j _ => (h0 _ X).2
  have hWi : Integrable W μ := integrable_finsetSum _ fun j _ => (hV _).1
  have hWm : (∫ X, W X ∂μ) ≤ M*C₂ := by
    rw [integral_finsetSum _ fun j _ => (hV _).1]
    refine (Finset.sum_le_sum fun j _ => (hV _).2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hAs : 0 < A^2*s := by positivity
  let S := {X | A^2*s ≤ W X}
  have hS : μ.real S ≤ M*C₂/(A^2*s) := by
    rw [le_div_iff₀' hAs]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hW0) hWi _).trans hWm
  let Null := {X | ¬(Reg f X ∧ (∀ i, 0 < f (X i)) ∧ ∀ j : ℕ, 0 ≤ t₀+j*h → t₀+j*h+h ≤ 1 →
    ∀ B, FreePartition B → ∀ A E : ℝ, 1 ≤ A →
      HasEnergyOn (timeCurve f X B T) (t₀+j*h) (t₀+j*h+h) E → ∀ a, 1/T ≤ a →
      max (upsTime f X B (Ioc (t₀+j*h) (t₀+j*h+h)))
          (tubeTime a T f X B (Ioc (t₀+j*h) (t₀+j*h+h))) ≤
        √((n:ℝ)*h)*((if E ≤ 1 then Q (t₀+j*h) X else C₂*A*E) + V (t₀+j*h) X/A^2))}
  have hN : μ.real Null = 0 := by
    have h1 : ∀ᵐ X ∂μ, X ∉ Null := by
      filter_upwards [hD.reg n, hD.positive n, ae_all_iff.mpr fun j : ℕ => hb (t₀+j*h)]
        with X h1 h2 h3
      exact not_not.mpr ⟨h1, h2, h3⟩
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr h1, ENNReal.toReal_zero]
  refine ⟨Null ∪ ((⋃ j ∈ Finset.range M, F j) ∪ S), ?_, ?_⟩
  · have h1 := measureReal_union_le (μ := μ) Null ((⋃ j ∈ Finset.range M, F j) ∪ S)
    have h2 := measureReal_union_le (μ := μ) (⋃ j ∈ Finset.range M, F j) S
    have h3 := measureReal_biUnion_finset_le (μ := μ) (Finset.range M) F
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range M) => hFp j
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
    have h5 : (M:ℝ)*(C₁*ν) ≤ M*(max C₁ C₂*ν) := by gcongr; exact le_max_left _ _
    have h6 : (M:ℝ)*C₂/(A^2*s) ≤ M*max C₁ C₂/(A^2*s) := by gcongr; exact le_max_right _ _
    calc _ ≤ (M:ℝ)*(max C₁ C₂*ν) + M*max C₁ C₂/(A^2*s) := by linarith
      _ = _ := by ring
  · intro X hX
    simp only [mem_union, not_or, mem_iUnion, not_exists] at hX
    obtain ⟨x1, x2, x3⟩ := hX
    obtain ⟨hr, hpos, hbd⟩ := not_not.mp x1
    refine ⟨hr, hpos, fun B hB E hE a ha Z hZ hZm δ hδ hZc => ?_⟩
    obtain ⟨e, he1, he2⟩ := energy_cells hh hE
    have hTa : 0 < a := lt_of_lt_of_le (by positivity) ha
    have hC0 : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hC1 : 0 ≤ max C₁ C₂ := by linarith
    have hstep (j) (hj : j ∈ Finset.range M) : Z (Ioc (t₀+j*h) (t₀+j*h+h)) ≤
        √((n:ℝ)*h)*(δ + max C₁ C₂*A*e j + V (t₀+j*h) X/A^2) := by
      have hj' := Finset.mem_range.mp hj
      obtain ⟨c1, c2⟩ := hcell j hj'
      have h1 := he1 j hj'
      have h2 := h1.nonneg
      have h3 := (h0 (t₀+j*h) X).2
      have h4 : 0 ≤ V (t₀+j*h) X/A^2 := by positivity
      have h5 : 0 ≤ max C₁ C₂*A*e j := by positivity
      by_cases h6 : e j ≤ 1
      · refine (hZc _ c1 c2 (h1.mono le_rfl le_rfl h6) (hFg j hj' X (x2 j hj))).trans ?_
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      · have h7 := hbd j c1 c2 B hB A (e j) hA h1 a ha
        rw [ite_eq_right h6] at h7
        refine (hZm _).trans (h7.trans ?_)
        have h8 : C₂*A*e j ≤ max C₁ C₂*A*e j := by gcongr
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have hZ0 : Z ∅ ≤ 0 := by
      have h1 := hZm ∅
      rwa [(upsTime_sub f X B).empty, (tubeTime_sub hD hTa T X B).empty, max_self] at h1
    refine (sum_equal_cells hZ0 hh.le hZ t₀ M).trans ((Finset.sum_le_sum hstep).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : W X/A^2 ≤ s := by
      rw [div_le_iff₀ (by positivity)]
      have : ¬ A^2*s ≤ W X := x3
      linarith
    have h2 : max C₁ C₂*A*∑ j ∈ Finset.range M, e j ≤ max C₁ C₂*A*E := by gcongr
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    change _ + _ + W X/A^2 ≤ _
    linarith

end OracleCount.CLT
