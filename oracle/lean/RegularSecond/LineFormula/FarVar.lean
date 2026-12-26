module

public import RegularSecond.LineFormula.NearGauss

/-! # The heavy bins far out have a small variance -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineH1
open LineFormula Upper Noise Maxima Formula
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')

theorem tail_small (hw : WeakDensity f) {η : ℝ} (hη : 0 < η) :
    ∃ R₁ : ℕ, ∀ R : ℕ, R₁ ≤ R → (dlaw f).real {x | (R:ℝ) - 2 ≤ |x|} ≤ η := by
  have hp : IsProbabilityMeasure (dlaw f) := hw.isProbability
  have h1 := tendsto_measure_iInter_atTop (μ := dlaw f) (s := fun R : ℕ => {x : ℝ | (R:ℝ) - 2 ≤ |x|})
    (fun R => (measurableSet_le measurable_const measurable_id.abs).nullMeasurableSet)
    (fun R R' h x hx => by
      have h : (R:ℝ) ≤ R' := by exact_mod_cast h
      have hx : (R':ℝ) - 2 ≤ |x| := hx
      change (R:ℝ) - 2 ≤ |x|; linarith) ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ R : ℕ, {x : ℝ | (R:ℝ) - 2 ≤ |x|} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have := mem_iInter.mp hx (⌈|x|⌉₊ + 3)
    have h3 := Nat.le_ceil |x|
    simp only [mem_ofPred_eq] at this
    push_cast at this; linarith
  rw [h2, measure_empty] at h1
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨R₁, h4⟩ := eventually_atTop.mp (h3.eventually_le_const (show (0:ENNReal).toReal < η by simpa))
  exact ⟨R₁, fun R hR => h4 R hR⟩

include hΩ hf

/-- **The far part of a form.** -/
theorem far_form {δ : ℝ} (hδ : 0 < δ) : ∃ R₁ : ℕ, ∀ R : ℕ, R₁ ≤ R → ∀ᶠ n : ℕ in atTop,
    ∀ l : ℝ, 0 < l → ∀ P : Finset ℝ, ∀ G : ℝ × ℝ, 1 / G.1 ≤ 2 * lineCount f' n →
    lineCount f' n ≤ 2 * (1 / G.1) → Cut f n l P G →
    ((farFam f n l R G).gA (dlaw f) P n).IsSymm ∧
    OpBound ((farFam f n l R G).gA (dlaw f) P n) ((1 + √(∫ t, f' t ^ 2)) / n) ∧
    gVar ((farFam f n l R G).gA (dlaw f) P n) 0 ≤ δ * varV f f' n := by
  classical
  have hw := weak hΩ hf
  have hp : IsProbabilityMeasure (dlaw f) := hw.isProbability
  have hF := le_bound hΩ hf
  set F := 1 + √(∫ t, f' t ^ 2)
  have hF0 : 0 < F := by positivity
  have hQ := sq_pos hf
  set Q := ∫ x, f x ^ 2 with hQd
  obtain ⟨R₁, hR₁⟩ := tail_small hw (show 0 < δ * Q / (4 * F) by positivity)
  refine ⟨R₁, fun R hR => ?_⟩
  have ht := hR₁ R hR
  filter_upwards [scale_facts hΩ hf (max 2 (6 * F ^ 2 / (δ * Q)))]
    with n ⟨hn, hb1, hb, _, _⟩ l hl P ⟨h, a⟩ g4 g5 hC
  have hb2 := (le_max_left _ _).trans hb
  have hb := (le_max_right _ _).trans hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < h := hC.1
  dsimp only at g4 g5
  set b := lineCount f' n with hbd
  have hh1 : h ≤ 1 := by
    have : 1 ≤ 1 / h := by linarith
    rwa [le_div_iff₀ hh, one_mul] at this
  have hgood := hC.far (R := R)
  have load : ∀ j ∈ (farFam f n l R (h, a)).J, n * (farFam f n l R (h, a)).c j *
      (dlaw f).real ((farFam f n l R (h, a)).ivl j) ≤ F / n := fun j hj =>
    fam_load hΩ hf hh hn j (Finset.sdiff_subset hj)
  have hq : 0 ≤ F / n := by positivity
  refine ⟨Fam.gA_symm _ _ _ _, Fam.gA_op (dlaw f) n hgood hq load, ?_⟩
  have h2 := (abs_le.mp (Fam.gA_cov (dlaw f) n hgood hgood hq load load)).2
  set J := heavyF f n l h a \ nearJ f n l R (h, a)
  let p (j : ℤ) := (dlaw f).real (cell h a j)
  have e1 : (farFam f n l R (h, a)).cov (dlaw f) n (farFam f n l R (h, a)) =
      2 * n ^ 2 * ∑ i ∈ J, ∑ j ∈ J, 1 / (n ^ 2 * h) * (1 / (n ^ 2 * h)) *
        (dlaw f).real (cell h a i ∩ cell h a j) ^ 2 := rfl
  have e2 : ∀ i ∈ J, ∑ j ∈ J, 1 / (n ^ 2 * h) * (1 / (n ^ 2 * h)) *
      (dlaw f).real (cell h a i ∩ cell h a j) ^ 2 = 1 / (n ^ 2 * h) * (1 / (n ^ 2 * h)) * p i ^ 2 := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · rw [inter_self]
    · intro j _ hij
      rw [(cell_disjoint hh hij.symm).inter_eq]; simp
    · exact fun h => absurd hi h
  have e3 : ∑ i ∈ J, p i ≤ δ * Q / (4 * F) := by
    refine le_trans (le_of_eq_of_le (measureReal_biUnion_finset (fun i _ j _ hij => cell_disjoint hh hij)
      fun j _ => measurableSet_cell h a j).symm (measureReal_mono ?_)) ht
    refine iUnion₂_subset fun j hj x hx => ?_
    obtain ⟨j1, j2⟩ := Finset.mem_sdiff.mp hj
    have h3 : ¬ (-(R:ℝ) + 1 / n ≤ a + j * h ∧ a + (j + 1) * h ≤ R - 1 / n) :=
      fun h3 => j2 (Finset.mem_filter.mpr ⟨j1, h3⟩)
    have n1 : 1 / (n:ℝ) ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hn)
    have x1 := hx.1; have x2 := hx.2
    rw [mem_ofPred_eq, le_abs]
    rw [not_and_or, not_le, not_le] at h3
    rcases h3 with h3 | h3
    · right; linarith
    · left; linarith
  have e4 : ∑ i ∈ J, p i ^ 2 ≤ F * h * (δ * Q / (4 * F)) := by
    calc _ ≤ ∑ i ∈ J, F * h * p i := Finset.sum_le_sum fun i _ => by
          rw [pow_two]
          refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
          exact (mass_short hw hF (by nlinarith)).trans (le_of_eq (by ring))
      _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
  have e5 : (farFam f n l R (h, a)).cov (dlaw f) n (farFam f n l R (h, a)) ≤ δ * Q * b / n ^ 2 := by
    rw [e1, Finset.sum_congr rfl e2, ← Finset.mul_sum]
    calc _ ≤ 2 * n ^ 2 * (1 / (n ^ 2 * h) * (1 / (n ^ 2 * h)) * (F * h * (δ * Q / (4 * F)))) := by gcongr
      _ = δ * Q / 2 * (1 / h) / n ^ 2 := by field_simp; norm_num
      _ ≤ δ * Q / 2 * (2 * b) / n ^ 2 := by gcongr
      _ = _ := by ring
  have e6 : 6 * (F / n) ^ 2 ≤ δ * Q * b / n ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hb
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  change gCov _ 0 _ 0 ≤ _
  have e7 : δ * varV f f' n = δ * Q * b / n ^ 2 + δ * Q * b / n ^ 2 := by
    simp only [varV]; ring
  rw [e7]; linarith

end OracleCount.RegularSecond.LineH1
