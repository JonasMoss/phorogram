module

public import RegularSecond.Maxima.Lower

/-! # Polynomial failure probability for the lower bound on a Gaussian maximum

Retain the exponential bounds for the enlargement and the gradient event
in Maxima.maxima_lower, before the final comparison with ε. -/

open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace Maxima

section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- The lower half for a family of size $e^{L^2/2}$. -/
theorem maxima_lower_rate (A : ι → Matrix κ κ ℝ) (b : ι → κ → ℝ) {q ε s δ L : ℝ}
    (hε : ε ∈ Ioo (0:ℝ) 1) (hsε : 16000 * s = ε ^ 2) (hδs : 2600 * δ = s ^ 2)
    (hN : (Fintype.card ι : ℝ) = exp (L ^ 2 / 2)) (hL : 4 ≤ s * L)
    (hs : ∀ i, (A i).IsSymm) (hq : ∀ i, OpBound (A i) q) (hqL : q * L ≤ δ)
    (hv : ∀ i, |gVar (A i) (b i) - 1| ≤ δ)
    (hc : ∀ i j, i ≠ j → gCov (A i) (b i) (A j) (b j) ≤ δ) :
    (normalLaw κ).real {w | ∀ i, gForm (A i) (b i) w < (1 - ε) * L} ≤
      8 * exp (-(ε ^ 2 * L ^ 2 / 1440)) := by
  have h0 : 0 < s := by nlinarith [hε.1, pow_pos hε.1 2]
  have hδ : 0 ≤ δ := by nlinarith [sq_nonneg s]
  have hU := union_lower A b hε h0 hsε.le hδ hδs.le hN hL hs hq hqL hv hc
  obtain ⟨e0, e1⟩ := hε
  have hs1 : s ≤ 1 := by nlinarith
  have hδ1 : δ ≤ 1/32 := by nlinarith
  have hL0 : 0 < L := by
    by_contra h
    nlinarith [mul_nonneg h0.le (neg_nonneg.2 (not_lt.1 h))]
  set S := ⋃ i, {w | (1 - ε / 2) * L ≤ gForm (A i) (b i) w}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun i =>
    measurableSet_le measurable_const (measurable_gForm _ _)
  set r := ε / 12 * L with hr
  have hr0 : 0 < r := by positivity
  have hrL : r ≤ L := by nlinarith
  set B := {w : κ → ℝ | ∀ a ∈ S, r ≤ nrm (w - a)}
  set D := ⋃ i, {w : κ → ℝ | 2 < nrm (A i *ᵥ w)}
  have hv2 (i : ι) : gVar (A i) (b i) ≤ 2 := by linarith [(abs_le.1 (hv i)).2]
  have hsub : {w | ∀ i, gForm (A i) (b i) w < (1 - ε) * L} ⊆ B ∪ D := by
    intro w hw
    by_contra h
    rw [mem_union, not_or] at h
    obtain ⟨hB, hD⟩ := h
    simp only [B, mem_ofPred_eq, not_forall, not_le] at hB
    obtain ⟨a, ha, har⟩ := hB
    obtain ⟨i, hi⟩ := mem_iUnion.1 ha
    have hD' : nrm (A i *ᵥ w) ≤ 2 := not_lt.1 fun hh => hD (mem_iUnion.2 ⟨i, hh⟩)
    have hqr : q * r ≤ 1/2 := (mul_le_mul_of_nonneg_left hrL (hq i).1).trans (by linarith)
    have h1 := form_step (hs i) (hq i) (hv2 i) hqr hD' har.le
    have h2 : (1 - ε / 2) * L ≤ gForm (A i) (b i) a := hi
    have h3 : gForm (A i) (b i) w < (1 - ε) * L := hw i
    rw [hr] at h1; linarith
  have hBb : (normalLaw κ).real B ≤ 6 * exp (-(ε ^ 2 * L ^ 2 / 1440)) := by
    have h1 := enlarge_coord hS hr0
    have hB0 : 0 ≤ (normalLaw κ).real B := measureReal_nonneg
    have h2 : (normalLaw κ).real B ≤
        6 * exp (11 * s * L ^ 2) * ((normalLaw κ).real B * (normalLaw κ).real S) := by
      nlinarith [mul_le_mul_of_nonneg_left hU hB0]
    have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [mul_assoc, ← exp_add] at h3
    have h4 : exp (11 * s * L ^ 2 + -(r ^ 2 / 5)) ≤ exp (-(ε ^ 2 * L ^ 2 / 1440)) := by
      refine exp_le_exp.2 ?_
      have : s = ε ^ 2 / 16000 := by linarith
      rw [hr, this]
      nlinarith [show 0 ≤ ε ^ 2 * L ^ 2 by positivity]
    linarith
  have hDb : (normalLaw κ).real D ≤ 2 * exp (-(ε ^ 2 * L ^ 2 / 1440)) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun i _ =>
      mulVec_tail (hq i) (hv2 i) (r := 4 * L) (by positivity) (by linarith)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN, mul_left_comm, ← exp_add]
    have h4 : exp (L ^ 2 / 2 + -((4 * L) ^ 2 / 5)) ≤ exp (-L ^ 2) :=
      exp_le_exp.2 (by nlinarith [sq_nonneg L])
    have h5 : exp (-L ^ 2) ≤ exp (-(ε ^ 2 * L ^ 2 / 1440)) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right (show ε ^ 2 ≤ 1 by nlinarith) (sq_nonneg L)]
    linarith
  have := (measureReal_mono hsub).trans (measureReal_union_le (μ := normalLaw κ) B D)
  linarith

end
end Maxima

theorem maximaLowerRate : ∀ ε ∈ Ioo (0:ℝ) 1, ∃ δ > (0:ℝ), ∃ N₀ : ℝ,
  ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (A : ι → Matrix κ κ ℝ) (b : ι → κ → ℝ) (q : ℝ),
    N₀ ≤ Fintype.card ι → (∀ i, (A i).IsSymm) → (∀ i, OpBound (A i) q) →
    q * gLevel (Fintype.card ι) ≤ δ → (∀ i, |gVar (A i) (b i) - 1| ≤ δ) →
    (∀ i j, i ≠ j → gCov (A i) (b i) (A j) (b j) ≤ δ) →
    (normalLaw κ).real {w | ∀ i, gForm (A i) (b i) w < (1 - ε) * gLevel (Fintype.card ι)} ≤ 8 * (Fintype.card ι : ℝ) ^ (-(ε ^ 2 / 720)) := by
  intro ε hε
  have h0 := hε.1
  set s := ε ^ 2 / 16000 with hs
  have hs0 : 0 < s := by positivity
  refine ⟨s ^ 2 / 2600, by positivity, exp ((4 / s) ^ 2 / 2), ?_⟩
  intro κ ι _ _ A b q hN hsy hq hqL hv hc
  have hN1 : (1:ℝ) ≤ Fintype.card ι := (one_le_exp (by positivity)).trans hN
  rw [rpow_def_of_pos (show (0:ℝ) < Fintype.card ι by linarith),
    show log (Fintype.card ι) * -(ε ^ 2 / 720) =
      -(ε ^ 2 * gLevel (Fintype.card ι) ^ 2 / 1440) by rw [gLevel_sq hN1]; ring]
  refine Maxima.maxima_lower_rate A b hε (s := s) (δ := s ^ 2 / 2600) (by rw [hs]; ring) (by ring)
    (eq_exp_gLevel hN1) ?_ hsy hq hqL hv hc
  have h1 : (4 / s) ^ 2 ≤ gLevel (Fintype.card ι) ^ 2 := by
    have := (le_log_iff_exp_le (by linarith)).2 hN
    rw [gLevel_sq hN1]; linarith
  have h2 := (abs_le_of_sq_le_sq' h1 (gLevel_nonneg _)).2
  rw [div_le_iff₀ hs0] at h2
  linarith

end OracleCount.RegularSecond
