module
public import GridCounts.WindowSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Mean error across finitely many windows

For oracle/notes/ratio-one-general.md, §3, Corollary 3. The errors
may all depend on the same data. The bound includes the uncovered
part of the path and the correction for counting closed windows.
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {e : ι → Ω → ℝ} {b : Ω → ℝ} {B D : ℝ}

theorem windowError_moment (he : ∀ i ω, 0 ≤ e i ω) (hb : ∀ ω, 0 ≤ b ω)
    (hi : ∀ i, Integrable (e i) μ) (hr : Integrable b μ)
    (hB : ∀ i, (∫ ω, e i ω ∂μ) ≤ B) (hD : (∫ ω, b ω ∂μ) ≤ D) :
    Integrable (fun ω => windowError (fun i => e i ω) (b ω)) μ ∧
      (∫ ω, |windowError (fun i => e i ω) (b ω)| ∂μ) ≤ Fintype.card ι * (B+1) + D := by
  have hs := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hc := integrable_const (μ := μ) (Fintype.card ι : ℝ)
  have hpos (ω : Ω) : 0 ≤ windowError (fun i => e i ω) (b ω) :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => he i ω) (Nat.cast_nonneg _)) (hb ω)
  refine ⟨(hs.add hc).add hr,?_⟩
  simp only [abs_of_nonneg (hpos _)]
  unfold windowError
  have hsum : Integrable (fun ω => (∑ i, e i ω) + Fintype.card ι) μ := hs.add hc
  rw [integral_add hsum hr,integral_add hs hc,
    integral_finsetSum _ (fun i _ => hi i),integral_const,probReal_univ,one_smul]
  refine add_le_add ?_ hD
  rw [mul_add,mul_one]
  exact add_le_add (by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hB i) le_rfl

/-- With Q = w⁻¹ᐟ² and J = T Q the window term costs at most
(C+1) J / (2R), including the endpoint correction. -/
theorem windowError_scaled [LinearOrder ι] {L U : ι → ℝ} {T R C Q : ℝ}
    (ht : 0 < T) (hR : 0 < R) (hC : 0 ≤ C) (hQ : 1 ≤ Q)
    (hsep : ∀ i j, i < j → U i ≤ L j) (hL : ∀ i, 0 ≤ L i) (hU : ∀ i, U i ≤ 1)
    (hw : ∀ i, 2*R ≤ T*(U i-L i))
    (he : ∀ i ω, 0 ≤ e i ω) (hb : ∀ ω, 0 ≤ b ω)
    (hi : ∀ i, Integrable (e i) μ) (hr : Integrable b μ)
    (hB : ∀ i, (∫ ω, e i ω ∂μ) ≤ C*Q) (hD : (∫ ω, b ω ∂μ) ≤ D) :
    Integrable (fun ω => windowError (fun i => e i ω) (b ω)) μ ∧
      (∫ ω, |windowError (fun i => e i ω) (b ω)| ∂μ) ≤ (C+1)/(2*R) * (T*Q) + D := by
  obtain ⟨hint,hbound⟩ := windowError_moment he hb hi hr hB hD
  refine ⟨hint,hbound.trans (add_le_add ?_ le_rfl)⟩
  have hp := zero_le_one.trans hQ
  calc
    _ ≤ T/(2*R) * (C*Q+Q) :=
      mul_le_mul (window_card ht hR hsep hL hU hw)
        (add_le_add le_rfl hQ) (by positivity) (by positivity)
    _ = _ := by ring

end OracleCount.GridCone
