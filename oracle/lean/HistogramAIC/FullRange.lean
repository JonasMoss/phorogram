module
public import HistogramAIC.Regret
import Mathlib.Tactic

/-! Full-range selection without uniform absolute concentration at small counts.
See oracle/notes/count-optimism.md, section 6. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC

/-- A is a random envelope and b is a deterministic approximation scale
(e.g. a small constant times T/k). Only one affordable competitor is needed. -/
structure Controls {ι : Type*} (D C b : ι → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  lower : ∀ i, b i ^ 2 ≤ D i
  error : ∀ i, |C i - D i| ≤ A * b i
  benchmark : ∃ i, D i ≤ A^2

/-- Both minimisers have controlled approximation scale. This remains
true even if a large score discrepancy is possible for very coarse fits. -/
theorem Controls.localize {ι : Type*} {D C b : ι → ℝ} {A : ℝ}
    (h : Controls D C b A) {a o : ι} (ha : ∀ i, C a ≤ C i) (ho : ∀ i, D o ≤ D i) :
    b a ≤ 2*A ∧ b o ≤ A ∧ D a ≤ 4*A^2 := by
  obtain ⟨i,hi⟩ := h.benchmark
  have h0 := h.nonneg
  have hlo := (ho i).trans hi
  have hbo : b o ≤ A := by nlinarith [h.lower o]
  have hc : D a ≤ 2*A^2 + A*b a := by
    linarith only [ha o,hlo,(abs_le.mp (h.error a)).1,(abs_le.mp (h.error o)).2,
      mul_le_mul_of_nonneg_left hbo h0]
  have hba : b a ≤ 2*A := by
    by_contra! hlt
    nlinarith [h.lower a,mul_pos (sub_pos.mpr hlt) (show 0 < b a + A by linarith)]
  exact ⟨hba,hbo,by nlinarith [mul_le_mul_of_nonneg_left hba h0]⟩

theorem Controls.regret {ι : Type*} {D C b : ι → ℝ} {A R U : ℝ}
    (h : Controls D C b A) {a o : ι} (ha : ∀ i, C a ≤ C i) (ho : ∀ i, D o ≤ D i)
    (hr : 0 < R) (hu : 0 ≤ U) (he : ∀ i, b i ≤ R → |C i - D i| ≤ U) :
    D a - D o ≤ 2*U + 8/R * A^3 := by
  obtain ⟨h1,h2,h3⟩ := h.localize ha ho
  have h0 := h.nonneg
  rcases le_total (2*A) R with hl|hl
  · have h4 : 0 ≤ 8/R * A^3 := by positivity
    linarith [(abs_le.mp (he a (h1.trans hl))).1,
      (abs_le.mp (he o (by linarith))).2,ha o]
  · have h4 : 4*A^2 ≤ 8/R * A^3 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg A)]
    linarith [h.lower o,sq_nonneg (b o)]

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- a minimises the training cost plus exact expected optimism, o minimises
the true loss. Both search the whole family. The fine-scale error U need
only cover indices with b ≤ R. -/
theorem full_regret {D S : Ω → ι → ℝ} {A U : Ω → ℝ} {R : ℝ} {b : ι → ℝ}
    (hr : 0 < R) (hA : Integrable (fun ω => A ω ^ 3) μ) (hU : Integrable U μ)
    (hc : ∀ᵐ ω ∂μ, Controls (D ω) (corrected μ D S ω) b (A ω))
    (he : ∀ᵐ ω ∂μ, 0 ≤ U ω ∧ ∀ i, b i ≤ R →
      |corrected μ D S ω i - D ω i| ≤ U ω)
    (a o : Ω → ι)
    (ha : ∀ᵐ ω ∂μ, ∀ i, corrected μ D S ω (a ω) ≤ corrected μ D S ω i)
    (ho : ∀ᵐ ω ∂μ, ∀ i, D ω (o ω) ≤ D ω i)
    (ia : Integrable (fun ω => D ω (a ω)) μ)
    (io : Integrable (fun ω => D ω (o ω)) μ) :
    (∫ ω, D ω (a ω) ∂μ) - (∫ ω, D ω (o ω) ∂μ) ∈
      Set.Icc 0 (2 * (∫ ω, U ω ∂μ) + 8/R * (∫ ω, A ω ^ 3 ∂μ)) := by
  refine ⟨sub_nonneg.mpr (integral_mono_ae io ia (ho.mono fun ω h => h (a ω))),?_⟩
  have h := integral_mono_ae (ia.sub io) ((hU.const_mul 2).add (hA.const_mul (8/R)))
    (show ∀ᵐ ω ∂μ, D ω (a ω) - D ω (o ω) ≤ 2 * U ω + 8/R * A ω ^ 3 from by
      filter_upwards [hc,he,ha,ho] with ω h e g f
      exact h.regret g f hr e.1 e.2)
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rwa [integral_sub ia io,integral_add (hU.const_mul 2) (hA.const_mul (8/R)),
    integral_const_mul,integral_const_mul] at h

/-- First take the sample size to infinity, then remove the fixed cutoff.
The two indices and the underlying spaces may vary with sample size. -/
theorem remove_cutoff {d : ℕ → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, d n ∈ Set.Icc 0 (2 * u n + 8/R * K)) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R,hr⟩ := exists_gt (16*K/ε)
  have hr' : 0 < R := lt_of_le_of_lt (by positivity) hr
  have hs : 8/R * K < ε/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr']
    linarith [(div_lt_iff₀ hε).mp hr]
  obtain ⟨u,hu,hd⟩ := h R hr'
  filter_upwards [hd,hu.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with n hn hl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn.1]
  linarith [hn.2]

/-- One row of an experiment. The choice of count, paths, candidates and
law can all vary with n. The gap is computed before taking a minimum. -/
structure Row where
  Space : Type
  space : MeasurableSpace Space
  law : @Measure Space space
  Index : Type
  loss : Space → Index → ℝ
  score : Space → Index → ℝ
  weight : Index → ℝ
  envelope : Space → ℝ
  cic : Space → Index
  oracle : Space → Index

namespace Row
attribute [local instance] space

def difference (r : Row) :=
  (∫ x, r.loss x (r.cic x) ∂r.law) - ∫ x, r.loss x (r.oracle x) ∂r.law

def criterion (r : Row) := corrected r.law r.loss r.score

structure Valid (r : Row) (K : ℝ) : Prop where
  prob : IsProbabilityMeasure r.law
  gap_int : ∀ i, Integrable (gap r.loss r.score i) r.law
  cic_min : ∀ᵐ x ∂r.law, ∀ i, r.criterion x (r.cic x) ≤ r.criterion x i
  oracle_min : ∀ᵐ x ∂r.law, ∀ i, r.loss x (r.oracle x) ≤ r.loss x i
  cic_int : Integrable (fun x => r.loss x (r.cic x)) r.law
  oracle_int : Integrable (fun x => r.loss x (r.oracle x)) r.law
  bound : ∀ᵐ x ∂r.law, Controls (r.loss x) (r.criterion x) r.weight (r.envelope x)
  cube_int : Integrable (fun x => r.envelope x ^ 3) r.law
  cube_le : (∫ x, r.envelope x ^ 3 ∂r.law) ≤ K

/-- Local uniform L¹ calibration suffices even if the optimisation ranges
over the entire family. No assumption on the selected indices is needed. -/
theorem oracle_limit (r : ℕ → Row) {K : ℝ} (hk : 0 ≤ K)
    (hr : ∀ᶠ n in atTop, (r n).Valid K)
    (hc : ∀ R : ℝ, 0 < R → ∃ U : (n : ℕ) → (r n).Space → ℝ,
      Tendsto (fun n => ∫ x, U n x ∂(r n).law) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Integrable (U n) (r n).law ∧
        ∀ᵐ x ∂(r n).law, 0 ≤ U n x ∧ ∀ i, (r n).weight i ≤ R →
          |(r n).criterion x i - (r n).loss x i| ≤ U n x) :
    Tendsto (fun n => (r n).difference) atTop (𝓝 0) := by
  apply remove_cutoff hk
  intro R hR
  obtain ⟨U,hu,he⟩ := hc R hR
  refine ⟨_,hu,?_⟩
  filter_upwards [hr,he] with n hn h
  have hl := full_regret hR hn.cube_int h.1 hn.bound h.2
    (r n).cic (r n).oracle hn.cic_min hn.oracle_min hn.cic_int hn.oracle_int
  exact ⟨hl.1,hl.2.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hn.cube_le (by positivity)) _)⟩

end Row
end OracleCount.HistogramAIC
