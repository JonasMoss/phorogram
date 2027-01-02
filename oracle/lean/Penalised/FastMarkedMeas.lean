module
public import Penalised.FastMarkedBase
import Mathlib.Tactic

/-! Measurability of the loss on short bins selected by their left endpoints. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedMeas
open Real MeasureTheory Set Filter Topology MarkedBase OuterCode
open scoped Classical

variable {n : ℕ} {f : ℝ → ℝ} {γ d w : ℝ} {J : Set ℝ}

private theorem psi_meas (γ : ℝ) : Measurable (Bias.psi γ) := by
  unfold Bias.psi
  by_cases ha : γ = 0 <;> simp only [ha,↓reduceIte] <;> fun_prop

private theorem formula (hf : Continuous f) (hg : 0 ≤ γ) (l r c : ℝ) :
    (∫ t in l..r, powerDev γ (f t) c) =
      (prim (Bias.phi γ ∘ f) r - prim (Bias.phi γ ∘ f) l) - (r-l)*Bias.phi γ c -
        Bias.psi γ c * ((prim f r - prim f l) - (r-l)*c) := by
  have hi : IntervalIntegrable (fun x => Bias.phi γ (f x)) volume l r :=
    ((Bias.phi_cont hg).comp hf).intervalIntegrable _ _
  have hj := (hf.intervalIntegrable (μ := volume) l r).sub
    (intervalIntegrable_const (c := c))
  unfold powerDev Bias.residual
  rw [intervalIntegral.integral_sub (hi.sub intervalIntegrable_const) (hj.const_mul _),
    intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul,← prim_sub hf,
    prim_sub ((Bias.phi_cont hg).comp hf)]
  rfl

theorem cell_meas (hf : Continuous f) (hg : 0 ≤ γ) :
    Measurable fun p : (Fin n → ℝ) × ℝ × ℝ => MarkedBase.cell γ f p.1 p.2 := by
  have hy : Measurable (fun p : (Fin n → ℝ) × ℝ × ℝ =>
      mixHeight (mix γ n) (sampleHeight p.1 p.2.1 p.2.2)) :=
    (measurable_const.mul (height_meas measurable_fst measurable_snd.fst
      measurable_snd.snd)).add measurable_const
  have hF := (prim_cont hf).measurable
  have hP := (prim_cont ((Bias.phi_cont hg).comp hf)).measurable
  simp_rw [MarkedBase.cell,formula hf hg]
  exact (((hP.comp measurable_snd.snd).sub (hP.comp measurable_snd.fst)).sub
    ((measurable_snd.snd.sub measurable_snd.fst).mul ((phi_meas γ).comp hy))).sub
    (((psi_meas γ).comp hy).mul (((hF.comp measurable_snd.snd).sub
      (hF.comp measurable_snd.fst)).sub ((measurable_snd.snd.sub measurable_snd.fst).mul hy)))

theorem selected {μ : Measure (Fin n → ℝ)} [SFinite μ] {fit : (Fin n → ℝ) → Bins}
    (hf : Continuous f) (hg : 0 ≤ γ) (hJ : MeasurableSet J)
    (obs : EventMeas.Observable fit μ) (hv : ∀ᵐ X ∂μ, Valid w (fit X)) :
    AEMeasurable (fun X => loss γ f X (fit X) d J) μ := by
  simp_rw [loss,bins,Finset.sum_filter]
  apply RawMeas.aemeasurable (g := fun X e =>
    if e.2-e.1 ≤ d ∧ e.1 ∈ J then MarkedBase.cell γ f X e else 0) (RawMeas.single obs) hv
  exact Measurable.ite ((measurableSet_le (measurable_snd.snd.sub measurable_snd.fst)
    measurable_const).inter (measurable_snd.fst hJ)) (cell_meas hf hg) measurable_const

end OracleCount.Penalised.Extreme.Fast.MarkedMeas
