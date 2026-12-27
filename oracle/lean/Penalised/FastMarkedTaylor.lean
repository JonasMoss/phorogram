module
public import Penalised.FastMarkedCrude
public import Penalised.FastShapeResidual
import Mathlib.Tactic

/-! Uniform comparison of the stochastic divergence with its quadratic mark. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.MarkedTaylor
open Real MeasureTheory Set Filter Topology MarkedBase ShapePacking
open scoped Classical

variable {m B γ ε A y u V K : ℝ}

private theorem modulus (hm : 0 < m) (B γ : ℝ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {A t u : ℝ}, A ∈ Icc m B → t ∈ Icc m B → u ∈ Icc m B →
      |A-u| < δ → |t-u| < δ → |A*t^(γ-1) - u^γ| ≤ ε := by
  let F := fun z : ℝ × ℝ => z.1*z.2^(γ-1)
  have hc : ContinuousOn F (Icc m B ×ˢ Icc m B) :=
    continuous_fst.continuousOn.mul (continuous_snd.continuousOn.rpow_const
      fun _ h => Or.inl (hm.trans_le h.2.1).ne')
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) ε he
  refine ⟨δ,hδ,?_⟩
  intro A t u hA ht hu ha h
  have hv := hd (A,t) ⟨hA,ht⟩ (u,u) ⟨hu,hu⟩ (by
    simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff] using And.intro ha h)
  have eq : F (u,u) = u^γ := by
    unfold F
    dsimp
    rw [rpow_sub (hm.trans_le hu.1),rpow_one,mul_div_cancel₀ _ (hm.trans_le hu.1).ne']
  rw [eq,Real.dist_eq] at hv
  exact hv.le

/-- The factor A comes from standardizing the count by its true mass. -/
theorem local_quadratic (hg : 0 ≤ γ) (hm : 0 < m) (B : ℝ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {A y u : ℝ}, A ∈ Icc m B → y ∈ Icc m B → u ∈ Icc m B →
      |A-u| < δ → |y-u| < δ →
      |powerDev γ A y - (u^γ/A)*(y-A)^2| ≤ (ε/A)*(y-A)^2 := by
  obtain ⟨δ,hδ,hd⟩ := modulus hm B γ he
  refine ⟨δ,hδ,?_⟩
  intro A y u hA hy hu ha h
  have hp := hm.trans_le hA.1
  have hq := hm.trans_le hy.1
  have key (t) (ht : t ∈ uIcc A y) : |A*t^(γ-1) - u^γ| ≤ ε := by
    apply hd hA (uIcc_subset_Icc hA hy ht) hu ha
    rw [abs_lt] at ha h ⊢
    have hl := lt_min (show u-δ < A by linarith) (show u-δ < y by linarith)
    have hr := max_lt (show A < u+δ by linarith) (show y < u+δ by linarith)
    constructor <;> linarith only [hl.trans_le ht.1,ht.2.trans_lt hr]
  have hlo := Bias.curvature hg hp hq (k := (u^γ-ε)/A) (fun t ht => by
    rw [div_le_iff₀ hp,mul_comm]
    linarith only [(abs_le.mp (key t ht)).1])
  have hhi := Bias.upper_curvature hg hp hq (k := (u^γ+ε)/A) (fun t ht => by
    rw [le_div_iff₀ hp,mul_comm]
    linarith only [(abs_le.mp (key t ht)).2])
  rw [sub_div,sub_mul,sub_sq_comm A y] at hlo
  rw [add_div,add_mul,sub_sq_comm A y] at hhi
  unfold powerDev
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi]

theorem scaled {a Z : ℝ} (ha : 0 ≤ a) (hA : 0 < A)
    (hz : a*(y-A)^2 = Z*A)
    (ht : |powerDev γ A y - (V/A)*(y-A)^2| ≤ (ε/A)*(y-A)^2) :
    |a*powerDev γ A y - V*Z| ≤ ε*Z := by
  have eq (k : ℝ) : a*((k/A)*(y-A)^2) = k*Z := by
    rw [mul_left_comm, hz]
    field_simp
  simpa only [mul_sub,eq] using
    (show |a*(powerDev γ A y - (V/A)*(y-A)^2)| ≤ a*((ε/A)*(y-A)^2) by
      rw [abs_mul,abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left ht ha)

end OracleCount.Penalised.Extreme.Fast.MarkedTaylor
