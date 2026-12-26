module
public import Penalised.EmpiricalKMT
public import Penalised.BlockBridge
import Mathlib.Tactic

/-! Simultaneous approximation over positive reference heights, including
data-dependent block endpoints. The bound uses outer probability. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

theorem uniform_bridge {f : ℝ → ℝ} {w : ℕ → ℝ} {a c ε η : ℝ}
    (hf : H1Density f) (hc : 0 < c) (ha : 0 < a)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c))
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin n → ℝ) (W : ℝ≥0 → Ω → ℝ),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧ IsBrownianReal W μ ∧
        μ.real {ω | ∃ x F t : ℝ, 0 ≤ x ∧ a ≤ F ∧ 0 ≤ t ∧ x+w n*t ≤ 1 ∧
          ε < |empiricalPath (X ω) x (w n) F t -
            (clockIncrement f (bridgeAt (fun s => W s ω)) x (w n) F t +
              ∫ z in (0:ℝ)..t, truePath f n x (w n) F z)|} ≤ η := by
  obtain ⟨C,hC,K,hK,l,hl,H⟩ := exists_density_kmt hf
  have ht : Tendsto (fun u : ℝ => K * Real.exp (-(l*u))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hl)).const_mul K
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop 0).and (ht.eventually_lt_const hη)).exists
  rw [← neg_mul] at hu'
  filter_upwards [width_window hc zero_lt_one hw,(bridge_rate hc ha hw C u).eventually_lt_const he]
    with n hn hr
  have hn' : 1 ≤ n := le_trans (by decide) hn.1
  have hw' := hn.2.1
  obtain ⟨Ω,m,μ,i,X,W,hX,hW,h⟩ := H n hn'
  refine ⟨Ω,m,μ,i,X,W,hX,hW,le_trans ?_ ((h u hu).trans hu'.le)⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
  rintro ω ⟨x,F,t,hx,hF,ht₀,hr₁,hbad⟩
  by_contra hno
  simp only [mem_ofPred_eq,not_exists,not_and,not_lt] at hno
  have hn₀ : 0 < n := hn'
  have hF₀ := ha.trans_le hF
  have hp := empiricalPath_bridge hf hn₀ hw' hF₀ hx ht₀ hr₁ hno
  apply hbad.not_ge
  refine hp.trans (le_trans ?_ hr.le)
  have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn')
  gcongr

end OracleCount.Penalised
