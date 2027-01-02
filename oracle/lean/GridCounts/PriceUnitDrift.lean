module
public import GridCounts.PriceUnitBudget
import Mathlib.Tactic

/-! # Second moment of the largest subpath count in a coupled window

For oracle/notes/ratio-one-general.md §3, (3.2). Use a single coupling
over the whole grid before choosing the subpath endpoints. Control the
exceptional set using the deterministic bound by the number of cells.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open KernelSlope

private theorem unit_transfer {k : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α} {X : Ω → α}
    {Y : Ω → Fin (k+1) → ℝ} {V : α → ℝ} {E : Set Ω} {B K Λ p : ℝ} {n : ℕ}
    (hk : 0 < k) (hΛ : 1 ≤ Λ) (hkn : (k:ℝ) ≤ n)
    (hX : MeasurePreserving X μ ν) (hY : Measurable Y)
    (hi : Integrable (fun z => V z ^ 2) ν) (hb : ∫ z, V z ^ 2 ∂ν ≤ B)
    (he : MeasurableSet E) (hE : μ.real E ≤ K/(n:ℝ)^2)
    (h : ∀ᵐ ω ∂μ, ω ∉ E → unitMax Λ p (Y ω) ≤ 3 * V (X ω)) :
    (∫ z, unitMax Λ p z ^ 2 ∂μ.map Y) ≤ 9*B + K := by
  have h₀ := zero_lt_one.trans_le hΛ
  have hn : 0 < (n:ℝ) := (Nat.cast_pos.mpr hk).trans_le hkn
  have hbad : μ.real E * (k:ℝ)^2 ≤ K := calc
    _ ≤ μ.real E * (n:ℝ)^2 := by gcongr
    _ ≤ K := (le_div_iff₀ (by positivity)).mp hE
  have hvi : Integrable (fun ω => V (X ω) ^ 2) μ := hX.integrable_comp_of_integrable hi
  have hv : (∫ ω, V (X ω) ^ 2 ∂μ) ≤ B := by
    rw [← hX.map_eq] at hi hb
    rwa [integral_map hX.aemeasurable hi.aestronglyMeasurable] at hb
  have hfi : Integrable (fun ω => unitMax Λ p (Y ω) ^ 2) μ :=
    (show MeasurePreserving Y μ (μ.map Y) from ⟨hY,rfl⟩).integrable_comp_of_integrable
      (unitMax_integrable hΛ p _)
  rw [integral_map hY.aemeasurable ((measurable_unitMax h₀ p).pow_const 2).aestronglyMeasurable]
  refine (integral_mono_ae hfi ((hvi.const_mul 9).add
    ((integrable_const ((k:ℝ)^2)).indicator he)) ?_).trans ?_
  swap
  · simp only [Pi.add_apply]
    rw [integral_add (hvi.const_mul _) ((integrable_const _).indicator he),
      integral_const_mul, integral_indicator_const _ he,smul_eq_mul]
    exact add_le_add (by gcongr) hbad
  filter_upwards [h] with ω hω
  simp only [Pi.add_apply]
  by_cases hmem : ω ∈ E
  · rw [indicator_of_mem hmem]
    exact (pow_le_pow_left₀ (unitMax_nonneg h₀ p _)
      (unitMax_bound hΛ p _) 2).trans (le_add_of_nonneg_left (by positivity))
  rw [indicator_of_notMem hmem,add_zero]
  exact (pow_le_pow_left₀ (unitMax_nonneg h₀ p _) (hω hmem) 2).trans_eq (by ring)


theorem unit_drift_second {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G : ℕ → ℝ}
    {a R : ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hg : SampleRegime cubeTime G)
    (ha : a < 7/11) (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a) (hR : 0 ≤ R) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop,
      let T := cubeTime n
      let Λ := G n/T
      ∀ {k : ℕ} {l r x β : ℝ} {t : Fin (k+1) → Icc l r},
        WindowGrid T Λ x R t → 0 < k → |β| ≤ 1 →
        (∫ z, unitMax Λ (β*Λ^(-(6:ℝ)/5)) z ^ 2 ∂
          (normalProduct (gridDrift f T x 1 t) (gridVariance f T t)).map gridPath) ≤ B := by
  have hf' := smooth_h1_density hf fun x hx => (hp x hx).le
  obtain ⟨F,hF⟩ := visit_density_slope hf
  obtain ⟨C,hC,K,hK,hcouple⟩ := moment_bridge hf' hF hR
  obtain ⟨H,hH,hctrl⟩ := step_control zero_le_one hR hC.le (show (0:ℝ) ≤ 1+1 by norm_num)
  obtain ⟨B,hB,hbudget⟩ := step_budget_moment hf.continuousOn hp hg
    (step_grid_small hg ha hG) zero_le_one hF.nonneg zero_le_one hR
  refine ⟨9*B+K,by positivity,?_⟩
  filter_upwards [hcouple,hbudget,moment_mesh hg R,hg.root,hg.size,
    hg.fine.eventually_ge_atTop 1,eventually_gt_atTop 0,
    step_small_price hg ha hG (le_refl 0) H,
    (stepOmega_tendsto 0).eventually (gt_mem_nhds zero_lt_one)]
    with n hcouple' hbudget' hmesh hT hgn hΛ hn hsmall homega
  intro T Λ k l r x β t ht hk hβ
  obtain ⟨hlr,hw⟩ := ht.length_bound hk
  obtain ⟨hi,hb'⟩ := hbudget' (a := l) ht.left hlr.le ht.right (hF.restrict ht.left ht.right) hw
  obtain ⟨Ω,mΩ,μ,hμ,X,Z,E,hX,hZ,hpZ,he,hE,hgood⟩ := hcouple' ht.left hlr.le ht.right hw
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr hμ
  rw [← hpZ.drift_law hf' ht 1, Measure.map_map (measurable_driftPath ..) hZ]
  refine unit_transfer hk hΛ (ht.cells_le hmesh.1 hmesh.2) hX
    ((measurable_driftPath ..).comp hZ) hi hb' he hE ?_
  have ho := stepOmega_nonneg (le_refl 0) n
  have hu := div_nonneg (Real.log_natCast_nonneg n) hT.le
  filter_upwards [hgood,hX.quasiMeasurePreserving.ae (step_budget_ae f n l (G n))] with ω hω hx
  intro hω'
  obtain ⟨c,hclose⟩ := hω hω'
  let f' := fun z => f z + c
  let q := stepLine f' x 1
  have hq : BoundedSlope l r 1 q := by
    have hd : Differentiable ℝ q := fun z => (stepLine_deriv f' x 1 z).differentiableAt
    refine ⟨zero_le_one,hd.continuous.continuousOn,hd.differentiableOn,fun z _ => ?_⟩
    exact le_of_eq (by rw [(stepLine_deriv f' x 1 z).deriv,abs_one])
  have hdq := (step_line_slopes (x := x) f' hq (le_of_eq abs_one) ho
    (fun z _ => by rw [(stepLine_deriv f' x 1 z).deriv,sub_self,abs_zero]; exact ho)).2
  apply unitMax_le ht.mesh (mul_nonneg (by norm_num)
    (zero_le_one.trans (step_budget_one hgn hT (X ω))))
  intro y j hy hyl hyr hj
  have hopt := hy.unit_physical (c := c) hf' (cubeTime_cube n) ht (Z ω) hyl hyr
  have hL : l ≤ l + y 0/T := le_add_of_nonneg_right (div_nonneg hyl hT.le)
  have hU : l + y j/T ≤ r := by
    rw [← le_sub_iff_add_le',div_le_iff₀' hT,ht.width]
    exact hyr
  have hlt := hopt.mono hj le_rfl
  have he := hclose.unit_restrict hT hL hU
  have hw' : T*((l+y j/T)-(l+y 0/T)) ≤ 2*R :=
    (mul_le_mul_of_nonneg_left (sub_le_sub hU hL) hT.le).trans hw
  exact StepControl.unit_budget (x := fun i => l+y i/T) (hctrl hT (cubeTime_cube n) hΛ hlt.le hw' hu homega.le
    (hq.restrict hL hU) (hq.restrict hL hU) (hdq.restrict hL hU) he)
      hn hT hΛ hH.le hu ho hsmall hj hq hx hβ hopt hL hU

end OracleCount.GridCone
