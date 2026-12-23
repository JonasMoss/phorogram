import LinearTime.Work

/-! Linear table work and sharp expected risk, for a single explicit estimator
on all of H¹[0,1]. No positivity, smooth turning point, or pilot assumptions. -/
open MeasureTheory Set Filter OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
open scoped Topology
noncomputable section
namespace LinearTime

variable {f : ℝ → ℝ}

def output (n : ℕ) (X : Fin n → ℝ) : Bins := (run n X).1

theorem output_eq : output = estimate := by
  funext n X
  exact run_eq n X

theorem output_fit {n : ℕ} {X : Fin n → ℝ} (hx : ∀ i, X i ∈ Icc (0:ℝ) 1) :
    GridFit (pilot n X) X (cells n) (output n X) := by
  rw [output_eq]
  exact estimate_fit hx

/-- Both limits include the uniform case. Work is a deterministic count
of table entries, updates, kernel queries and predecessor evaluations. -/
theorem linear_time_sharp :
    (∀ n : ℕ, 1 ≤ n → ∀ X : Fin n → ℝ, (run n X).2 ≤ 161*n) ∧
    (∀ n : ℕ, ∀ X : Fin n → ℝ, (∀ i, X i ∈ Icc (0:ℝ) 1) →
      GridFit (pilot n X) X (cells n) (output n X) ∧ (output n X).card ≤ cells n) ∧
    ∀ f : ℝ → ℝ, H1Density f →
      (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (output n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, histLoss f X (output n X) ∂sampleLaw f n) atTop
        (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, histLoss f X (output n X) - oracleLoss f X ∂sampleLaw f n) atTop (𝓝 0) := by
  refine ⟨fun _ hn => linear hn, fun _ _ hx =>
    ⟨output_fit hx,grid_card (output_fit hx).1⟩,?_⟩
  intro f hf
  rw [output_eq]
  obtain ⟨hi,hl⟩ := sharp hf
  refine ⟨hi,hl,?_⟩
  obtain ⟨_,_,ho⟩ := oracle_risk hf
  have ht := hl.sub (oracle_tendsto hf)
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [hi,eventually_ge_atTop 1] with n hi' hn
  rw [integral_sub hi' (ho n hn).1,mul_sub]

/-- A risk ratio when its limiting denominator is nonzero. -/
theorem risk_ratio (hf : H1Density f)
    (h : sharpC * (∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)) ≠ 0) :
    Tendsto (fun n : ℕ => (∫ X, histLoss f X (output n X) ∂sampleLaw f n) /
      (∫ X, oracleLoss f X ∂sampleLaw f n)) atTop (𝓝 1) := by
  have hl := (linear_time_sharp.2.2 f hf).2.1.div (oracle_tendsto hf) h
  rw [div_self h] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_mul_left _ _ (by positivity : (n:ℝ)^(2/3:ℝ) ≠ 0)

/-- On the same sample, the excess over the unrestricted oracle is
oₚ(n^(-2/3)), even when the sharp constant vanishes. -/
theorem sample_gap (hf : H1Density f) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | δ ≤ (n:ℝ)^(2/3:ℝ) * (histLoss f X (output n X) - oracleLoss f X)})
      atTop (𝓝 0) := by
  obtain ⟨hi,_,hl⟩ := linear_time_sharp.2.2 f hf
  obtain ⟨_,_,ho⟩ := oracle_risk hf
  have hu := hl.div_const δ
  rw [zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hi, eventually_ge_atTop 1] with n hi' hn
  let e (X : Fin n → ℝ) := histLoss f X (output n X) - oracleLoss f X
  have he : ∀ᵐ X ∂sampleLaw f n, 0 ≤ (n:ℝ)^(2/3:ℝ) * e X := by
    have ha := hf.dens.reg n
    rw [hf.law_ext] at ha
    filter_upwards [ha] with X hX
    have hp := output_fit (fun i => Ioo_subset_Icc_self (hX.mem i))
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (oracleLoss_le f X hp.1.free))
  have hiE : Integrable e (sampleLaw f n) := hi'.sub (ho n hn).1
  have hm := mul_meas_ge_le_integral_of_nonneg he (hiE.const_mul _) δ
  rw [integral_const_mul] at hm
  rw [le_div_iff₀ hδ, mul_comm]
  exact hm

end LinearTime
