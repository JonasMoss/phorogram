module
public import HaarRisk.TransferRate
public import HaarRisk.RootMean
public import HaarRisk.NodalSignal
import Mathlib.Tactic

/-! Uniform in scale, for each fixed H¹ density. The approximating signal
interpolates f, while the noise coefficient averages √f over the same cells. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

def nodalNoise (J : ℕ) (f : ℝ → ℝ) :=
  deriv (nodal J (prim (fun x => √(ext f x))))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def meanValue (μ : Measure Ω) (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (X : ℝ → Ω → ℝ)
    (m : ℝ) := ∫ ω, oracleValue D f (fun x => X x ω) m ∂μ

/-- A single approximation grid suffices for all large scales. The assumptions
on the joint noise specify the variance of the difference under common white
noise. No condition is imposed on the choice of optimizing trees. -/
theorem nodal_transfer_menu (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : H1Density f) {D : ℝ → ℝ → Finset ℝ} {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1)
    (hb : ∀ d b, 0 < d → η*d ≤ 1 → d ≤ b → BandData D η d b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ m : ℝ, 1 ≤ m →
      ∀ (X Y : ℝ → Ω → ℝ) (A C H : ℝ → ℝ),
      GaussianClock μ X A → GaussianClock μ Y C →
      GaussianClock μ (fun t ω => X t ω - Y t ω) H →
      A 1 - A 0 ≤ 1/m →
      H 1 - H 0 ≤ (∫ x in (0:ℝ)..1, (√(ext f x)-nodalNoise J f x)^2)/m →
      (∫ ω, (rootValue D (ext f) X m ω -
             rootValue D (nodal J f) Y m ω)^2 ∂μ) ≤ ε^2 ∧
      |√(meanValue μ D (ext f) X m) -
        √(meanValue μ D (nodal J f) Y m)| ≤ ε := by
  let K := transferConstant ((Ioc (0:ℝ) 1).indicator (deriv f)) η
  let t := min 1 (ε/(√K+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have hk : K*t^2 ≤ ε^2 := by
    have h : t*(√K+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h' : 0 ≤ t*√K := by positivity
    rcases le_total 0 K with hp|hp
    · rw [mul_comm K,← Real.sq_sqrt hp,← mul_pow]
      exact pow_le_pow_left₀ h' (by linarith) 2
    · exact (mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg _)).trans (sq_nonneg _)
  filter_upwards [(nodal_signal_tendsto hf).eventually (gt_mem_nhds
    (show 0 < t^6 by positivity)), (nodal_noise_tendsto hf).eventually
      (gt_mem_nhds (show 0 < t^3 by positivity))] with J hj hn
  intro m hm X Y A C H hx hy hxy ha hh
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hroot : η*(t/m) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hm',one_mul]
    exact (mul_le_of_le_one_right hη.le ht').trans (hη'.trans hm)
  have ho : t/m ≤ 1/(m*t^2) := by
    rw [div_le_div_iff₀ hm' (by positivity)]
    have h3 := pow_le_one₀ ht.le ht' (n := 3)
    nlinarith only [mul_le_mul_of_nonneg_left h3 hm'.le]
  have h := hb _ _ (div_pos ht hm') hroot ho
  have hr := (transfer_rate h ht ht' hm' hf.dens.toSignal (nodal_signal f J)
    hx hy hxy ha (hh.trans (div_le_div_of_nonneg_right hn.le hm'.le)) hj.le).trans hk
  refine ⟨hr,?_⟩
  have hs' := (sobolev_transfer h hf.dens.toSignal (nodal_signal f J) m hx hy hxy).1
  have hi := oracle_integrable D (nodal J f) m hy.measurable (hy.integrable_sq 0 1)
  have hb := (root_mean (oracle_measurable D (ext f) m hx.measurable)
    (oracle_measurable D (nodal J f) m hy.measurable)
    (fun _ => oracle_nonneg _ _ _ _) (fun _ => oracle_nonneg _ _ _ _) hi hs').2
  exact hb.trans ((Real.sqrt_le_sqrt hr).trans_eq (Real.sqrt_sq he.le))

/-- Specialization to exact split fractions. -/
theorem nodal_transfer (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : H1Density f) (S : Finset ℝ) (hne : S.Nonempty)
    (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ m : ℝ, 1 ≤ m →
      ∀ (X Y : ℝ → Ω → ℝ) (A C H : ℝ → ℝ),
      GaussianClock μ X A → GaussianClock μ Y C →
      GaussianClock μ (fun t ω => X t ω - Y t ω) H →
      A 1 - A 0 ≤ 1/m →
      H 1 - H 0 ≤ (∫ x in (0:ℝ)..1, (√(ext f x)-nodalNoise J f x)^2)/m →
      (∫ ω, (rootValue (fractionCuts S) (ext f) X m ω -
             rootValue (fractionCuts S) (nodal J f) Y m ω)^2 ∂μ) ≤ ε^2 ∧
      |√(meanValue μ (fractionCuts S) (ext f) X m) -
        √(meanValue μ (fractionCuts S) (nodal J f) Y m)| ≤ ε := by
  obtain ⟨η,hη,hband⟩ := fraction_band S hne hs
  have hη' : η ≤ 1 := by
    have h := hband (1/η) (1/η) (by positivity) (by field_simp; exact le_rfl) le_rfl
    obtain ⟨t,_,_,ht,h₁,_⟩ := h.split 0 1 le_rfl zero_lt_one le_rfl
    linarith
  exact nodal_transfer_menu μ hf hη hη' hband he

end OracleCount.HaarRisk
