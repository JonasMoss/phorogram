module
public import HaarRisk.EmpiricalMean
public import HaarRisk.KmtCoupling
import Mathlib.Tactic

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot

variable {f P : ℝ → ℝ} {S : Finset ℝ} {hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1}

open Information
variable {C c : ℝ}

/-- No coupling of experiments at different n is required. -/
def CountApproximation (f : ℝ → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → Fin n → ℝ) (Y : Ω → ℝ → ℝ) (D Z : Ω → ℝ),
        CountComparison μ f n (r n) X Y D Z

theorem UniformKMT.approximation (h : UniformKMT C c) (hC : 0 ≤ C) (hc : 0 < c)
    (hf : H1Density f) : CountApproximation f :=
  ⟨kmtRate C c,kmtRate_tendsto C c,(eventually_gt_atTop 0).mono fun _ hn =>
    h.compare hC hc hf hn⟩

theorem empirical_root_transfer (hf : H1Density f) (ha : CountApproximation f)
    (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => √(empiricalRisk S f n) - √(gaussianRisk S f (widthScale n)))
      atTop (𝓝 0) := by
  obtain ⟨r,hr,h⟩ := ha
  obtain ⟨η,hη,hb⟩ := comparison_bound hs
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hl : Tendsto (fun ρ : ℝ => 4*(ρ*slopeNorm f)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).mul_const (slopeNorm f)).pow 2).const_mul 4
  obtain ⟨ρ,hρ,hd⟩ := ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and
    (hl.eventually (gt_mem_nhds (pow_pos he 2)))).exists
  have H := (((hr.const_mul (4*(2/(η*ρ))^2)).add_const (4*(ρ*slopeNorm f)^2)).add
    (tendsto_const_nhds.div_atTop scale_top :
      Tendsto (fun n => 2*levelNorm f^2/widthScale n) atTop (𝓝 0)))
  simp only [mul_zero,zero_add,add_zero] at H
  filter_upwards [h, eventually_gt_atTop 0,scale_top.eventually (eventually_ge_atTop 1),
    scale_top.eventually (eventually_ge_atTop (η*ρ)),H.eventually (gt_mem_nhds hd)]
    with n hn hn' hm hw ht
  obtain ⟨Ω,_,μ,_,X,Y,D,Z,hcmp⟩ := hn
  rw [Real.dist_eq,sub_zero]
  exact (hb hf hn' hm hρ hw hcmp).trans_lt ((Real.sqrt_lt' he).mpr ht)

theorem empirical_transfer (hf : H1Density f) (ha : CountApproximation f)
    (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => empiricalRisk S f n - gaussianRisk S f (widthScale n))
      atTop (𝓝 0) := by
  obtain ⟨η,hη,hb⟩ := fraction_band S hne hs
  let K := slopeNorm f ^ 2 + 1/η
  have hg : 0 ≤ slopeEnergy ((Ioc (0:ℝ) 1).indicator (deriv f)) :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < min 1 (ε/2/(2*√K+1)) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (empirical_root_transfer hf ha hs) _ hd,
    scale_top.eventually (eventually_ge_atTop 1),scale_top.eventually (eventually_ge_atTop η)]
    with n ht hm hw
  have hp := zero_lt_one.trans_le hm
  have hb' := hb (1/widthScale n) (1/widthScale n) (by positivity)
    (by rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]; exact hw) le_rfl
  have hk : gaussianRisk S f (widthScale n) ≤ K := by
    unfold K slopeNorm
    rw [Real.sq_sqrt hg]
    exact mean_bound hb' hf.dens.toSignal (density_clock hf _ hm) (white_mass hf _).le hp
  rw [Real.dist_eq,sub_zero,abs_sub_comm] at ht ⊢
  exact (unroot (integral_nonneg fun _ => oracle_nonneg _ _ _ _)
    (integral_nonneg fun _ => dictLoss_nonneg _ _ _ _) hk (half_pos he) ht.le).trans_lt
      (half_lt_self he)

/-- A single density-free uniform KMT input suffices for every exact finite menu. -/
theorem UniformKMT.empirical_profile (h : UniformKMT C c) (hC : 0 ≤ C) (hc : 0 < c)
    (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) :
    ∃ P : ℝ → ℝ, Continuous P ∧ (∀ s ∈ AddSubgroup.closure (logSteps S),
      Function.Periodic P s) ∧ ∀ f, H1Density f →
      Tendsto (fun n => empiricalRisk S f n - phaseIntegral P f (widthScale n))
        atTop (𝓝 0) := by
  obtain ⟨P,hp,hs',hl⟩ := gaussian_profile hne hs
  refine ⟨P,hp,hs',fun f hf => ?_⟩
  simpa only [Function.comp_def,sub_add_sub_cancel,add_zero] using
    (empirical_transfer hf (h.approximation hC hc hf) hne hs).add ((hl f hf).comp scale_top)

theorem UniformKMT.empirical_dense_limit (h : UniformKMT C c) (hC : 0 ≤ C) (hc : 0 < c)
    (hne : S.Nonempty) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1)
    (hd : Dense (AddSubgroup.closure (logSteps S) : Set ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f, H1Density f → Tendsto (empiricalRisk S f) atTop (𝓝 (L * J f)) := by
  obtain ⟨L,hL,hl⟩ := gaussian_dense_limit hne hs hd
  refine ⟨L,hL,fun f hf => ?_⟩
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    (empirical_transfer hf (h.approximation hC hc hf) hne hs).add ((hl f hf).comp scale_top)

theorem UniformKMT.empirical_rational_limit (h : UniformKMT C c) (hC : 0 ≤ C) (hc : 0 < c)
    (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hcop : Nat.Coprime i j) (hne : i ≠ j) (hp : (i:ℝ)/(i+j:ℝ) ∈ S) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f, H1Density f → Tendsto (empiricalRisk S f) atTop (𝓝 (L * J f)) :=
  h.empirical_dense_limit hC hc ⟨_,hp⟩ hs (rational_dense hi hj hcop hne hp)

end OracleCount.HaarRisk
