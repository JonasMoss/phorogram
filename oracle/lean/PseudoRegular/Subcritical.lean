module

public import PseudoRegular.SamplingTest
import Mathlib.Tactic

/-! Pathwise subcritical theorem conditional on the disjoint-prefix sampling estimate. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

def Subcritical (K : ℕ → ℕ) : Prop :=
  (∀ᶠ n in atTop, 0 < K n) ∧ Tendsto (fun n : ℕ => (K n:ℝ)/scale n) atTop (𝓝 0)

def Sampling (f : ℝ → ℝ) (K : ℕ → ℕ) (X : ∀ n : ℕ, Fin n → ℝ) : Prop :=
  ∀ a ε : ℝ, 0 < a → 0 < ε → ∀ᶠ n in atTop, SamplingTest f (X n) (K n) a ε

variable {f : ℝ → ℝ} {K : ℕ → ℕ} {X : ∀ n : ℕ, Fin n → ℝ} {ε : ℝ}

theorem sample_lower (h : H1Density f) (hk : Subcritical K) (hs : Sampling f K X)
    (hε : 0 < ε) : ∀ᶠ n in atTop,
    fixedC f (K n) - ε < scale n ^ 2 * runLoss f (X n) (K n) := by
  have hc : Continuous (fun a : ℝ => a^2/3*totalEnergy f) := by fun_prop
  have hp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  have hδ : 0 < ε/5 := by positivity
  obtain ⟨a,ha,he⟩ := (hp.and (((hc.tendsto 0).eventually_lt_const
    (show (0:ℝ)^2/3*totalEnergy f < ε/5 by simpa using hδ)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.dens.cont.continuousOn
  have hcap (x) (hx : x ∈ Icc (0:ℝ) 1) : f x ≤ C := hC ⟨x,hx,ext_eq hx⟩
  have ht : Tendsto (fun n : ℕ => (K n:ℝ) * (C/scale n)) atTop (𝓝 0) := by
    simpa only [zero_mul,div_mul_eq_mul_div,← mul_div_assoc] using hk.2.mul_const C
  filter_upwards [hk.1,hs a _ ha hδ,ht.eventually_lt_const hδ,scale_limit.eventually
    (clipped_lower h ha hδ),eventually_gt_atTop 0] with n hn hg hr hl hn'
  have := feasible hn
  have hh : fixedC f (K n) - 4*(ε/5) ≤ scale n ^ 2 * runLoss f (X n) (K n) := by
    unfold runLoss
    rw [Real.mul_iInf_of_nonneg (sq_nonneg _)]
    refine le_ciInf fun P => ?_
    have h1 := (fixedC_anti h (runs_pos P.2.1) P.2.2).trans (hl _ P.2.1)
    have h2 := test_lower h hcap hn' ha hg P.2.1 P.2.2
    linarith only [h1,h2,he,hr]
  linarith only [hh,hε]

theorem sample_upper (h : H1Density f) (hk : Subcritical K) (hs : Sampling f K X)
    (hε : 0 < ε) : ∀ᶠ n in atTop,
    scale n ^ 2 * runLoss f (X n) (K n) < fixedC f (K n) + ε := by
  have hδ : 0 < ε/4 := by positivity
  obtain ⟨L,hL,hlim⟩ := ((eventually_gt_atTop 0).and
    ((fixedC_tendsto h).eventually_lt_const (lt_add_of_pos_right _ hδ))).exists
  have hfin : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc 1 L, j ≤ K n →
      scale n ^ 2 * runLoss f (X n) (K n) < fixedC f j + ε/2 := by
    refine (Finset.eventually_all _).mpr fun j hj => ?_
    obtain ⟨a,ha,hrec⟩ := recover_cap h hδ (k := j) (Finset.mem_Icc.mp hj).1
    filter_upwards [scale_limit.eventually hrec,hs a _ ha hδ] with n hr hg hjk
    obtain ⟨D,hd,hc,hw,he⟩ := hr
    have hl := mul_le_mul_of_nonneg_left (runLoss_le f (X n) hd (hc.trans hjk)) (sq_nonneg (scale n))
    linarith only [hl,test_upper h hg hd (hc.trans hjk) hw,he]
  filter_upwards [hfin,hk.1] with n ht hn
  rcases le_total (K n) L with hle|hle
  · exact (ht _ (Finset.mem_Icc.mpr ⟨hn,hle⟩) le_rfl).trans (by linarith)
  · exact (ht _ (Finset.mem_Icc.mpr ⟨hL,le_rfl⟩) hle).trans
      (by linarith [limitingC_le h hn])

theorem subcritical_of_sampling (h : H1Density f) (hk : Subcritical K) (hs : Sampling f K X) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * runLoss f (X n) (K n) - fixedC f (K n))
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [sample_lower h hk hs hε,sample_upper h hk hs hε] with n hl hu
  rw [Real.dist_eq,sub_zero,← scale_sq,abs_lt]
  constructor <;> linarith

end OracleCount.PseudoRegular
