module

public import PseudoRegular.RunTransfer
public import GeneralPilot.Spline
import Mathlib.Tactic

/-! One spline pilot attains the oracle simultaneously across the run-budget curve. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot AlmostSure
open BudgetPilot (Rule)

variable {f : ℝ → ℝ} {B : Rule} {K : ℕ → ℕ} {l : ℝ}

theorem UniformFit.subcritical (hu : UniformFit B f) (h : H1Density f) (hk : Subcritical K) :
    Tracks B f K (fun n => fixedC f (K n)) :=
  hu.transfer h hk.1 (subcritical_iid h hk).2

theorem UniformFit.fixed (hu : UniformFit B f) (h : H1Density f) {k : ℕ} (hk : 0 < k) :
    Tracks B f (fun _ => k) (fun _ => fixedC f k) :=
  hu.subcritical h ⟨Eventually.of_forall fun _ => hk,tendsto_const_nhds.div_atTop scale_limit⟩

theorem UniformFit.growing (hu : UniformFit B f) (h : H1Density f) (hk : Subcritical K)
    (hg : Tendsto K atTop atTop) : Tracks B f K (fun _ => limitingC f) := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  exact hu.transfer h hk.1 (growing_cap_oracle (μ := seqLaw f) (Z := first) h hk hg
    (fun n => ⟨(measurable_first n).aemeasurable,first_law (densLaw f) n⟩)).2

theorem UniformFit.critical (hu : UniformFit B f) (h : H1Density f) (hl : 0 < l)
    (hk : CriticalRatio K l) : Tracks B f K (fun _ => capG f l) :=
  hu.transfer h (hk.pos hl) (critical_l1 h hl hk)

theorem UniformFit.supercritical (hu : UniformFit B f) (h : H1Density f) (hk : Supercritical K) :
    Tracks B f K (fun _ => runG f 0) :=
  hu.transfer h hk.pos (supercritical_l1 h hk)

/-- Cross-validate once. Every cap uses the same continuous pilot and the same
observations for the empirical heights. Neither selector depends on f. -/
theorem data_driven_runs :
    ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)) (B : Rule),
      (∀ n j, MeasurableSet {X | s n X = j}) ∧
      (∀ n X j, cvScore (cand n (s n X)) X ≤ cvScore (cand n j) X) ∧
      Fits (fun n => cvSpline n (s n)) B (fun n => (max n 1 : ℝ)^(-3:ℝ)) ∧
      ∀ f : ℝ → ℝ, H1Density f → UniformFit B f := by
  choose s hs hmin using fun n : ℕ => exists_cv_index (K := cand n)
    (fun j => (hatKernel_cont (2^(j:ℕ))).measurable) n
  let τ (n : ℕ) : ℝ := (max n 1 : ℝ)^(-3:ℝ)
  have h0 (n) : 0 < τ n := by positivity
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(7/3):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [τ, max_eq_left hn']
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hl2 (n) : L2Pilot (cvSpline n (s n)) := l2Pilot_hatSum fun _ => cvSpline_coef (hs n) _
  obtain ⟨B,hB⟩ := exists_fits hl2 (fun _ _ => hatSum_cont _ _) h0
  exact ⟨s,B,hs,hmin,hB,fun _ h =>
    hB.uniform h (cvSpline_risk h hs hmin) (fun n => (h0 n).le) hτ⟩

/-- One family attains every positive critical ratio, including arbitrary
rounding of the budget. The two conclusions are L¹ and convergence of risks. -/
theorem attain_curve :
    ∃ B : Rule, (∀ n k, CountableRule (B n k)) ∧
      (∀ n k, 0 < k → ∀ X, FreePartition (B n k X) ∧ runs (B n k X) ≤ k) ∧
      ∀ f : ℝ → ℝ, H1Density f → ∀ l : ℝ, 0 < l → ∀ K : ℕ → ℕ, CriticalRatio K l →
        Tendsto (fun n : ℕ => ∫ X, |(n:ℝ)^(2/3:ℝ)*histLoss f X (B n (K n) X) - capG f l|
          ∂sampleLaw f n) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, histLoss f X (B n (K n) X) ∂sampleLaw f n) atTop (𝓝 (capG f l)) := by
  obtain ⟨_,B,_,_,hb,hu⟩ := data_driven_runs
  refine ⟨B,hb.countable,fun n k hk X => ⟨(hb.near n k hk X).free,(hb.near n k hk X).cap⟩,?_⟩
  intro f h l hl K hk
  have ht := (hu f h).critical h hl hk
  exact ⟨ht.l1,ht.converges⟩

end OracleCount.PseudoRegular
