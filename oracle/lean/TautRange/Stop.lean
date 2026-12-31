import TautRange.Sound
import TautRange.Lower
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Data.Set.Countable
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.StoppingApproximation

/-! # Bounds for the chance to reach a parabola

ψ(x) is the chance that a Brownian motion B has B(s) ≥ x + s² for some s. For numbers c_j,
P(t,z) = Σ c_j exp(-j z/2 - j² t/8) at z = x - B(t) is a martingale. The path meets the parabola
where z = -t², and there P(t,z) is the sum `tsum c 1 t 1`. Stop at the parabola or at time T.
If P ≥ 1 on the parabola up to T and P is large enough at time T, then ψ(x) ≤ P(0,x) (`hit_le`).
If P ≤ 1 on the parabola and P ≤ 0 at time T, then P(0,x) ≤ ψ(x) (`hit_ge`). -/

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.TautRange
open GrownNoise
open OracleCount.Penalised.Local (wiener wiener_brownian Path)

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- An exponential martingale stopped before a fixed time has mean 1. The proof is copied from a
private lemma in google-deepmind/formal-papers, Apache License 2.0, see `vendor/kmt/README.md`. -/
theorem stopped_mean
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (θ : ℝ) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    AEStronglyMeasurable
      (stoppedValue (exponentialMartingale θ W) (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P ∧
    ∫ ω, stoppedValue (exponentialMartingale θ W)
      (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (TauCeti.dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  have hσn_st : ∀ n, IsStoppingTime ℱ (σn n) := fun n ↦
    (hτ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσn_cnt : ∀ n, (range (σn n)).Countable := fun n ↦
    (TauCeti.countable_range_dyadicCeilTime τ n).range_comp₂
      ((countable_singleton _).mono range_const_subset) min
  have hσn_le : ∀ n ω, σn n ω ≤ T := fun n ω ↦ min_le_right _ _
  have hM := hW.martingale_exponentialMartingale θ
  have hint_n : ∀ n, Integrable (stoppedValue (exponentialMartingale θ W) (σn n)) P := fun n ↦
    hM.integrable_stoppedValue_of_countable_range (hσn_st n) (hσn_cnt n) (hσn_le n)
  have hexp_n : ∀ n, ∫ ω, stoppedValue (exponentialMartingale θ W) (σn n) ω ∂P = 1 := fun n ↦ by
    have hce := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσn_st n) (hσn_le n) (hσn_cnt n)
    rw [integral_congr_ae hce, integral_condExp, hW.integral_exponentialMartingale θ T]
  let bound : Ω → ℝ := fun ω ↦ (⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)).toReal
  have hrc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ W u ω) (Ioi t) t :=
    Eventually.of_forall fun ω t _ ↦ (hcont ω).continuousAt.continuousWithinAt
  have hlt_top := hW.lintegral_iSup_exponentialMartingale_lt_top hrc θ
  have hmeas_sup :
      AEMeasurable (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)) P :=
    aemeasurable_iSup_le_ofReal (fun t ↦ (hW.integrable_exponentialMartingale θ t).aemeasurable)
      (Eventually.of_forall fun ω t _ ↦ by
        simp_rw [exponentialMartingale_def]
        exact ((((hcont ω).continuousAt.continuousWithinAt).const_mul θ).sub
          (((NNReal.continuous_coe.const_mul (θ ^ 2)).div_const 2).continuousWithinAt)).rexp)
  have hae_ne_top : ∀ᵐ ω ∂P, (⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)) ≠ ∞ :=
    (ae_lt_top' hmeas_sup hlt_top.ne).mono fun _ h ↦ h.ne
  have hint_bound : Integrable bound P :=
    integrable_toReal_of_lintegral_ne_top hmeas_sup hlt_top.ne
  have hdom : ∀ n, ∀ᵐ ω ∂P, ‖stoppedValue (exponentialMartingale θ W) (σn n) ω‖ ≤ bound ω := by
    intro n
    filter_upwards [hae_ne_top] with ω hfin
    rw [stoppedValue, Real.norm_eq_abs, abs_of_pos (exponentialMartingale_pos θ W _ ω)]
    have hle_T : (σn n ω).untopA ≤ T := by
      cases hval : σn n ω with
      | top => exact False.elim (WithTop.not_top_le_coe T (hval ▸ hσn_le n ω))
      | coe u => simpa using WithTop.coe_le_coe.mp (hval ▸ hσn_le n ω)
    have hle_sup : ENNReal.ofReal (exponentialMartingale θ W (σn n ω).untopA ω) ≤
        ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω) :=
      le_iSup₂ (f := fun t _ ↦ ENNReal.ofReal (exponentialMartingale θ W t ω))
        (σn n ω).untopA hle_T
    have hmono := ENNReal.toReal_mono hfin hle_sup
    rwa [ENNReal.toReal_ofReal (exponentialMartingale_pos θ W _ ω).le] at hmono
  have hlim_pt : ∀ ω, Tendsto (fun n ↦ stoppedValue (exponentialMartingale θ W) (σn n) ω)
      atTop (𝓝 (stoppedValue (exponentialMartingale θ W)
        (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω)) := by
    intro ω
    have hZ_cont : Continuous (fun u ↦ exponentialMartingale θ W u ω) := by
      simp_rw [exponentialMartingale_def]
      have h1 : Continuous (fun u : ℝ≥0 ↦ θ * W u ω - θ ^ 2 * (u : ℝ) / 2) :=
        (continuous_const.mul (hcont ω)).sub
          ((continuous_const.mul NNReal.continuous_coe).div_const 2)
      exact continuous_exp.comp h1
    have hconv := TauCeti.tendsto_stoppedProcess_dyadicCeilTime (exponentialMartingale θ W) τ T ω
      hZ_cont.continuousAt.continuousWithinAt
    simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), σn] using hconv
  have haesm : AEStronglyMeasurable
      (stoppedValue (exponentialMartingale θ W) (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hint_n n).aestronglyMeasurable)
      (Eventually.of_forall hlim_pt)
  have hlim_int := tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (hint_n n).aestronglyMeasurable) hint_bound hdom (Eventually.of_forall hlim_pt)
  simp_rw [hexp_n] at hlim_int
  exact ⟨haesm, tendsto_nhds_unique hlim_int tendsto_const_nhds⟩

end

/-! ### The stopped path -/

/-- The path minus the parabola. -/
def low (s : ℝ≥0) (W : Path) : ℝ := later 0 s W - (s:ℝ)^2

/-- The first time at which the path is at x + s². -/
def tau (x : ℝ) : Path → WithTop ℝ≥0 := levelPassageTime low x

/-- The smaller of that time and T. -/
def cut (x : ℝ) (T : ℝ≥0) (W : Path) : ℝ≥0 := (min (tau x W) (T : WithTop ℝ≥0)).untopA

/-- The event that the path reaches x + s². -/
def Reach (x : ℝ) : Set Path := {W | ∃ s, x ≤ low s W}

theorem low_cont (W : Path) : Continuous (low · W) :=
  (later_cont 0 W).sub (NNReal.continuous_coe.pow 2)

theorem low_measurable (s : ℝ≥0) : Measurable (low s) := (later_measurable s).sub_const _

/-- The exponential martingale. -/
def em (θ : ℝ) (t : ℝ≥0) (W : Path) : ℝ := Real.exp (θ * later 0 t W - θ^2 * t / 2)

theorem em_mean (θ x : ℝ) (T : ℝ≥0) :
    Integrable (fun W => em θ (cut x T W) W) wiener ∧ ∫ W, em θ (cut x T W) W ∂wiener = 1 := by
  have hW := (later_brownian 0).isFilteredPreBrownianReal_natural
      fun t => (later_measurable t).stronglyMeasurable
  have hτ : IsStoppingTime _ (tau x) := isStoppingTime_levelPassageTime
    (X := low) (fun t => (hW.adapted t).sub_const _) low_cont x
  have h := (stopped_mean hW (later_cont 0) θ hτ T).2
  have e : (fun W => em θ (cut x T W) W) = stoppedValue (exponentialMartingale θ (later 0))
      (fun ω' ↦ min (tau x ω') (T : WithTop ℝ≥0)) := by
    funext W; simp only [stoppedValue, exponentialMartingale_def, em, cut]
  rw [e]
  exact ⟨Integrable.of_integral_ne_zero (by rw [h]; exact one_ne_zero), h⟩

theorem tau_le {x : ℝ} {s : ℝ≥0} {W : Path} (h : x ≤ low s W) : tau x W ≤ s := by
  have : Function.hittingAfter (low · W) (Ici x) 0 ≤ s :=
    Function.hittingAfter_le_of_mem (bot_le : (0:ℝ≥0) ≤ s) h
  exact this

theorem cut_cases (x : ℝ) (hx : 0 ≤ x) (T : ℝ≥0) (W : Path) :
    (tau x W ≤ T ∧ low (cut x T W) W = x ∧ cut x T W ≤ T ∧ (cut x T W : WithTop ℝ≥0) = tau x W) ∨
    (¬ tau x W ≤ T ∧ cut x T W = T ∧ low T W < x) := by
  by_cases h : tau x W ≤ T
  · left
    have hf : tau x W < ⊤ := lt_of_le_of_lt h (WithTop.coe_lt_top T)
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 hf.ne
    have hc : cut x T W = u := by unfold cut; rw [min_eq_left h, ← hu]; exact WithTop.untopD_coe _ _
    have h1 := (levelPassageTime_spec_of_lt_top (low_cont W)
      (by simpa [low, later_zero] using hx) hf).1
    change low ((tau x W).untopD 0) W = x at h1
    rw [← hu, WithTop.untopD_coe] at h1
    refine ⟨h, by rw [hc]; exact h1, ?_, by rw [hc, hu]⟩
    rw [hc]; rw [← hu] at h; exact WithTop.coe_le_coe.1 h
  · right
    refine ⟨h, ?_, ?_⟩
    · unfold cut; rw [min_eq_right (not_le.1 h).le]; exact WithTop.untopD_coe _ _
    · by_contra h1
      exact h (tau_le (not_lt.1 h1))

theorem reach_iff (x : ℝ) (W : Path) : W ∈ Reach x ↔ ∃ n : ℕ, tau x W ≤ ((n:ℝ≥0) : WithTop ℝ≥0) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact ⟨n, (tau_le hs).trans (WithTop.coe_le_coe.2 hn)⟩
  · rintro ⟨n, hn⟩
    have hn : levelPassageTime low x W ≤ ((n:ℝ≥0) : WithTop ℝ≥0) := hn
    rw [levelPassageTime_le_iff_le_processRunningMax (low_cont W)] at hn
    obtain ⟨t, -, ht⟩ := exists_mem_Icc_eq_processRunningMax (low_cont W) (n:ℝ≥0)
    exact ⟨t, by rw [ht]; exact hn⟩

theorem tau_measurable (x : ℝ) : Measurable (tau x) :=
  measurable_levelPassageTime low_measurable low_cont x

theorem before_measurable (x : ℝ) (T : ℝ≥0) : MeasurableSet {W | tau x W ≤ T} :=
  tau_measurable x measurableSet_Iic

theorem reach_union (x : ℝ) : Reach x = ⋃ n : ℕ, {W | tau x W ≤ ((n:ℝ≥0) : WithTop ℝ≥0)} := by
  ext W; rw [reach_iff]; simp

theorem reach_measurable (x : ℝ) : MeasurableSet (Reach x) := by
  rw [reach_union]; exact MeasurableSet.iUnion fun n => before_measurable x _

/-! ### Sums of exponential martingales -/

/-- Σ c_k exp(-(j+k) z/2 - (j+k)² t/8). -/
def psum : List Int → Int → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | c :: cs, j, t, z => c * Real.exp (-(j*z)/2 - j^2*t/8) + psum cs (j+1) t z

theorem psum_eq (cs : List Int) (j : Int) (t z : ℝ) :
    psum cs j t z = Real.exp (-(j*(z+t^2))/2) * tsum cs j t (Real.exp (-(z+t^2)/2)) := by
  induction cs generalizing j with
  | nil => simp [psum, tsum]
  | cons c cs ih =>
    have e1 : Real.exp (-(j*z)/2 - j^2*t/8) = Real.exp (-(j*(z+t^2))/2) * fe j t := by
      rw [fe, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(((j+1:Int):ℝ)*(z+t^2))/2) =
        Real.exp (-(j*(z+t^2))/2) * Real.exp (-(z+t^2)/2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [psum, tsum, ih, e1, e2]; ring

theorem psum_mean (cs : List Int) (j : Int) (x : ℝ) (T : ℝ≥0) :
    Integrable (fun W => psum cs j (cut x T W) (x - later 0 (cut x T W) W)) wiener ∧
    ∫ W, psum cs j (cut x T W) (x - later 0 (cut x T W) W) ∂wiener = psum cs j 0 x := by
  induction cs generalizing j with
  | nil => simp [psum]
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := em_mean (j/2) x T
    obtain ⟨h3, h4⟩ := ih (j+1)
    have e (W : Path) : psum (c :: cs) j (cut x T W) (x - later 0 (cut x T W) W) =
        c * Real.exp (-(j*x)/2) * em (j/2) (cut x T W) W +
          psum cs (j+1) (cut x T W) (x - later 0 (cut x T W) W) := by
      rw [psum, em, mul_assoc, ← Real.exp_add]; congr 3; ring
    simp only [e]
    have h5 := h1.const_mul (c * Real.exp (-(j*x)/2))
    refine ⟨h5.add h3, ?_⟩
    rw [integral_add h5 h3, integral_const_mul, h2, h4, psum]
    simp

theorem psum_low {x : ℝ} (cs : List Int) {t : ℝ≥0} {W : Path} (h : low t W = x) :
    psum cs 1 t (x - later 0 t W) = tsum cs 1 t 1 := by
  have : x - later 0 t W + (t:ℝ)^2 = 0 := by rw [← h, low]; ring
  rw [psum_eq, this]; simp

/-- The chance to reach x + s². -/
def psi (x : ℝ) : ℝ := wiener.real (Reach x)

theorem indicator_mean (x : ℝ) (T : ℝ≥0) :
    Integrable ({W | tau x W ≤ T}.indicator fun _ => (1:ℝ)) wiener ∧
    ∫ W, {W | tau x W ≤ T}.indicator (fun _ => (1:ℝ)) W ∂wiener = wiener.real {W | tau x W ≤ T} :=
  ⟨(integrable_const 1).indicator (before_measurable x T),
    integral_indicator_one (before_measurable x T)⟩

/-- **The lower bound.** Here c is minus the list of the coefficients. -/
theorem hit_ge {c : List Int} {d x : ℝ} {T : ℝ≥0} (hx : 0 ≤ x) (hd : 0 ≤ d)
    (h1 : ∀ t ∈ Icc (0:ℝ) T, -d ≤ tsum c 1 t 1) (h2 : ∀ q ∈ Icc (0:ℝ) 1, 0 ≤ tsum c 1 T q) :
    -psum c 1 0 x ≤ d * psi x := by
  obtain ⟨i1, e1⟩ := psum_mean c 1 x T
  obtain ⟨i2, e2⟩ := indicator_mean x T
  have h := integral_mono i1.neg (i2.const_mul d) fun W => by
    simp only [Pi.neg_apply]
    rcases cut_cases x hx T W with ⟨a1, a2, a3, -⟩ | ⟨a1, a2, a3⟩
    · rw [psum_low c a2, indicator_of_mem (show W ∈ {W | tau x W ≤ T} from a1), mul_one]
      linarith [h1 _ ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 a3⟩]
    · rw [a2, indicator_of_notMem (show W ∉ {W | tau x W ≤ T} from a1), mul_zero, psum_eq]
      have h3 : 0 ≤ x - later 0 T W + (T:ℝ)^2 := by unfold low at a3; linarith
      have := h2 (Real.exp (-(x - later 0 T W + (T:ℝ)^2)/2))
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
      have := mul_nonneg (Real.exp_pos (-(((1:Int):ℝ)*(x - later 0 T W + (T:ℝ)^2))/2)).le this
      linarith
  simp only [Pi.neg_apply] at h
  rw [integral_neg, e1, integral_const_mul, e2] at h
  refine h.trans (mul_le_mul_of_nonneg_left (measureReal_mono fun W hW => ?_) hd)
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact (reach_iff x W).2 ⟨n, le_trans hW (WithTop.coe_le_coe.2 hn)⟩

/-- **The upper bound.** -/
theorem hit_le {c : List Int} {d x : ℝ} {T : ℝ≥0} {m : ℕ} (hx : 0 ≤ x) (hd : 0 < d)
    (hm : (m:ℝ) + 1 = 8*T) (h1 : ∀ t ∈ Icc (0:ℝ) T, d ≤ tsum c 1 t 1)
    (h2 : ∀ q ∈ Icc (0:ℝ) 1, d * q^m ≤ tsum c 1 T q) : d * psi x ≤ psum c 1 0 x := by
  obtain ⟨i1, e1⟩ := psum_mean c 1 x T
  let k : ℝ := Real.exp (-(4*T*x) + 4*T^3)
  let Q : ℝ≥0 → Path → ℝ := fun N W => k * em (4*T) (cut x N W) W
  have iQ (N : ℝ≥0) : Integrable (Q N) wiener := (em_mean (4*T) x N).1.const_mul k
  have eQ (N : ℝ≥0) : ∫ W, Q N W ∂wiener = k := by
    simp only [Q]; rw [integral_const_mul, (em_mean (4*T) x N).2, mul_one]
  have Qhit (N : ℝ≥0) (W : Path) (h : low (cut x N W) W = x) : 1 ≤ Q N W := by
    simp only [Q, k, em]
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have h3 : later 0 (cut x N W) W = x + (cut x N W : ℝ)^2 := by
      unfold low at h; linarith
    rw [h3]
    have : 0 ≤ 4*(T:ℝ)*((cut x N W : ℝ) - T)^2 := by positivity
    nlinarith
  have hN (N : ℝ≥0) (hTN : T ≤ N) : d * wiener.real {W | tau x W ≤ N} ≤ psum c 1 0 x := by
    obtain ⟨i2, e2⟩ := indicator_mean x N
    have i3 := (int_sub (iQ N) (iQ T)).const_mul d
    have h : ∫ W, d * {W | tau x W ≤ N}.indicator (fun _ => (1:ℝ)) W ∂wiener ≤
        ∫ W, (psum c 1 (cut x T W) (x - later 0 (cut x T W) W) + d * (Q N W - Q T W)) ∂wiener :=
      integral_mono (i2.const_mul d) (i1.add i3) fun W => by
      rcases cut_cases x hx T W with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩
      · have b1 : tau x W ≤ N := a1.trans (WithTop.coe_le_coe.2 hTN)
        have b2 : cut x N W = cut x T W := by unfold cut; rw [min_eq_left a1, min_eq_left b1]
        rw [psum_low c a2, indicator_of_mem (show W ∈ {W | tau x W ≤ N} from b1)]
        simp only [Q, b2]
        linarith [h1 _ ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 a3⟩]
      · have h3 : 0 ≤ x - later 0 T W + (T:ℝ)^2 := by unfold low at a3; linarith
        have h4 := h2 (Real.exp (-(x - later 0 T W + (T:ℝ)^2)/2))
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
        have h5 := mul_le_mul_of_nonneg_left h4
          (Real.exp_pos (-(((1:Int):ℝ)*(x - later 0 T W + (T:ℝ)^2))/2)).le
        rw [← psum_eq] at h5
        have h6 : Q T W = Real.exp (-(((1:Int):ℝ)*(x - later 0 T W + (T:ℝ)^2))/2) *
            Real.exp (-(x - later 0 T W + (T:ℝ)^2)/2)^m := by
          simp only [Q, k, em, a2]
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          have : (m:ℝ) = 8*T - 1 := by linarith
          rw [this]; push_cast; ring
        have h7 : {W | tau x W ≤ N}.indicator (fun _ => (1:ℝ)) W ≤ Q N W := by
          rcases cut_cases x hx N W with ⟨b1, b2, -, -⟩ | ⟨b1, -, -⟩
          · rw [indicator_of_mem (show W ∈ {W | tau x W ≤ N} from b1)]; exact Qhit N W b2
          · rw [indicator_of_notMem (show W ∉ {W | tau x W ≤ N} from b1)]
            simp only [Q, k, em]; positivity
        rw [a2]
        have h8 := mul_le_mul_of_nonneg_left h7 hd.le
        rw [h6]
        linarith
    rw [integral_const_mul, e2, integral_add i1 i3, e1, integral_const_mul,
      integral_sub (iQ N) (iQ T), eQ, eQ, sub_self, mul_zero, add_zero] at h
    exact h
  have hlim : Tendsto (fun n : ℕ => d * wiener.real {W | tau x W ≤ ((n:ℝ≥0) : WithTop ℝ≥0)}) atTop
      (𝓝 (d * psi x)) := by
    refine Tendsto.const_mul d ?_
    unfold psi
    rw [reach_union]
    refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop ?_)
    intro a b hab W hW
    exact le_trans (show tau x W ≤ ((a:ℝ≥0) : WithTop ℝ≥0) from hW)
      (WithTop.coe_le_coe.2 (by exact_mod_cast hab))
  obtain ⟨n0, hn0⟩ := exists_nat_ge T
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨n0, fun n hn =>
    hN n (hn0.trans (by exact_mod_cast hn))⟩)

end OracleCount.TautRange
