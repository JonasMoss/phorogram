module

public import SlopeNeeded.Compact
public import SlopeRule.Path
public import SlopeRule.Main
public import FrequencyRule.Choice
import Mathlib.Tactic

/-! # What a sharp rule knows

`needed`: if a rule is sharp and it is also a fit to the slopes sₙ, which are tight in L², then sₙ → f'
in measure on {f' ≠ 0}, in probability. `needed_risk`: the same for a rule that attains the constant of
the oracle in the mean. `hindsight`: for every sharp rule, the slope in a compact set for which its histogram is best. -/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule PilotFine GeneralPilot SharpRisk SlopeRule

variable {f : ℝ → ℝ} {δ η : ℝ} {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop}

/-- P holds with probability tending to one. For a set that is not measurable the probability of the
complement is an outer probability. -/
def Likely (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  Tendsto (fun n => (sampleLaw f n).real {X | ¬ P n X}) atTop (𝓝 0)

theorem Likely.le (hP : Likely f P) {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ n in atTop, (sampleLaw f n).real {X | ¬ P n X} ≤ ν := hP.eventually_le_const hν

theorem likely_of (hP : ∀ ν > 0, ∀ᶠ n in atTop, (sampleLaw f n).real {X | ¬ P n X} ≤ ν) :
    Likely f P := by
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hP (ε/2) (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [hN n (le_of_lt hn)]

theorem Likely.mono (h : H1Density f) (hP : Likely f P)
    (hPQ : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, P n X → Q n X) : Likely f Q := by
  have := sampleLaw_prob h
  refine likely_of fun ν hν => ?_
  filter_upwards [hP.le hν, hPQ] with n h1 h2
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h1
  filter_upwards [h2] with X hX
  exact fun hQ hP => hQ (hX hP)

theorem Likely.and (h : H1Density f) (hP : Likely f P) (hQ : Likely f Q) :
    Likely f fun n X => P n X ∧ Q n X := by
  have := sampleLaw_prob h
  refine likely_of fun ν hν => ?_
  filter_upwards [hP.le (half_pos hν), hQ.le (half_pos hν)] with n h1 h2
  refine (measureReal_mono (s₂ := {X | ¬ P n X} ∪ {X | ¬ Q n X}) fun X hX => ?_).trans
    ((measureReal_union_le _ _).trans (by linarith))
  exact not_and_or.mp hX

/-- Almost every sample is regular. -/
theorem likely_reg (h : H1Density f) : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
    0 < n ∧ ∀ i, X i ∈ Ico (0:ℝ) 1 := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := h.dens.reg n
  rw [h.law_ext] at this
  filter_upwards [this] with X hX
  exact ⟨hn, fun i => Ioo_subset_Ico_self (hX.mem i)⟩

/-- The slopes stay in a compact set of L²[0,1], up to a small probability. -/
def TightSlopes (f : ℝ → ℝ) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol) : Prop :=
  ∀ ν > 0, ∃ K : Set (Lp ℝ 2 unitVol), IsCompact K ∧
    ∀ᶠ n in atTop, (sampleLaw f n).real {X | (hs n X).toLp (s n X) ∉ K} ≤ ν

/-- The loss is that of the oracle plus o(n^{-2/3}), in probability. -/
def Sharp (f : ℝ → ℝ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins) : Prop :=
  ∀ η > 0, Likely f fun n X => (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - oracleLoss f X) ≤ η

variable {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
  {w : ∀ n : ℕ, (Fin n → ℝ) → ℝ}

theorem fit_of_loss (h : H1Density f) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {w : ℝ} {B : Bins} (hB : Short w B)
    (hl : (n:ℝ)^(2/3:ℝ) * (histLoss f X B - oracleLoss f X) ≤ η) :
    SlopeFit X w (deriv f) (η/(n:ℝ)^(2/3:ℝ)) B := by
  refine ⟨hB, fun C hC => ?_⟩
  have h1 := oracleLoss_le f X hC.1
  rw [histLoss_slope h hn hX hC.1] at h1
  rw [histLoss_slope h hn hX hB.1] at hl
  have h2 : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
  rw [← le_div_iff₀' h2] at hl
  linarith

/-- **Necessity.** A sharp rule that is also a fit to the slopes sₙ has sₙ → f' in measure on
{f' ≠ 0}, in probability. The bound w on the bins may depend on the sample. `w = 1` is no bound. -/
theorem needed (h : H1Density f) (hs : ∀ n X, MemLp (s n X) 2 unitVol) (ht : TightSlopes f hs)
    (hw : ∀ β, Likely f fun n X => β/cbrt n ≤ w n X)
    (hB : ∀ η > 0, Likely f fun n X => SlopeFit X (w n X) (s n X) (η/(n:ℝ)^(2/3:ℝ)) (B n X))
    (hsharp : Sharp f B) (hδ : 0 < δ) (hη : 0 < η) :
    Likely f fun n X => volume.real (farSet f (s n X) δ) < η := by
  have := sampleLaw_prob h
  refine likely_of fun ν hν => ?_
  obtain ⟨K, hK, hKs⟩ := ht (ν/3) (by positivity)
  obtain ⟨c, hc, β, hβ, H⟩ := slope_needed h hK hδ hη
  have hreg : Likely f fun n X => 0 < n ∧ ∀ i, X i ∈ Ico (0:ℝ) 1 := by
    refine Likely.mono (P := fun _ _ => True) h ?_ ((likely_reg h).mono fun n hn =>
      hn.mono fun X hX _ => hX)
    simp [Likely]
  have hall := (((hw β).and h (hB c hc)).and h (hsharp c hc)).and h hreg
  filter_upwards [hKs, H (ν/3) (by positivity), hall.le (show 0 < ν/3 by positivity)]
    with n h1 ⟨E, _, h2, h3⟩ h4
  refine (measureReal_mono (s₂ := {X | (hs n X).toLp (s n X) ∉ K} ∪ Eᶜ ∪ _) fun X hX => ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add h1 h2)) h4).trans_eq (by ring)))
  by_contra hno
  simp only [mem_union, not_or, mem_compl_iff, not_not, mem_ofPred_eq] at hno hX
  obtain ⟨⟨k1, k2⟩, ⟨⟨k3, k4⟩, k5⟩, k6, k7⟩ := hno
  exact lt_irrefl _ (h3 X k2 (s n X) (hs n X) k1 (not_lt.mp hX) _ _ _ k3
    (fit_of_loss h k6 k7 k4.1 k5) k4)

/-- A rule that attains the constant of the oracle in the mean is sharp. -/
theorem sharp_of_risk (h : H1Density f)
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, FreePartition (B n X))
    (hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n))
    (hl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (limitRisk f))) : Sharp f B := by
  have := sampleLaw_prob h
  intro η hη
  obtain ⟨C, -, hC⟩ := oracle_risk h
  have h1 := hl.sub (oracle_tendsto h)
  change Tendsto _ _ (𝓝 (limitRisk f - limitRisk f)) at h1
  rw [sub_self] at h1
  refine likely_of fun ν hν => ?_
  filter_upwards [hB, hi, h1.eventually_le_const (show 0 < η*ν by positivity),
    eventually_ge_atTop 1] with n hB hi hl hn
  have hio := (hC n hn).1
  have h2 : 0 ≤ᵐ[sampleLaw f n] fun X =>
      (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - oracleLoss f X) := by
    filter_upwards [hB] with X hX
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (oracleLoss_le f X hX))
  have h3 := mul_meas_ge_le_integral_of_nonneg h2 ((hi.sub hio).const_mul _) η
  have h4 : ∫ X, (n:ℝ)^(2/3:ℝ) * (histLoss f X (B n X) - oracleLoss f X) ∂sampleLaw f n ≤ η*ν := by
    rw [integral_const_mul, integral_sub hi hio, mul_sub]; exact hl
  refine le_of_mul_le_mul_left (le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun X hX => ?_)
    hη.le) (h3.trans h4)) hη
  exact (not_le.mp hX).le

/-- **Necessity, for the risk.** A rule that fits to the slopes sₙ and attains the constant of the
oracle has sₙ → f' in measure on {f' ≠ 0}, in probability. -/
theorem needed_risk (h : H1Density f) (hs : ∀ n X, MemLp (s n X) 2 unitVol) (ht : TightSlopes f hs)
    (hw : ∀ β, Likely f fun n X => β/cbrt n ≤ w n X) {τ : ℕ → ℝ}
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, SlopeFit X (w n X) (s n X) (τ n) (B n X))
    (hi : ∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n))
    (hl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (limitRisk f))) (hδ : 0 < δ) (hη : 0 < η) :
    Likely f fun n X => volume.real (farSet f (s n X) δ) < η := by
  refine needed h hs ht hw (fun η hη => ?_)
    (sharp_of_risk h (hB.mono fun n hn => hn.mono fun X hX => hX.1.1) hi hl) hδ hη
  refine Likely.mono (P := fun _ _ => True) h (by simp [Likely]) ?_
  filter_upwards [hB, hτ.eventually_le_const hη, eventually_gt_atTop 0] with n hB hτ hn
  filter_upwards [hB] with X hX _
  refine ⟨hX.1, fun C hC => (hX.2 C hC).trans (add_le_add le_rfl ?_)⟩
  rwa [le_div_iff₀' (by positivity)]

/-! ### The slope of a sharp rule in hindsight -/

/-- How much better another histogram fits to the slope s. -/
def fitGap {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) (B : Bins) : ℝ :=
  slopeCrit X s B - ⨅ C : {C : Bins // FreePartition C}, slopeCrit X s C.val

theorem short_one {B : Bins} (hB : FreePartition B) : Short 1 B :=
  ⟨hB, fun e he => by have := hB.proper e he; linarith⟩

theorem fit_of_gap {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) {s : ℝ → ℝ}
    (hs : MemLp s 2 unitVol) {B : Bins} (hB : FreePartition B) {τ : ℝ} (h : fitGap X s B ≤ τ) :
    SlopeFit X 1 s τ B := by
  refine ⟨short_one hB, fun C hC => ?_⟩
  have hb : BddBelow (range fun C : {C : Bins // FreePartition C} => slopeCrit X s C.val) :=
    ⟨_, by rintro _ ⟨C, rfl⟩; exact slopeCrit_ge hn hX hs C.2⟩
  have := ciInf_le hb ⟨C, hC.1⟩
  unfold fitGap at h
  linarith

theorem gap_of_fit {n : ℕ} {X : Fin n → ℝ} {s : ℝ → ℝ} {B : Bins} {τ : ℝ}
    (h : SlopeFit X 1 s τ B) : fitGap X s B ≤ τ := by
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨B, h.1.1⟩⟩
  have := le_ciInf fun C : {C : Bins // FreePartition C} =>
    sub_le_iff_le_add.mpr (h.2 C.val (short_one C.2))
  unfold fitGap; linarith

/-- **Every sharp rule has a pilot.** Let K be compact in L² with f' in K, and let sₙ in K be a slope
for which the histogram of the rule is as good as possible. Then sₙ → f' in measure on {f' ≠ 0}. -/
theorem hindsight (h : H1Density f) (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {K : Set (Lp ℝ 2 unitVol)} (hK : IsCompact K) (hfK : (deriv_memLp h).toLp (deriv f) ∈ K)
    (hsK : ∀ n X, (hs n X).toLp (s n X) ∈ K)
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, FreePartition (B n X)) (hsharp : Sharp f B)
    (hmin : ∀ η > 0, Likely f fun n X => ∀ (t : ℝ → ℝ) (ht : MemLp t 2 unitVol), ht.toLp t ∈ K →
      fitGap X (s n X) (B n X) ≤ fitGap X t (B n X) + η/(n:ℝ)^(2/3:ℝ)) (hδ : 0 < δ) (hη : 0 < η) :
    Likely f fun n X => volume.real (farSet f (s n X) δ) < η := by
  refine needed (w := fun _ _ => 1) h hs (fun ν hν => ⟨K, hK, .of_forall fun n => ?_⟩) (fun β => ?_)
    (fun η hη => ?_) hsharp hδ hη
  · have : {X | (hs n X).toLp (s n X) ∉ K} = ∅ := eq_empty_of_forall_notMem fun X hX => hX (hsK n X)
    rw [this, measureReal_empty]; exact hν.le
  · refine Likely.mono (P := fun _ _ => True) h (by simp [Likely]) ?_
    filter_upwards [FrequencyRule.cbrt_tendsto.eventually_ge_atTop (max β 1)] with n hn
    refine .of_forall fun X _ => ?_
    have h1 : 0 < cbrt n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
    exact (div_le_one h1).mpr ((le_max_left _ _).trans hn)
  · refine ((hsharp (η/2) (half_pos hη)).and h (hmin (η/2) (half_pos hη))).mono h ?_
    filter_upwards [hB, likely_reg h] with n hB hreg
    filter_upwards [hB, hreg] with X hBX hX ⟨h1, h2⟩
    refine fit_of_gap hX.1 hX.2 (hs n X) hBX ?_
    have h3 := gap_of_fit (fit_of_loss h hX.1 hX.2 (short_one hBX) h1)
    have h4 := h2 _ _ hfK
    have e : η/2/(n:ℝ)^(2/3:ℝ) + η/2/(n:ℝ)^(2/3:ℝ) = η/(n:ℝ)^(2/3:ℝ) := by ring
    linarith

end OracleCount.SlopeNeeded
