import Survey.Attainment
import SmallClaims.FixedCuts
import ShortBins.Equal
import ShortBins.ChargeMain
import HoldOut.Short
import ClosePair.Main

/-! # Choosing the number of fitted bins: the definitions

For every k the sample places the cuts of a histogram with k bins. A rule then chooses k. All rules here
minimize a criterion S k over k, so one definition, `Minimizes`, serves all. The rules differ in S only. The
statements are in `Survey/BinNumber.lean`. The second half links the definitions to the libraries. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Survey
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk
variable {n k : ℕ} {f : ℝ → ℝ} {w τ : ℝ} {c : Fin (k+1) → ℝ}

/-! ## The fits -/

/-- The bins between the cuts c 0, …, c k. -/
def between (c : Fin (k+1) → ℝ) : Bins := Finset.univ.image fun j : Fin k => (c j.castSucc, c j.succ)

/-- The cuts go from 0 to 1, and every bin has a width of at least w. -/
structure Wide (w : ℝ) (c : Fin (k+1) → ℝ) : Prop where
  first : c 0 = 0
  last : c (Fin.last k) = 1
  wide : ∀ j : Fin k, w ≤ c j.succ - c j.castSucc

/-- The least squares score of h on the data X. It is ∫ h² minus twice the mean of h over X. -/
def score (X : Sample n) (h : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..1, h x^2) - 2 * ((∑ i, h (X i)) / n)

/-- The score of h on fresh data, in mean. It is the loss of h without the term ∫ f². -/
def testScore (f h : ℝ → ℝ) : ℝ := (∫ x in (0:ℝ)..1, h x^2) - 2 * ∫ x in (0:ℝ)..1, h x * f x

/-- A fit with k bins: cuts that depend on the sample in a measurable way, with bins of width at least w.
The training score is within τ of the least possible with k such bins. -/
structure Fit (w τ : ℝ) (T : Sample n → Fin (k+1) → ℝ) : Prop where
  meas : Measurable T
  wide : ∀ X, Wide w (T X)
  best : ∀ X, ∀ c : Fin (k+1) → ℝ, Wide w c →
    score X (hist X (between (T X))) ≤ score X (hist X (between c)) + τ

/-- The histogram with the cuts T, computed from the sample. -/
def fitted (T : Sample n → Fin (k+1) → ℝ) (X : Sample n) : ℝ → ℝ := hist X (between (T X))

/-- The numbers of bins that are possible with a least width w. -/
abbrev Numbers (w : ℝ) := {k : ℕ // 1 ≤ k ∧ k * w ≤ 1}

/-- A fit for every possible number of bins. -/
abbrev Fits (w : ℝ) (n : ℕ) := ∀ k : Numbers w, Sample n → Fin (k+1) → ℝ

/-- The mean gap between the test score and the training score of a fit. It says how much the fit flatters
itself. -/
def gap (f : ℝ → ℝ) (T : Sample n → Fin (k+1) → ℝ) : ℝ :=
  ∫ X, (testScore f (fitted T X) - score X (fitted T X)) ∂samples f n

/-! ## The rules -/

/-- The choice K minimizes the criterion S, and it is a measurable function of the sample. -/
structure Minimizes {ι : Type} (S : ι → Sample n → ℝ) (K : Sample n → ι) : Prop where
  meas : ∀ k, MeasurableSet {X | K X = k}
  best : ∀ X k, S (K X) X ≤ S k X

/-- The training score plus the perfect correction, which is the mean gap. It needs f. -/
def perfect (f : ℝ → ℝ) (c : Fits w n) (k : Numbers w) (X : Sample n) : ℝ :=
  score X (fitted (c k) X) + gap f (c k)

/-- The training score plus 2 ∑ N²/(n²|I|) over the bins I of width at most 1/n. Here N is the number of
observations in I. It needs the sample only. -/
def charged (c : Fits w n) (k : Numbers w) (X : Sample n) : ℝ :=
  score X (fitted (c k) X) + 2 * ∑ j : Fin k,
    if c k X j.succ - c k X j.castSucc ≤ 1/n then
      (count X (c k X j.castSucc, c k X j.succ) / n : ℝ)^2 / (c k X j.succ - c k X j.castSucc) else 0

/-- The first b observations. -/
def train {b v : ℕ} (h : b + v ≤ n) (X : Sample n) : Sample b := fun i => X ⟨i, by omega⟩

/-- The next v observations. -/
def valid {b v : ℕ} (h : b + v ≤ n) (X : Sample n) : Sample v := fun i => X ⟨b + i, by omega⟩

/-- The score on the validation part of a histogram that was fitted to the training part. -/
def heldOut {b v : ℕ} (h : b + v ≤ n) (a : Fits w b) (k : Numbers w) (X : Sample n) : ℝ :=
  score (valid h X) (fitted (a k) (train h X))

/-- Hindsight: the least true loss in a list of fits, at this sample. -/
def hindsight {ι : Type} {m : ι → ℕ} (f : ℝ → ℝ) (c : ∀ k, Sample n → Fin (m k + 1) → ℝ)
    (X : Sample n) : ℝ := ⨅ k, loss f (fitted (c k) X)

/-- The mean of L divided by the mean of H tends to one. -/
def Matches (f : ℝ → ℝ) (L H : ∀ n, Sample n → ℝ) : Prop :=
  Tendsto (fun n => (∫ X, L n X ∂samples f n) / ∫ X, H n X ∂samples f n) atTop (𝓝 1)

/-- The two ranges of least widths that Lean covers, with the tolerance τ of the scores.
* `middle`: f has a continuous derivative, w → 0 and n w/log n → ∞.
* `short`: n² w lies between n^κ and n^(3/5-κ), for some κ > 0. -/
inductive Range (f : ℝ → ℝ) (w τ : ℕ → ℝ) : Prop
  | middle (smooth : ContDiffOn ℝ 1 f (Icc 0 1)) (small : Tendsto w atTop (𝓝 0))
      (large : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop)
      (near₁ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0))
      (near₂ : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0))
  | short (κ : ℝ) (pos : 0 < κ)
      (width : ∀ᶠ n : ℕ in atTop, (n:ℝ)^κ ≤ n^2*w n ∧ n^2*w n ≤ (n:ℝ)^(3/5-κ))
      (near : Tendsto (fun n : ℕ => ((n:ℝ)^2*w n)^(2/3:ℝ)*τ n) atTop (𝓝 0))

/-! ## The same definitions in the libraries -/

theorem wide_iff : Wide w c ↔ BinNumber.WideCuts w c :=
  ⟨fun h => ⟨h.first, h.last, h.wide⟩, fun h => ⟨h.first, h.last, h.wide⟩⟩

theorem wide_iff' : Wide w c ↔ c ∈ FactorFour.Cuts k w :=
  ⟨fun h => ⟨h.first, h.last, h.wide⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem score_hist (X : Sample n) (B : Bins) : score X (hist X B) = FrequencyRule.score X B := by
  rw [hist_eq]; rfl

theorem sum_between (h : StrictMono c) (F : ℝ × ℝ → ℝ) :
    ∑ e ∈ between c, F e = ∑ j : Fin k, F (c j.castSucc, c j.succ) :=
  Finset.sum_image fun _ _ _ _ e => Fin.castSucc_injective k (h.injective (Prod.mk.inj e).1)

theorem Wide.mono (hw : 0 < w) (h : Wide w c) : StrictMono c := ((wide_iff.mp h).cuts hw).mono

/-- The bins between the cuts are a partition. -/
theorem Wide.partition (hw : 0 < w) (h : Wide w c) : IsPartition (between c) :=
  isPartition_iff.mpr ((wide_iff.mp h).cuts hw).free

theorem hist_fitted (hw : 0 < w) (h : Wide w c) (X : Sample n) :
    hist X (between c) = FactorFour.fitted X c := by
  funext x
  rw [hist_eq, histogram, sum_between (h.mono hw)
    (fun e => (Ico e.1 e.2).indicator (fun _ => sampleHeight X e.1 e.2) x)]
  rfl

theorem fit_iff {T : Sample n → Fin (k+1) → ℝ} :
    Fit w τ T ↔ Measurable T ∧ ∀ X, BinNumber.NearBest w τ X (T X) := by
  constructor
  · intro h
    refine ⟨h.meas, fun X => ⟨wide_iff.mp (h.wide X), fun c hc => ?_⟩⟩
    have := h.best X c (wide_iff.mpr hc)
    rwa [score_hist, score_hist] at this
  · intro h
    refine ⟨h.1, fun X => wide_iff.mpr (h.2 X).wide, fun X c hc => ?_⟩
    rw [score_hist, score_hist]
    exact (h.2 X).best c (wide_iff.mp hc)

theorem fit_iff' (hw : 0 < w) {T : Sample n → Fin (k+1) → ℝ} : Fit w τ T ↔ FactorFour.Fits w τ T := by
  constructor
  · intro h
    refine ⟨h.meas, fun X => wide_iff'.mp (h.wide X), fun X c hc => ?_⟩
    have := h.best X c (wide_iff'.mpr hc)
    rwa [hist_fitted hw (h.wide X), hist_fitted hw (wide_iff'.mpr hc)] at this
  · intro h
    have h1 (X) : Wide w (T X) := wide_iff'.mpr (h.mem X)
    refine ⟨h.meas, h1, fun X c hc => ?_⟩
    rw [hist_fitted hw (h1 X), hist_fitted hw hc]
    exact h.near X c (wide_iff'.mp hc)

theorem fits_iff {c : Fits w n} : (∀ k, Fit w τ (c k)) ↔ CountCurve.Fits w τ c := by
  simp only [fit_iff]
  exact ⟨fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩, fun h k => ⟨h.meas k, h.near k⟩⟩

theorem loss_fitted {ι : Type} {m : ι → ℕ} (c : ∀ k, Sample n → Fin (m k + 1) → ℝ) (k : ι) (X : Sample n) :
    loss f (fitted (c k) X) = BinNumber.listLoss f c k X := loss_hist f X _

theorem hindsight_eq {ι : Type} {m : ι → ℕ} (c : ∀ k, Sample n → Fin (m k + 1) → ℝ) (X : Sample n) :
    hindsight f c X = BinNumber.hindsight f c X := by
  simp only [hindsight, loss_fitted]; rfl

theorem gap_eq (hw : 0 < w) {T : Sample n → Fin (k+1) → ℝ} (h : ∀ X, Wide w (T X)) :
    gap f T = FactorFour.meanGap f T := by
  simp only [gap, fitted, samples_eq, hist_fitted hw (h _)]; rfl

/-- The test score is the loss without ∫ f². -/
theorem testScore_loss (hf : Density f) (X : Sample n) (B : Bins) :
    testScore f (hist X B) = loss f (hist X B) - ∫ x in (0:ℝ)..1, f x^2 := by
  have hc : ContinuousOn f (uIcc 0 1) := hf.smooth.continuousOn
  have h1 (F : ℝ → ℝ) (hF : IntervalIntegrable F volume 0 1) :
      IntervalIntegrable (fun x => hist X B x * F x) volume 0 1 := by
    have : (fun x => hist X B x * F x) = fun x => ∑ e ∈ B, (Ico e.1 e.2).indicator
        (fun y => count X e / (n * (e.2 - e.1)) * F y) x := by
      funext x
      rw [hist, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hx : x ∈ Ico e.1 e.2 <;> simp [hx]
    rw [this]
    rw [intervalIntegrable_iff] at hF ⊢
    exact integrable_finsetSum _ fun e _ => (hF.const_mul _).indicator measurableSet_Ico
  have h2 : IntervalIntegrable (fun x => hist X B x) volume 0 1 := by
    simpa using h1 (fun _ => 1) intervalIntegrable_const
  have h3 := h1 _ h2
  have h4 := h1 _ hc.intervalIntegrable
  have h5 : IntervalIntegrable (fun x => f x^2) volume 0 1 := (hc.pow 2).intervalIntegrable
  have h6 := h3.sub (h4.const_mul 2)
  have e : loss f (hist X B) = ∫ x in (0:ℝ)..1,
      ((hist X B x * hist X B x - 2 * (hist X B x * f x)) + f x^2) :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [e, intervalIntegral.integral_add h6 h5,
    intervalIntegral.integral_sub h3 (h4.const_mul 2), intervalIntegral.integral_const_mul]
  simp only [testScore, sq]; ring

theorem gap_eq' (hf : Density f) (c : Fits w n) (k : Numbers w) :
    gap f (c k) = CountCurve.meanGap f c k := by
  simp only [gap, fitted, testScore_loss hf, samples_eq, loss_hist, score_hist]; rfl

theorem perfect_iff (hf : Density f) {c : Fits w n} {K : Sample n → Numbers w} :
    Minimizes (perfect f c) K ↔ CountCurve.PerfectChoice f c K := by
  have e (k : Numbers w) (X : Sample n) : perfect f c k X =
      FrequencyRule.score X (BinNumber.cutBins (c k X)) + CountCurve.meanGap f c k := by
    rw [perfect, gap_eq' hf, fitted, score_hist]; rfl
  exact ⟨fun h => ⟨h.meas, fun X k => by rw [← e, ← e]; exact h.best X k⟩,
    fun h => ⟨h.meas, fun X k => by rw [e, e]; exact h.best X k⟩⟩

theorem charged_iff {c : Fits w n} {K : Sample n → Numbers w} :
    Minimizes (charged c) K ↔ ShortBins.ChargedChoice c K := by
  have e (k : Numbers w) (X : Sample n) : charged c k X =
      FrequencyRule.score X (BinNumber.cutBins (c k X)) + 2 * ShortBins.shortPart X (c k X) := by
    simp only [charged, fitted, score_hist, count_eq]; rfl
  exact ⟨fun h => ⟨h.meas, fun X k => by rw [← e, ← e]; exact h.best X k⟩,
    fun h => ⟨h.meas, fun X k => by rw [e, e]; exact h.best X k⟩⟩

/-- The first b and the next v places, as the library numbers them. -/
def places {b v : ℕ} (h : b + v ≤ n) : Fin b ⊕ Fin v → Fin n :=
  Sum.elim (fun i => ⟨i, by omega⟩) fun i => ⟨b + i, by omega⟩

theorem places_injective {b v : ℕ} (h : b + v ≤ n) : Function.Injective (places h) := by
  rintro (i | i) (j | j) hij <;> simp only [places, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at hij
  · exact congrArg _ (Fin.ext hij)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

theorem heldOut_iff {b v : ℕ} {h : b + v ≤ n} {a : Fits w b} {K : Sample n → Numbers w} :
    Minimizes (heldOut h a) K ↔ HoldOut.Rule a (places h) K := by
  have e (k : Numbers w) (X : Sample n) : heldOut h a k X = HoldOut.validScore
      (HoldOut.train (places h) X) (HoldOut.valid (places h) X)
      (BinNumber.cutBins (a k (HoldOut.train (places h) X))) := by
    simp only [heldOut, fitted, hist_eq]; rfl
  exact ⟨fun h => ⟨h.meas, fun X k => by rw [← e, ← e]; exact h.best X k⟩,
    fun h => ⟨h.meas, fun X k => by rw [e, e]; exact h.best X k⟩⟩

theorem matches_iff {L H : ∀ n, Sample n → ℝ} : Matches f L H ↔
    Tendsto (fun n => (∫ X, L n X ∂sampleLaw f n) / ∫ X, H n X ∂sampleLaw f n) atTop (𝓝 1) := by
  simp only [Matches, samples_eq]

end Survey
