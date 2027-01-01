import ShortBins.Low
import CountCurve.Packed
import CountCurve.Regret
import Mathlib.Tactic

/-! # The fits in natural units

`rel` is the score and `los` the loss of the fit with k bins, both in units r. The perfect
correction is the mean of the difference. -/

open MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ} {n : ℕ} {w τ r : ℝ} {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}

/-- The integral of f². -/
def sq2 (f : ℝ → ℝ) : ℝ := square (ext f) (0, 1)

def rel (f : ℝ → ℝ) (r : ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (k : Numbers w)
    (X : Fin n → ℝ) : ℝ := (sq2 f + score X (cutBins (c k X)))/r

def los (f : ℝ → ℝ) (r : ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (k : Numbers w)
    (X : Fin n → ℝ) : ℝ := listLoss f c k X/r

/-- Twice the mean squared error, up to the mean of the cross term. -/
def exc (f : ℝ → ℝ) (r : ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ) (k : Numbers w) : ℝ :=
  ∫ X, (los f r c k X - rel f r c k X) ∂sampleLaw f n

theorem bias_total_le (hf : Continuous f) {a b : ℝ} {l : List (ℝ × ℝ)} (hl : Chain w a b l) (hw : 0 < w) :
    total (bias f) l ≤ square f (a, b) := by
  induction hl with
  | nil a => simp [square]
  | @cons a r b l h t ih =>
    have har : a < r := by linarith
    have h1 := bias_eq hf har
    have h2 : 0 ≤ (prim f r - prim f a)^2/(r-a) := div_nonneg (sq_nonneg _) (by linarith)
    have h3 : square f (a, b) = square f (a, r) + square f (r, b) :=
      (intervalIntegral.integral_add_adjacent_intervals ((hf.pow 2).intervalIntegrable _ _)
        ((hf.pow 2).intervalIntegrable _ _)).symm
    rw [total_cons, h3]; linarith

theorem sq2_nonneg (f : ℝ → ℝ) : 0 ≤ sq2 f :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

theorem fit_chain (h : H1Density f) (hw : 0 < w) {k : ℕ} {d : Fin (k+1) → ℝ} (hd : WideCuts w d)
    (X : Fin n → ℝ) : ∃ l, Chain w 0 1 l ∧ l.length = k ∧ risk f X l = sq2 f + score X (cutBins d) ∧
      histLoss f X (cutBins d) = total (bias (ext f)) l + total (noise (ext f) X) l := by
  obtain ⟨l, h1, h2, h3⟩ := of_cuts hd
  have hC := hd.cuts hw
  refine ⟨l, h1, h2, ?_, ?_⟩
  · have := gain_cuts hC X
    rw [h3] at this
    rw [risk, sq2]; linarith
  · rw [loss_split h hC X, ← h3, ← h3, ← stepLoss_ext hC (avg f d), stepLoss]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [bias, SharpRisk.bias]
      rw [CountCurve.prim_ext (hC.mem _), CountCurve.prim_ext (hC.mem _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [avg]; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [noise, massErr]
      rw [CountCurve.prim_ext (hC.mem _), CountCurve.prim_ext (hC.mem _)]

theorem near_risk (h : NearBest w τ X (d : Fin (k+1) → ℝ)) (hw : 0 < w) {l : List (ℝ × ℝ)}
    (hl : Chain w 0 1 l) (hk : l.length = k) : sq2 f + score X (cutBins d) ≤ risk f X l + τ := by
  obtain ⟨e, h1, h2⟩ := to_cuts hl hk
  have h3 := h.best e h1
  have h4 := gain_cuts (h1.cuts hw) X
  rw [h2] at h4
  rw [risk]
  change square (ext f) (0, 1) + _ ≤ _
  linarith

variable (h : H1Density f) (hw : 0 < w) (hr : 0 < r) (hc : Fits w τ c)
include h hw hr hc

theorem los_nonneg (k : Numbers w) (X : Fin n → ℝ) : 0 ≤ los f r c k X :=
  div_nonneg (histLoss_nonneg _ _ _) hr.le

theorem los_bound : ∃ M, ∀ k X, los f r c k X ≤ M := by
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨(sq2 f + (1/w + F^2))/r, fun k X => ?_⟩
  obtain ⟨l, h1, h2, h3, h4⟩ := fit_chain h hw (hc.near k X).wide X
  have h5 := noise_top h.dens (fun x hx => (le_abs_self _).trans (hF x hx)) hw h1 X
  have h6 := bias_total_le h.dens.cont h1 hw
  unfold los listLoss
  rw [h4]
  gcongr
  exact h6

theorem rel_meas (k : Numbers w) : Measurable (rel f r c k) :=
  ((hc.score_meas hw k).const_add _).div_const _

theorem los_meas (k : Numbers w) : Measurable (los f r c k) := (hc.loss_meas hw h k).div_const _

theorem rel_bound (k : Numbers w) (X : Fin n → ℝ) : |rel f r c k X| ≤ (sq2 f + 1/w)/r := by
  have h1 := gain_le hw (hc.near k X).wide X
  have h2 := sq2_nonneg f
  rw [rel, abs_div, abs_of_pos hr]
  gcongr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rel_int (k : Numbers w) : Integrable (rel f r c k) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  exact Integrable.of_bound (rel_meas h hw hr hc k).aestronglyMeasurable _
    (ae_of_all _ (rel_bound h hw hr hc k))

theorem los_int (k : Numbers w) : Integrable (los f r c k) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  obtain ⟨M, hM⟩ := los_bound h hw hr hc
  exact Integrable.of_bound (los_meas h hw hr hc k).aestronglyMeasurable M (ae_of_all _ fun X => by
    rw [Real.norm_of_nonneg (los_nonneg h hw hr hc k X)]; exact hM k X)

theorem perfect_rel {K : (Fin n → ℝ) → Numbers w} (hK : PerfectChoice f c K) (X : Fin n → ℝ)
    (k : Numbers w) : rel f r c (K X) X + exc f r c (K X) ≤ rel f r c k X + exc f r c k := by
  have e (k) : meanGap f c k = r*exc f r c k := by
    rw [meanGap, exc, ← integral_const_mul]
    congr 1; funext Y
    have : ∫ x in (0:ℝ)..1, f x^2 = sq2 f := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      simp only [ext_eq hx]
    rw [this, los, rel, listLoss]; field_simp; ring
  have h1 := hK.best X k
  rw [e, e] at h1
  have e2 (k) : rel f r c k X + exc f r c k = (sq2 f + (score X (cutBins (c k X)) + r*exc f r c k))/r := by
    rw [rel]; field_simp; ring
  rw [e2, e2]
  gcongr

theorem choice_int {K : (Fin n → ℝ) → Numbers w} (hK : PerfectChoice f c K) :
    Integrable (fun X => los f r c (K X) X) (sampleLaw f n) := by
  have := sampleLaw_prob h n
  obtain ⟨M, hM⟩ := los_bound h hw hr hc
  exact Integrable.of_bound ((choice_meas hK.meas h hw hc).div_const _).aestronglyMeasurable M
    (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (los_nonneg h hw hr hc _ X)]; exact hM _ X)

end OracleCount.ShortBins
