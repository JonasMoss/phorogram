import CountCurve.Fluct
import SharpRisk.Interior

/-! # The gap between test and training score, for all wide histograms at once

`half_gap_sq`: up to one term that is common to all histograms, the gap is at most the root of
Z times the loss. `noise_le`, `near_le` and `loss_lower` give the size of the losses. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk

variable {k m n : ℕ} {w h L : ℝ} {c : Fin (k+1) → ℝ} {g : Fin k → ℝ} {f : ℝ → ℝ} {X : Fin n → ℝ}

/-- The loss of the step function with heights g. -/
def stepLoss (f : ℝ → ℝ) (c : Fin (k+1) → ℝ) (g : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∫ x in c i.castSucc..c i.succ, (g i - f x)^2

def lossPrim (f : ℝ → ℝ) (c : Fin (k+1) → ℝ) (g : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin k, ∫ x in c i.castSucc..clamp (c i.castSucc) (c i.succ) x, (g i - f x)^2

theorem lossPrim_total (hc : BinNumber.Cuts c) :
    lossPrim f c g 1 - lossPrim f c g 0 = stepLoss f c g := by
  unfold lossPrim stepLoss
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clamp_right (hc.lt i).le (hc.mem _).2, clamp_left (hc.mem _).1,
    intervalIntegral.integral_same, sub_zero]

theorem stepLoss_nonneg (hc : BinNumber.Cuts c) : 0 ≤ stepLoss f c g :=
  Finset.sum_nonneg fun i _ =>
    intervalIntegral.integral_nonneg_of_forall (hc.lt i).le fun _ => sq_nonneg _

theorem localLoss (hc : BinNumber.Cuts c) (hf : Continuous f) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |f x - f y| ≤ L*|x-y|) (g : Fin k → ℝ) :
    LocalLoss c g f (lossPrim f c g) L := by
  have hi : ∀ (r : ℝ) (a b : ℝ), IntervalIntegrable (fun x => (r - f x)^2) volume a b :=
    fun r a b => Continuous.intervalIntegrable (by fun_prop) _ _
  refine ⟨fun x y hxy => Finset.sum_le_sum fun i _ => ?_, ?_⟩
  · rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (hi _ _ _) (hi _ _ _)]
    exact intervalIntegral.integral_nonneg_of_forall (clamp_mono _ _ hxy) fun _ => sq_nonneg _
  · intro i a b y r ha hab hb hr hy hx
    have e : lossPrim f c g b - lossPrim f c g a = ∫ x in a..b, (g i - f x)^2 := by
      unfold lossPrim
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [clamp_of_mem ⟨ha.trans hab,hb⟩, clamp_of_mem ⟨ha,hab.trans hb⟩,
          intervalIntegral.integral_interval_sub_left (hi _ _ _) (hi _ _ _)]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hj | hj
        · have h1 : c j.succ ≤ a :=
            (hc.mono.monotone (Fin.succ_le_castSucc_iff.mpr hj)).trans ha
          rw [clamp_right (hc.lt j).le h1, clamp_right (hc.lt j).le (h1.trans hab), sub_self]
        · have h1 : b ≤ c j.castSucc :=
            hb.trans (hc.mono.monotone (Fin.succ_le_castSucc_iff.mpr hj))
          rw [clamp_left h1, clamp_left (hab.trans h1), sub_self]
      · simp
    rw [e]
    have h1 : ∫ _ in a..b, (g i - f y)^2 ≤ ∫ x in a..b, (2*(g i - f x)^2 + 2*(L*r)^2) := by
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (((hi _ _ _).const_mul 2).add intervalIntegrable_const) fun x hx' => ?_
      have h2 := (hL x y).trans (mul_le_mul_of_nonneg_left (hx x hx') hL0)
      have h3 : (f x - f y)^2 ≤ (L*r)^2 := sq_le_sq' (abs_le.mp h2).1 (abs_le.mp h2).2
      nlinarith [sq_nonneg ((g i - f x) - (f x - f y))]
    rw [intervalIntegral.integral_add ((hi _ _ _).const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul] at h1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith

/-- The heights of the fitted histogram, and the averages of f. -/
def fit (X : Fin n → ℝ) (c : Fin (k+1) → ℝ) (i : Fin k) := sampleHeight X (c i.castSucc) (c i.succ)

def avg (f : ℝ → ℝ) (c : Fin (k+1) → ℝ) (i : Fin k) :=
  (prim f (c i.succ) - prim f (c i.castSucc)) / (c i.succ - c i.castSucc)

/-- The common term. -/
def common (f : ℝ → ℝ) (m : ℕ) (h : ℝ) (X : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, f (j*h) * massErr f X (j*h) (((j:ℝ)+1)*h)

/-- Half of the gap between the test and the training score, without the common term. -/
def excess (f : ℝ → ℝ) (m : ℕ) (h : ℝ) (X : Fin n → ℝ) (c : Fin (k+1) → ℝ) : ℝ :=
  (histLoss f X (cutBins c) - (∫ x in (0:ℝ)..1, f x^2) - score X (cutBins c))/2 - common f m h X

private theorem bin_int (hf : Continuous f) (r a b : ℝ) :
    ∫ x in a..b, (r - f x)^2 = r^2*(b-a) - 2*r*(prim f b - prim f a) + ∫ x in a..b, f x^2 := by
  have e : (fun x => (r - f x)^2) = fun x => (r^2 - 2*r*f x) + f x^2 := by funext x; ring
  rw [e, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, prim_sub hf, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem histLoss_step (hc : BinNumber.Cuts c) (hf : Continuous f) (X : Fin n → ℝ) :
    histLoss f X (cutBins c) = stepLoss f c (fit X c) := by
  rw [PartitionOn.histLoss_cont hc.free X hf, lossOf, hc.sum fun e => binLossOf f X e.1 e.2]
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun x _ => ?_
  simp only [fit]; ring

theorem sum_sq (hc : BinNumber.Cuts c) (hf : Continuous f) :
    ∑ i : Fin k, ∫ x in c i.castSucc..c i.succ, f x^2 = ∫ x in (0:ℝ)..1, f x^2 := by
  have hi : ∀ a b, IntervalIntegrable (fun x => f x^2) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  have := sum_steps fun j => ∫ x in (0:ℝ)..c j, f x^2
  rw [hc.last, hc.first, intervalIntegral.integral_same, sub_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ =>
    (intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)).symm

theorem half_gap (hc : BinNumber.Cuts c) (hf : Continuous f) (X : Fin n → ℝ) :
    (histLoss f X (cutBins c) - (∫ x in (0:ℝ)..1, f x^2) - score X (cutBins c))/2 =
      ∑ i, fit X c i * massErr f X (c i.castSucc) (c i.succ) := by
  rw [histLoss_step hc hf, score_eq hc, ← sum_sq hc hf, stepLoss, sub_neg_eq_add,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (sub_pos.mpr (hc.lt i)).ne'
  rw [bin_int hf, fit, sampleHeight, massErr]
  field_simp
  ring

private theorem massErr_eq {a b : ℝ} (hab : a ≤ b) :
    massErr f X a b = (leftCDF X b - prim f b) - (leftCDF X a - prim f a) := by
  rw [massErr, sampleMass_eq X hab]; ring

/-- The bound for the fluctuations in the cells. -/
def CellBound (f : ℝ → ℝ) (X : Fin n → ℝ) (m : ℕ) (h : ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ j < m, ∀ a b, (j:ℝ)*h ≤ a → a ≤ b → b ≤ ((j:ℝ)+1)*h → |massErr f X a b| ≤ M j

variable {M : ℕ → ℝ}

theorem heights_sq (hw : 0 < w) (hwh : w ≤ h) (hh2 : h ≤ 2*w) (hm : m * h = 1)
    (hc : WideCuts w c) (hf : Continuous f) (hL0 : 0 ≤ L) (hL : ∀ x y, |f x - f y| ≤ L*|x-y|)
    (hM : CellBound f X m h M) (g : Fin k → ℝ) :
    (∑ i, g i * massErr f X (c i.castSucc) (c i.succ) - common f m h X)^2 ≤
      ((∑ j ∈ Finset.range m, M j ^ 2)/w) * (36*stepLoss f c g + 1152*(L*w)^2) := by
  have hC := hc.cuts hw
  have hh := hw.trans_le hwh
  have := gap_sq (G := fun t => leftCDF X t - prim f t) hw hwh hh2 hm hc
    (localLoss hC hf hL0 hL g) (M := M) fun j hj a b h1 h2 h3 => by
      rw [← massErr_eq h2]; exact hM j hj a b h1 h2 h3
  rw [lossPrim_total hC] at this
  unfold common
  simp_rw [fun i : Fin k => massErr_eq (f := f) (X := X) (hC.lt i).le]
  rw [Finset.sum_congr rfl fun j (_ : j ∈ Finset.range m) => by
    rw [massErr_eq (f := f) (X := X) (show (j:ℝ)*h ≤ ((j:ℝ)+1)*h by nlinarith)]]
  exact this.trans_eq (by ring)

theorem excess_sq (hw : 0 < w) (hwh : w ≤ h) (hh2 : h ≤ 2*w) (hm : m * h = 1)
    (hc : WideCuts w c) (hf : Continuous f) (hL0 : 0 ≤ L) (hL : ∀ x y, |f x - f y| ≤ L*|x-y|)
    (hM : CellBound f X m h M) :
    excess f m h X c ^ 2 ≤ ((∑ j ∈ Finset.range m, M j ^ 2)/w) *
      (36*histLoss f X (cutBins c) + 1152*(L*w)^2) := by
  have hC := hc.cuts hw
  rw [excess, half_gap hC hf, histLoss_step hC hf]
  exact heights_sq hw hwh hh2 hm hc hf hL0 hL hM _

private theorem root_le {x Z Y : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (h : x^2 ≤ Z*Y) :
    |x| ≤ 36*Z + Y/144 := by
  refine abs_le_of_sq_le_sq (h.trans ?_) (by positivity)
  nlinarith [sq_nonneg (36*Z - Y/144)]

theorem excess_le (hw : 0 < w) (hwh : w ≤ h) (hh2 : h ≤ 2*w) (hm : m * h = 1)
    (hc : WideCuts w c) (hf : Continuous f) (hL0 : 0 ≤ L) (hL : ∀ x y, |f x - f y| ≤ L*|x-y|)
    (hM : CellBound f X m h M) :
    |excess f m h X c| ≤ 36*((∑ j ∈ Finset.range m, M j ^ 2)/w) +
      histLoss f X (cutBins c)/4 + 8*(L*w)^2 := by
  have := root_le (by have := histLoss_nonneg f X (cutBins c); positivity)
    (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw.le)
    (excess_sq hw hwh hh2 hm hc hf hL0 hL hM)
  linarith

/-- The loss of any wide histogram is at most a multiple of its bias, up to Z. -/
theorem noise_le (hw : 0 < w) (hwh : w ≤ h) (hh2 : h ≤ 2*w) (hm : m * h = 1)
    (hc : WideCuts w c) (hf : Continuous f) (hL0 : 0 ≤ L) (hL : ∀ x y, |f x - f y| ≤ L*|x-y|)
    (hM : CellBound f X m h M) :
    histLoss f X (cutBins c) ≤ 2*stepLoss f c (avg f c) +
      96*((∑ j ∈ Finset.range m, M j ^ 2)/w) + 22*(L*w)^2 := by
  have hC := hc.cuts hw
  have hZ : 0 ≤ (∑ j ∈ Finset.range m, M j ^ 2)/w :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw.le
  have b0 : 0 ≤ stepLoss f c (avg f c) := stepLoss_nonneg hC
  have l0 : 0 ≤ stepLoss f c (fit X c) := stepLoss_nonneg hC
  have h1 := root_le (by positivity) hZ (heights_sq hw hwh hh2 hm hc hf hL0 hL hM (fit X c))
  have h2 := root_le (by positivity) hZ (heights_sq hw hwh hh2 hm hc hf hL0 hL hM (avg f c))
  have h3 : stepLoss f c (fit X c) - stepLoss f c (avg f c) =
      ∑ i, fit X c i * massErr f X (c i.castSucc) (c i.succ) -
        ∑ i, avg f c i * massErr f X (c i.castSucc) (c i.succ) := by
    unfold stepLoss
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (sub_pos.mpr (hC.lt i)).ne'
    rw [bin_int hf, bin_int hf, fit, sampleHeight, massErr, avg]
    field_simp
    ring
  rw [histLoss_step hC hf]
  rw [abs_le] at h1 h2
  nlinarith [h1.1, h1.2, h2.1, h2.2]

end OracleCount.CountCurve
