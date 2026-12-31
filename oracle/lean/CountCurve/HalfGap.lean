import CountCurve.Envelope

/-! # The gap between two halves of the sample

`splitGap d X Y`: fit with the rule d on X and on Y, score each fit on the other data and on its
own, and average the two differences. The terms that are common to all fits cancel, so the root
bound that holds for the gap of a fit holds here too. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {b k : ℕ}

/-- The least squares score on the data Y of the histogram fitted to X. -/
def testScore (X Y : Fin b → ℝ) (B : Bins) : ℝ :=
  (∫ x in (0:ℝ)..1, histogram X B x^2) - 2*((∑ i, histogram X B (Y i))/b)

/-- The average gap between the score on the other half and the score on the own half. -/
def splitGap (d : (Fin b → ℝ) → Fin (k+1) → ℝ) (X Y : Fin b → ℝ) : ℝ :=
  ((testScore X Y (cutBins (d X)) - score X (cutBins (d X))) +
    (testScore Y X (cutBins (d Y)) - score Y (cutBins (d Y))))/2

/-- The error of the mean of a fit over other data. -/
def crossErr (f : ℝ → ℝ) (X Y : Fin b → ℝ) (c : Fin (k+1) → ℝ) : ℝ :=
  ∑ i, fit X c i * massErr f Y (c i.castSucc) (c i.succ)

theorem half_gap' {f : ℝ → ℝ} {c : Fin (k+1) → ℝ} (h : H1Density f) (hc : BinNumber.Cuts c)
    (X : Fin b → ℝ) : gapOf f X (cutBins c)/2 = crossErr f X X c := by
  have := half_gap hc h.dens.cont X
  simp only [massErr_ext hc] at this
  rw [← gapOf, gapOf_ext] at this
  exact this

theorem test_gap {f : ℝ → ℝ} {c : Fin (k+1) → ℝ} (h : H1Density f) (hc : BinNumber.Cuts c)
    (X Y : Fin b → ℝ) : testScore X Y (cutBins c) - score X (cutBins c) =
      gapOf f X (cutBins c) - 2*crossErr f X Y c := by
  have e : ∀ Y : Fin b → ℝ, (∑ i, histogram X (cutBins c) (Y i))/b =
      ∑ j, fit X c j * sampleMass Y (c j.castSucc) (c j.succ) := fun Y => by
    have h1 : ∀ y, histogram X (cutBins c) y =
        ∑ j : Fin k, (Ico (c j.castSucc) (c j.succ)).indicator (fun _ => fit X c j) y :=
      fun y => hc.sum fun e => (Ico e.1 e.2).indicator (fun _ => sampleHeight X e.1 e.2) y
    simp only [h1]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold sampleMass
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [indicator, mem_Ico]
  have h2 := half_gap' h hc X
  have h3 : crossErr f X X c - crossErr f X Y c =
      (∑ i, histogram X (cutBins c) (X i))/b - (∑ i, histogram X (cutBins c) (Y i))/b := by
    rw [e, e, crossErr, crossErr, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold massErr; ring
  unfold testScore score
  linarith

theorem fit_loss {f : ℝ → ℝ} {c : Fin (k+1) → ℝ} (h : H1Density f) (hc : BinNumber.Cuts c)
    (X : Fin b → ℝ) : stepLoss f c (fit X c) = histLoss f X (cutBins c) := by
  rw [← stepLoss_ext hc, ← histLoss_step hc h.dens.cont, GeneralPilot.histLoss_ext]

variable {f : ℝ → ℝ} {w τ C a Λ : ℝ} {R Z : (Fin b → ℝ) → ℝ}

/-- The error of a fit over other data, without the common term. -/
theorem Control.cross_le (H : Control f b w C a R Z) (h : H1Density f) (hw : 0 < w) (hC : 0 < C)
    {e : ℝ} (he : 0 < e) : ∀ᵐ Y ∂sampleLaw f b, ∀ (k : ℕ) (c : Fin (k+1) → ℝ) (X : Fin b → ℝ),
      WideCuts w c → |crossErr f X Y c - R Y| ≤ C/e*Z Y + e*(histLoss f X (cutBins c) + w^2) := by
  filter_upwards [H.other] with Y hY k c X hc
  refine Control.root hC he (add_nonneg (histLoss_nonneg _ _ _) (sq_nonneg _)) (H.nonneg Y) ?_
  have := hY k c (fit X c) hc
  rw [fit_loss h (hc.cuts hw)] at this
  exact this.trans_eq (by ring)

theorem splitGap_eq (h : H1Density f) {d : (Fin b → ℝ) → Fin (k+1) → ℝ} {X Y : Fin b → ℝ}
    (hX : BinNumber.Cuts (d X)) (hY : BinNumber.Cuts (d Y)) : splitGap d X Y =
      (gapOf f X (cutBins (d X)) + gapOf f Y (cutBins (d Y)))/2 -
        crossErr f X Y (d X) - crossErr f Y X (d Y) := by
  rw [splitGap, test_gap h hX, test_gap h hY]; ring

/-- In the scale b w, the split gap is at most Y/e plus e times the loss, for every number e. -/
theorem Control.split_le (H : Control f b w C a R Z) (h : H1Density f) (hC : 0 < C)
    (hs : Scale b w τ Λ) {d : ∀ k : Numbers w, (Fin b → ℝ) → Fin (k + 1) → ℝ} (hd : Fits w τ d)
    {e : ℝ} (he : 0 < e) : ∃ S : Set (Fin b → ℝ), (∀ᵐ X ∂sampleLaw f b, X ∈ S) ∧
      ∀ X ∈ S, ∀ Y ∈ S, ∀ k : Numbers w, b*w*|splitGap (d k) X Y| ≤ 2*C/e*(env w Z X + env w Z Y) +
        e*(4*Λ + 2*C*(env w Z X + env w Z Y) + 4*C*(b*w/((k:ℕ):ℝ)^2)) := by
  refine ⟨{X | (∀ k, |dev f R d k X| ≤ C/e*Z X + e*(listLoss f d k X + w^2)) ∧
      (∀ k, listLoss f d k X ≤ C*(τ + Z X + 1/((k:ℕ):ℝ)^2)) ∧
      ∀ (k : ℕ) (c : Fin (k+1) → ℝ) (V : Fin b → ℝ), WideCuts w c →
        |crossErr f V X c - R X| ≤ C/e*Z X + e*(histLoss f V (cutBins c) + w^2)},
    ((H.dev_le h hs.pos hC hd he).and ((H.loss_le h hs.pos hC hd).and
      (H.cross_le h hs.pos hC he))), ?_⟩
  rintro X ⟨x1, x2, x3⟩ Y ⟨y1, y2, y3⟩ k
  have cX := (hd.near k X).wide
  have cY := (hd.near k Y).wide
  rw [splitGap_eq h (cX.cuts hs.pos) (cY.cuts hs.pos)]
  have hs0 : 0 ≤ b*w := zero_le_one.trans hs.one
  have a1 := x1 k
  have a2 := y1 k
  have a3 := x3 k (d k Y) Y cY
  have a4 := y3 k (d k X) X cX
  have a5 := x2 k
  have a6 := y2 k
  unfold dev at a1 a2
  change |_ - _| ≤ _*_ + e*(listLoss f d k X + _) at a4
  change |_ - _| ≤ _*_ + e*(listLoss f d k Y + _) at a3
  have b1 : |(gapOf f X (cutBins (d k X)) + gapOf f Y (cutBins (d k Y)))/2 -
      crossErr f X Y (d k X) - crossErr f Y X (d k Y)| ≤
      2*(C/e)*(Z X + Z Y) + e*(2*listLoss f d k X + 2*listLoss f d k Y + 4*w^2) := by
    rw [abs_le] at a1 a2 a3 a4 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have b2 : 2*listLoss f d k X + 2*listLoss f d k Y + 4*w^2 ≤
      2*C*(2*τ + Z X + Z Y) + 4*C*(1/((k:ℕ):ℝ)^2) + 4*w^2 := by linarith
  have b3 := mul_le_mul_of_nonneg_left (b1.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left b2 he.le) _)) hs0
  refine b3.trans ?_
  have e1 : b*w*(2*(C/e)*(Z X + Z Y) + e*(2*C*(2*τ + Z X + Z Y) + 4*C*(1/((k:ℕ):ℝ)^2) + 4*w^2)) =
      2*C/e*(b*w*Z X + b*w*Z Y) + e*(4*(b*w*w^2) + 2*C*(2*(b*w*τ) + b*w*Z X + b*w*Z Y) +
        4*C*(b*w/((k:ℕ):ℝ)^2)) := by ring
  rw [e1]
  have p1 := hs.bound
  have p2 := hs.small
  unfold env
  have p3 : 2*C/e*(b*w*Z X + b*w*Z Y) ≤ 2*C/e*(b*w*Z X + 1 + (b*w*Z Y + 1)) := by
    gcongr <;> linarith
  have p4 : 2*C*(2*(b*w*τ) + b*w*Z X + b*w*Z Y) ≤ 2*C*(b*w*Z X + 1 + (b*w*Z Y + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact add_le_add p3 (mul_le_mul_of_nonneg_left (by linarith) he.le)

end OracleCount.CountCurve
