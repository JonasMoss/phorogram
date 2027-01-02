module
public import Penalised.FastSurvivalPenalty
import Mathlib.Tactic

/-! Fixed-window energy comparison at unit price. A noisy optimum beats a nearly unit-spaced mesh comparator only if its squared length errors have small sum. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalCompare
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local PressureGrid PressureGaussian SurvivalConfidence SurvivalWindow SurvivalPenalty LongResponse.Interlace
open scoped Classical

variable {m : ℕ} {G : Grid m} {z : Vec m} {l r t M : ℝ} {D E : Bins}

def centered (G : Grid m) (z : Vec m) (l t x : ℝ) :=
  t * (RefreshPrune.noise G z x - RefreshPrune.noise G z l)

def energy (D : Bins) := ∑ e ∈ D, SurvivalPenalty.loss (e.2-e.1)

theorem small {x : ℝ} (hz : z ∉ failure G M) (hl : vertex G l) (hx : vertex G x)
    (h : x ∈ Icc l r) (hr : r-l ≤ 1026) (hm : 0 ≤ M) (ht : 0 < t)
    (hs : t*(M*√1026) ≤ 1/1000000) : |centered G z l t x| ≤ 1/1000000 := by
  have hd : |x-l| ≤ 1026 := by rw [abs_of_nonneg (sub_nonneg.mpr h.1)]; linarith [h.2]
  exact (SurvivalConfidence.bin hz hl hx hm hd ht).trans hs

theorem estimate (hz : z ∉ failure G M) (hl : vertex G l) (hr : r-l ∈ Icc (1024:ℝ) 1026)
    (hm : 0 ≤ M) (ht : 0 < t) (hs : t*(M*√1026) ≤ 1/1000000) (hd : piece G l r D) :
    |PressureGrid.gain G (t • z) D -
      (potential r (centered G z l t r) - potential l (centered G z l t l)) + energy D| ≤
      (r-l)/100000 := by
  let X := centered G z l t
  have h₀ : l < r := by linarith [hr.1]
  have he (e : ℝ × ℝ) (h : e ∈ D) :
      |edge (path G (t • z)) e.1 e.2 -
        (potential e.2 (X e.2) - potential e.1 (X e.1)) + SurvivalPenalty.loss (e.2-e.1)| ≤
        (e.2-e.1)/100000 := by
    obtain ⟨ha,hb,hc⟩ := hd.1.proper _ h
    have hi : path G (t • z) e.2 - path G (t • z) e.1 =
        √6*e.2^2/2 + X e.2 - (√6*e.1^2/2 + X e.1) := by
      rw [RefreshPrune.path_eq,RefreshPrune.path_eq]
      unfold X centered
      ring
    rw [SurvivalPenalty.identity hb hi]
    have h₁ := small hz hl (hd.1.knots _ h).1 ⟨ha,hb.le.trans hc⟩ hr.2 hm ht hs
    have h₂ := small hz hl (hd.1.knots _ h).2 ⟨ha.trans hb.le,hc⟩ hr.2 hm ht hs
    refine le_trans (le_of_eq ?_) (SurvivalPenalty.error (hd.2 _ h).1 h₁ h₂)
    unfold X
    congr 1
    ring
  have h := (Finset.abs_sum_le_sum_abs _ D).trans (Finset.sum_le_sum he)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ShapePatch.sum_sub hd.1 h₀ (fun x => potential x (X x)),
    ← Finset.sum_div,ShapePatch.sum_length hd.1 h₀] at h
  exact h

theorem comparator (hd : piece G l r E) (hl : l < r)
    (he : ∀ e ∈ E, e.2-e.1 ∈ Icc 1 SurvivalRound.unit) :
    energy E ≤ (r-l)/100000 := by
  refine (Finset.sum_le_sum fun e h => SurvivalPenalty.upper (he e h)).trans_eq ?_
  rw [← Finset.sum_div,ShapePatch.sum_length hd.1 hl]

theorem compare (hz : z ∉ failure G M) (hl : vertex G l) (hr : r-l ∈ Icc (1024:ℝ) 1026)
    (hm : 0 ≤ M) (ht : 0 < t) (hs : t*(M*√1026) ≤ 1/1000000)
    (hd : piece G l r D) (he : piece G l r E)
    (hu : ∀ e ∈ E, e.2-e.1 ∈ Icc 1 SurvivalRound.unit)
    (hb : PressureGrid.gain G (t • z) E ≤ PressureGrid.gain G (t • z) D) :
    energy D ≤ 3*(r-l)/100000 := by
  have h₁ := (abs_le.mp (estimate hz hl hr hm ht hs hd)).2
  have h₂ := (abs_le.mp (estimate hz hl hr hm ht hs he)).1
  linarith only [h₁,h₂,hb,comparator he (by linarith [hr.1]) hu]

theorem individual {e : ℝ × ℝ} (hd : piece G l r D) (he : e ∈ D)
    (hs : energy D ≤ 3*(r-l)/100000) (hr : r-l ≤ 1026) :
    e.2-e.1 ∈ Icc (3/4:ℝ) (3/2) := by
  have hb : (e.2-e.1-1)^2 ≤ energy D :=
    (SurvivalPenalty.lower (hd.2 _ he).1).trans (Finset.single_le_sum
      (f := fun i => SurvivalPenalty.loss (i.2-i.1))
      (fun i hi => (sq_nonneg _).trans (SurvivalPenalty.lower (hd.2 _ hi).1)) he)
  constructor <;> nlinarith

end OracleCount.Penalised.Extreme.Fast.SurvivalCompare
