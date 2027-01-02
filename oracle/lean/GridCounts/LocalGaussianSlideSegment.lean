module
public import GridCounts.LocalGaussianSlideInterval
public import GridCounts.LocalSlide
import Mathlib.Tactic

/-! # Translating a score on one segment

For oracle/notes/ratio-one-general.md, §4, Lemma 4. A score range
of width 3d contains an interval of width d and all its translates
by amounts of absolute value at most d.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {A : Set ℝ}
  {m b u v : ℝ}

theorem has_slide_segment (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hmin : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t)
    (ha : MeasurableSet A) (hp : (densLaw f).real A < 1) (hb : 0 < b)
    (huv : u ≤ v) (hs : Icc u v ⊆ Icc (0:ℝ) 1 ∩ Aᶜ)
    {z : ℝ → ℝ} (hc : ContinuousOn (deriv z) (Icc u v))
    (hd : ∀ t ∈ Icc u v, DifferentiableAt ℝ z t ∧ deriv z t ∈ Icc (0:ℝ) (1/b))
    {d : ℝ} (hd0 : 0 < d) (hwidth : z u + 3*d ≤ z v)
    {Y : ℝ → ScorePair} (e : ℝ → ScorePair)
    (hy : ∀ t ∈ Icc u v, Y t = e (z t)) (he : ∀ t s, e t + e s = e (t+s))
    {a : ℝ} (ha' : |a| ≤ d) :
    HasSlide (outsideLaw (densLaw f) A) Y (m*d*b) (e a) := by
  let l := z u + d
  obtain ⟨ha₀,ha₁⟩ := abs_le.mp ha'
  obtain ⟨w,hw,hw1,hwm,hwE⟩ :=
    outside_score_interval hf hm hmin ha hp hb huv hs hc hd (l := l) hd0
      (by unfold l; linarith) (by unfold l; linarith)
  obtain ⟨w',hw',hw1',hwm',hwE'⟩ :=
    outside_score_interval hf hm hmin ha hp hb huv hs hc hd (l := l-a) hd0
      (by unfold l; linarith) (by unfold l; linarith)
  refine ⟨w,w',hw,hw1,hwm,hw',hw1',hwm',?_⟩
  intro H _ _
  rw [hwE (fun t => H (Y t)) (fun s => H (e s)) (fun t ht => congrArg H (hy t ht)),
    hwE' (fun t => H (Y t + e a)) (fun s => H (e (s+a)))
      (fun t ht => by rw [hy t ht,he])]
  rw [intervalIntegral.integral_comp_add_right (fun s => H (e s)) a,
    sub_add_cancel,show l-a+d+a = l+d by ring]

end OracleCount.GridCone
