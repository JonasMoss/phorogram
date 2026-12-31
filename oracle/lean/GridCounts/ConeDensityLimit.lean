module
public import GridCounts.ConeMassClock
public import GridCounts.ConeSampleLimit
import Mathlib.Tactic

/-! # The Poisson clock of a shrinking histogram window

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Work along arbitrary
sequences of windows. The reference point can vary inside each window.
One spare window width to the right supplies the last comparison tick.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)

structure ShrinkingWindow (N : ℕ → ℕ) (a w r : ℕ → ℝ) : Prop where
  small : Tendsto w atTop (𝓝 0)
  many : Tendsto (fun n => (N n : ℝ) * w n) atTop atTop
  inside : ∀ᶠ n in atTop, 0 ≤ a n ∧ 0 < w n ∧ a n + 2*w n ≤ 1
  reference : ∀ᶠ n in atTop, r n ∈ Icc (a n) (a n+w n)

def windowSite (a w : ℕ → ℝ) (n : ℕ) (t : unitInterval) := a n+w n*t.val

def countScale (f : ℝ → ℝ) (D : ℝ) (N : ℕ → ℕ) (w r : ℕ → ℝ) (n : ℕ) :=
  √(D / ((N n:ℝ) * w n * f (r n)))

variable {f : ℝ → ℝ} {a w r : ℕ → ℝ} {m D : ℝ} {N : ℕ → ℕ}

theorem densLaw_lower (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) {l b : ℝ}
    (h0 : 0 ≤ l) (hb : l ≤ b) (h1 : b ≤ 1) :
    (b-l)*m ≤ (densLaw f).real (Ioc l b) := by
  have hs : Icc l b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc h0 h1
  rw [densLaw_interval hf (fun x hx => hm.le.trans (hl x hx)) h0 hb h1]
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on (μ := volume) hb (intervalIntegrable_const (c := m))
      ((hf.mono hs).intervalIntegrable_of_Icc hb) (fun x hx => hl x (hs hx))

theorem ShrinkingWindow.clock [IsProbabilityMeasure (densLaw f)]
    (hw : ShrinkingWindow N a w r) (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hD : 0 < D) :
    WindowClock (densLaw f) N (windowSite a w) (countScale f D N w r) D := by
  have hi : ∀ᶠ n in atTop, 0 ≤ a n ∧ 0 < w n ∧ a n + w n ≤ 1 := by
    filter_upwards [hw.inside] with n hn
    exact ⟨hn.1,hn.2.1,by linarith [hn.2.1,hn.2.2]⟩
  have hr : ∀ᶠ n in atTop, m ≤ f (r n) := by
    filter_upwards [hi,hw.reference] with n hn h
    exact hl _ (Icc_subset_Icc hn.1 hn.2.2 h)
  have hd : Tendsto (fun n => (N n : ℝ) * w n * f (r n)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hw.many.atTop_mul_const hm)
    filter_upwards [hi,hr] with n hn hn'
    exact mul_le_mul_of_nonneg_left hn' (mul_nonneg (Nat.cast_nonneg _) hn.2.1.le)
  refine ⟨hD,?_,Eventually.of_forall (fun n => sqrt_nonneg _),?_,?_,?_⟩
  · unfold countScale
    simpa only [sqrt_zero] using ((tendsto_const_nhds (x := D)).div_atTop hd).sqrt
  · filter_upwards [hi] with n hn s t hst
    exact add_le_add_right (mul_le_mul_of_nonneg_left (show s.val ≤ t.val from hst) hn.2.1.le) _
  · filter_upwards [hw.inside,(hw.many.atTop_mul_const hm).eventually (eventually_ge_atTop 1)]
      with n hn hm'
    obtain ⟨ha,hp,hb⟩ := hn
    have h₁ : a n ≤ a n+w n := by linarith
    have h₂ : a n+w n ≤ a n+2*w n := by linarith
    have hmass := densLaw_lower hf hm hl (ha.trans h₁) h₂ hb
    rw [show a n+2*w n-(a n+w n) = w n by ring] at hmass
    refine ⟨a n+2*w n,?_,?_⟩
    · simpa [windowSite] using h₁.trans h₂
    simp [meanCount,windowSite]
    rw [← Ioc_union_Ioc_eq_Ioc h₁ h₂, measureReal_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,mul_add]
    apply add_le_add le_rfl
    rw [mul_assoc] at hm'
    exact hm'.trans (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _))
  · intro ε hε
    filter_upwards [densLaw_clock hf hm hl hD hw.small hi hw.reference ε hε,
      hi,hr,hw.many.eventually (eventually_gt_atTop 0)] with n hn hi' hr' hp t
    have hN : 0 < (N n:ℝ) := pos_of_mul_pos_left hp hi'.2.1.le
    have hfr := hm.trans_le hr'
    have he : countScale f D N w r n ^ 2 * (N n:ℝ) = D / (w n * f (r n)) := by
      rw [countScale,Real.sq_sqrt (div_nonneg hD.le (mul_nonneg hp.le hfr.le))]
      field_simp
    simp [meanCount,windowSite,← mul_assoc,he]
    exact hn t

theorem densLaw_atomless (f : ℝ → ℝ) : NullSingletonClass (densLaw f) where
  measure_singleton x := (withDensity_absolutelyContinuous _ _)
    (measure_singleton (μ := volume.restrict (Ioc (0:ℝ) 1)) x)

theorem ShrinkingWindow.poisson_limit [IsProbabilityMeasure (densLaw f)]
    (hw : ShrinkingWindow N a w r) (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hD : 0 < D)
    {K : ℕ → Set unitInterval} (hK : ∀ n, (K n).Finite) :
    ∃ Y : ℕ → Batch → Path, (∀ n, Measurable (Y n)) ∧
      (∀ n b, EqOn (Y n b) (windowCounts (densLaw f) N (windowSite a w)
        (countScale f D N w r) n b) (K n)) ∧
      Tendsto (fun n => (sampleLaw (densLaw f) (N n)).map (Y n))
        atTop (𝓝 ((wienerMeasure 1).map (fun f => √D • f))) := by
  have := densLaw_atomless f
  rw [← windowProb_eq_wiener isBrownianReal_gluedWienerProcess hD]
  exact (hw.clock hf hm hl hD).poisson_limit isBrownianReal_gluedWienerProcess hK

theorem ShrinkingWindow.linear_clock (hw : ShrinkingWindow N a w r) (hD : 0 < D) :
    WindowClock linearLaw N (windowSite a w) (countScale density D N w r) D := by
  have : IsProbabilityMeasure (densLaw density) :=
    inferInstanceAs (IsProbabilityMeasure linearLaw)
  exact hw.clock (f := density) (by unfold density; fun_prop) (by norm_num : (0:ℝ) < 1/2)
    (fun _ hx => le_add_of_nonneg_right hx.1) hD

end OracleCount.GridCone
