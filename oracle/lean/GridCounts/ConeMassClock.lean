module
public import GridCounts.ConeIntensity
public import H1Counts.Density
public import Count.UniformTime
import Mathlib.Tactic

/-! # Cumulative mass of the sampled window

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The law in a physical
window is evaluated on half-open intervals, with the same convention as
the empirical counts. This also specializes to the density 1/2 + x.
-/

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} {a w r : ℕ → ℝ} {m D : ℝ}

theorem densLaw_interval (hf : ContinuousOn f (Icc 0 1))
    (hl : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) {l b : ℝ} (h0 : 0 ≤ l) (hb : l ≤ b) (h1 : b ≤ 1) :
    (densLaw f).real (Ioc l b) = ∫ z in l..b, f z := by
  have hs : Ioc l b ⊆ Icc (0:ℝ) 1 :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc h0 h1)
  have hp : 0 ≤ᵐ[volume.restrict (Ioc l b)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hl x (hs hx)
  rw [measureReal_def,densLaw,withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left (Ioc_subset_Ioc h0 h1),
      intervalIntegral.integral_of_le hb, integral_eq_lintegral_of_nonneg_ae hp
        ((hf.mono hs).aestronglyMeasurable measurableSet_Ioc)]

theorem densLaw_clock (hf : ContinuousOn f (Icc 0 1))
    (hm : 0 < m) (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hD : 0 < D)
    (hw : Tendsto w atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, 0 ≤ a n ∧ 0 < w n ∧ a n+w n ≤ 1)
    (hr : ∀ᶠ n in atTop, r n ∈ Icc (a n) (a n+w n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : unitInterval,
      |D / (w n * f (r n)) * (densLaw f).real (Ioc (a n) (a n+w n*t.val)) - D*t.val| ≤ ε := by
  intro ε hε
  filter_upwards [shrinking_intensity hf hm hl hD hw hi hr ε hε,hi] with n h hwin t
  obtain ⟨ha,hw',hb⟩ := hwin
  rw [densLaw_interval hf (fun x hx => hm.le.trans (hl x hx)) ha
    (le_add_of_nonneg_right (mul_nonneg hw'.le t.property.1))
    ((add_le_add_right (mul_le_of_le_one_right hw'.le t.property.2) _).trans hb)]
  exact h t

theorem linearLaw_clock (hD : 0 < D) (hw : Tendsto w atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, 0 ≤ a n ∧ 0 < w n ∧ a n+w n ≤ 1)
    (hr : ∀ᶠ n in atTop, r n ∈ Icc (a n) (a n+w n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : unitInterval,
      |D / (w n * density (r n)) * linearLaw.real (Ioc (a n) (a n+w n*t.val)) - D*t.val| ≤ ε :=
  densLaw_clock (f := density) (by unfold density; fun_prop) (by norm_num : (0:ℝ) < 1/2)
    (fun _ hx => le_add_of_nonneg_right hx.1) hD hw hi hr

end OracleCount.GridCone
