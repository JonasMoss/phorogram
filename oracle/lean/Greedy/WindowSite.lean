import Greedy.Tails
import Greedy.SiteMoments

/-!
# From deterministic windows to the moments of a random site

A small window controls the second moment near the grid point. On the
event that displacement is at most u, the random oscillation and the
change in assigned noise can both be bounded by a deterministic-window
envelope. Its sixteenth moment suffices by Markov, without conditioning
on the chosen image or on its displacement.
-/

open MeasureTheory GreedyRounding GreedyTails
noncomputable section
namespace GreedyRisk

def LocalBound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Params) (s : Ω → Site) (K : ℝ) : Prop :=
  ∃ Y : Ω → ℝ, Integrable (fun x => Y x ^ 2) μ ∧
    (∀ᵐ x ∂μ, (s x).e ≤ 2*p.r → |(s x).err| ≤ Y x) ∧
    (∫ x, Y x ^ 2 ∂μ) ≤ K*p.r

def LargeBound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (s : Ω → Site) (W : ℝ) : Prop :=
  ∀ u : ℝ, 512 ≤ u → ∃ Z : Ω → ℝ,
    Integrable (fun x => Z x ^ 16) μ ∧
    (∀ᵐ x ∂μ, (s x).e ≤ u → |(s x).err| ≤ Z x ∧ |(s x).osc| ≤ Z x) ∧
    (∫ x, Z x ^ 16 ∂μ) ≤ W*u^8

/-- The bounds at a *fixed* comparison location. Only the displacements
and the two errors at this site must be measurable. For each deterministic
radius u, the large-window envelope may be chosen separately. -/
structure SiteWindows {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Params) (s : Ω → Site) (K W : ℝ) : Prop where
  measE : Measurable (fun x => (s x).e)
  measErr : Measurable (fun x => (s x).err)
  measOsc : Measurable (fun x => (s x).osc)
  localWindow : LocalBound μ p s K
  largeWindow : LargeBound μ s W

def windowCap (p : Params) (D W : ℝ) : ℝ :=
  primitiveCap p (sixthBound D) (1 + sixthBound (D+W)) (1 + sixthBound (D+W))

variable {D W K : ℝ}

theorem windowCap_nonneg (p : Params) (hd : 0 ≤ D) (hw : 0 ≤ W) :
    0 ≤ windowCap p D W := by
  have h₁ := sixthBound_nonneg hd
  have h₂ := sixthBound_nonneg (add_nonneg hd hw)
  unfold windowCap primitiveCap
  positivity

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p : Params} {s : Ω → Site}

/-- Separate the long-displacement event before using Markov on the
fixed window. The two events are not assumed independent. -/
theorem window_tail {u : ℝ} (hu : 512 ≤ u) {e v Z : Ω → ℝ}
    (ht : μ.real {x | u < e x} ≤ D/u^8)
    (hi : Integrable (fun x => Z x ^ 16) μ)
    (hb : ∀ᵐ x ∂μ, e x ≤ u → |v x| ≤ Z x)
    (hm : (∫ x, Z x ^ 16 ∂μ) ≤ W*u^8) :
    μ.real {x | u < |v x|} ≤ (D+W)/u^8 := by
  have hup : 0 < u := by linarith only [hu]
  have hZ : μ.real {x | u^16 ≤ Z x ^ 16} ≤ W/u^8 := by
    have hnn : 0 ≤ᵐ[μ] (fun x => Z x ^ 16) := by
      filter_upwards with x
      change 0 ≤ Z x ^ 16
      positivity
    have hM := (mul_meas_ge_le_integral_of_nonneg hnn hi (u^16)).trans hm
    apply (le_div_iff₀ (pow_pos hup 8)).mpr
    apply (mul_le_mul_iff_left₀ (pow_pos hup 8)).mp
    rw [mul_assoc, ← pow_add, show (8:ℕ)+8 = 16 from rfl, mul_comm _ (u^16)]
    exact hM
  have hsub : {x | u < |v x|} ≤ᵐ[μ] {x | u < e x} ∪ {x | u^16 ≤ Z x ^ 16} := by
    filter_upwards [hb] with x hx
    intro hv
    by_cases h : u < e x
    · exact Or.inl h
    · exact Or.inr (pow_le_pow_left₀ hup.le
        ((show u < |v x| from hv).le.trans (hx (le_of_not_gt h))) 16)
  have hmono := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [add_div]
  exact hmono.trans ((measureReal_union_le _ _).trans (add_le_add ht hZ))

private theorem fourth_of_tail {v : Ω → ℝ}
    (hd : 0 ≤ D) (hv : Measurable v)
    (ht : ∀ u : ℝ, 512 ≤ u → μ.real {x | u < |v x|} ≤ D/u^8) :
    Integrable (fun x => v x ^ 4) μ ∧ (∫ x, v x ^ 4 ∂μ) ≤ 1 + sixthBound D := by
  obtain ⟨hi,hm⟩ := sixth_moment hd (show Measurable (fun x => |v x|) from
      continuous_abs.measurable.comp hv) (fun _ => abs_nonneg _) ht
  have hub (x : Ω) : v x ^ 4 ≤ 1 + |v x| ^ 6 := by
    have heq : v x ^ 4 = |v x| ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ v x ^ 4)]
    rw [heq]
    rcases le_total |v x| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h (by decide : (4:ℕ) ≤ 6)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hdom : Integrable (fun x => 1 + |v x| ^ 6) μ :=
    (integrable_const (1:ℝ)).add hi
  have hint : Integrable (fun x => v x ^ 4) μ := by
    apply hdom.mono' (hv.pow_const 4).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ v x ^ 4)]
    exact hub x
  refine ⟨hint,(integral_mono hint hdom hub).trans ?_⟩
  rw [integral_add (integrable_const (1:ℝ)) hi]
  simpa using add_le_add (le_refl (1:ℝ)) hm

theorem SiteWindows.moments (h : SiteWindows μ p s K W)
    (hd : 0 ≤ D) (hw : 0 ≤ W)
    (ht : ∀ u : ℝ, 512 ≤ u → μ.real {x | u < (s x).e} ≤ D/u^8) :
    SiteMoments μ p s K (windowCap p D W) := by
  obtain ⟨ie,me⟩ := sixth_moment hd h.measE (fun _ => abs_nonneg _) ht
  have hErr (u : ℝ) (hu : 512 ≤ u) :
      μ.real {x | u < |(s x).err|} ≤ (D+W)/u^8 := by
    obtain ⟨Z,hi,hb,hm⟩ := h.largeWindow u hu
    exact window_tail hu (ht u hu) hi (hb.mono (fun _ hx he => (hx he).1)) hm
  have hOsc (u : ℝ) (hu : 512 ≤ u) :
      μ.real {x | u < |(s x).osc|} ≤ (D+W)/u^8 := by
    obtain ⟨Z,hi,hb,hm⟩ := h.largeWindow u hu
    exact window_tail hu (ht u hu) hi (hb.mono (fun _ hx he => (hx he).2)) hm
  obtain ⟨io,mo⟩ := fourth_of_tail (add_nonneg hd hw) h.measOsc hOsc
  obtain ⟨iw,mw⟩ := fourth_of_tail (add_nonneg hd hw) h.measErr hErr
  obtain ⟨Y,hi,hb,hm⟩ := h.localWindow
  exact SiteMoments.of_primitive p s h.measE h.measOsc h.measErr ie io iw me mo mw
    (near_mean_of_window p s Y hi hb hm)

#print axioms GreedyRisk.windowCap_nonneg
#print axioms GreedyRisk.SiteWindows.moments

end GreedyRisk
