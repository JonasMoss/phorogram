module

public import TwoNormal.Interface
public import TameBins.GapArm
import Mathlib.Tactic

/-!
# The bins outside of the flat intervals: densities that agree there

`off J` is the part of the line outside of the intervals `J k`. A twin `g` of `h` agrees with `h`
there. So both give the same probability to all sets in `off J`, and a zone, a cell or a curved
piece of `h` in `off J` is one of `g`. The number of observations in a set in `off J` has the same
law for both (`err_obs`).
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Out
open TameBins
open TameBins.Zone (IsZone)
open TameBins.Zone.Parts (Err obs)
open TameBins.Zone.Cell (IsCell)

variable {f g h : ℝ → ℝ} {K n κ : ℕ} {J : Fin K → Set ℝ} {A V : Set ℝ} {φ s T a b r : ℝ}

/-- The part of the line outside of the intervals. -/
def off (J : Fin K → Set ℝ) : Set ℝ := (⋃ k, J k)ᶜ

/-- Twins agree outside of the intervals. -/
theorem eqOn (hg : Twin h J g) (hA : A ⊆ off J) : EqOn h g A := fun x hx =>
  (hg.off x fun k hk => hA hx (mem_iUnion.2 ⟨k, hk⟩)).symm

theorem zone_congr (hZ : IsZone h φ s a b) (e : EqOn h g (Icc a b)) : IsZone g φ s a b := by
  refine ⟨hZ.lt, hZ.slope_pos, fun x hx => e hx ▸ hZ.low x hx, fun x hx => e hx ▸ hZ.top x hx, ?_⟩
  refine hZ.slope.imp (fun k x hx y hy => ?_) fun k x hx y hy => ?_ <;>
    rw [← e hx, ← e hy] <;> exact k x hx y hy

theorem cell_congr (hc : IsCell h n φ T κ a b) (e : EqOn h g (Icc a b)) :
    IsCell g n φ T κ a b := by
  refine ⟨hc.lt, hc.len, hc.T_pos, hc.pos, hc.small, fun x hx => e hx ▸ hc.low x hx,
    fun x hx => e hx ▸ hc.top x hx, ?_⟩
  refine hc.slope.imp (fun k => ⟨k.1, fun x hx y hy => ?_⟩) (Or.imp (fun k x hx y hy => ?_)
    fun k x hx y hy => ?_) <;> rw [← e hx, ← e hy]
  exacts [k.2 x hx y hy, k x hx y hy, k x hx y hy]

theorem curved_congr (hc : Curved h a b) (e : EqOn h g (Ioo a b)) : Curved g a b :=
  ⟨fun x hx => e hx ▸ hc.pos x hx, hc.smooth.congr fun x hx => (e hx).symm, fun x hx => by
    rw [← (e.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq]; exact hc.slope x hx,
    hc.convex.imp (·.congr e) (·.congr e)⟩

/-- Both densities give the same probability to a set where they agree. -/
theorem law_eq (hA : MeasurableSet A) (e : EqOn h g A) : law g A = law h A := by
  rw [law, law, withDensity_apply _ hA, withDensity_apply _ hA]
  exact setLIntegral_congr_fun hA fun x hx => by rw [e hx]

theorem real_eq (hA : MeasurableSet A) (e : EqOn h g A) : (law g).real A = (law h).real A := by
  rw [measureReal_def, law_eq hA e, measureReal_def]

/-- The number of observations in a set where both densities agree has the same law. -/
theorem map_obs (hh : Density h) (hg : Density g) (hV : MeasurableSet V) (e : EqOn h g V) (n : ℕ) :
    (samples g n).map (fun X => (obs X V : ℝ)) = (samples h n).map fun X => (obs X V : ℝ) := by
  classical
  have := hh.prob
  have := hg.prob
  set ψ : ℝ → ℝ := V.indicator fun _ => 1
  have hψ : Measurable ψ := measurable_const.indicator hV
  have h1 : (law g).map ψ = (law h).map ψ := by
    ext t ht
    rw [Measure.map_apply hψ ht, Measure.map_apply hψ ht]
    have hc : law g Vᶜ = law h Vᶜ := by
      rw [prob_compl_eq_one_sub hV, prob_compl_eq_one_sub hV, law_eq hV e]
    simp only [ψ, indicator_const_preimage_eq_union]
    split_ifs <;> simp [law_eq hV e, hc]
  have h2 (f : ℝ → ℝ) (hf : Density f) : (samples f n).map (fun X => (obs X V : ℝ)) =
      (Measure.pi fun _ : Fin n => (law f).map ψ).map fun Y => ∑ i, Y i := by
    have := hf.prob
    have := (Measure.isProbabilityMeasure_map_iff (μ := law f) hψ.aemeasurable).2 inferInstance
    rw [← Measure.pi_map_pi (fun _ => hψ.aemeasurable), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext X
    exact Zone.Parts.obs_eq V X
  rw [h2 g hg, h2 h hh, h1]

/-- Few observations for `h` in a set are few for `g`, if both agree there. -/
theorem err_obs (hh : Density h) (hg : Density g) (hV : MeasurableSet V) (e : EqOn h g V)
    (hr : Err (samples h n) (fun X => (obs X V : ℝ)) r) :
    Err (samples g n) (fun X => (obs X V : ℝ)) r := by
  refine ⟨Zone.Parts.obs_memLp hg hV, le_trans (le_of_eq ?_) hr.2⟩
  have hm := Zone.Parts.measurable_obs (n := n) hV
  have k (f : ℝ → ℝ) : eLpNorm (fun X => (obs X V : ℝ)) 2 (samples f n) =
      eLpNorm id 2 ((samples f n).map fun X => (obs X V : ℝ)) := by
    rw [eLpNorm_map_measure aestronglyMeasurable_id hm.aemeasurable]; rfl
  rw [k, k, map_obs hh hg hV e]

/-- A property of all observations goes over from `h` to `g`, if it can fail only in `off J`. -/
theorem ae_obs (hh : Density h) (hg : Density g) (hn : 0 < n) (hA : MeasurableSet A)
    (e : EqOn h g A) (H : ∀ᵐ X ∂samples h n, ∀ k, X k ∉ A) : ∀ᵐ X ∂samples g n, ∀ k, X k ∉ A := by
  have := hh.prob
  have := hg.prob
  have h1 : law h A = 0 := by
    rw [← (measurePreserving_eval (fun _ : Fin n => law h) ⟨0, hn⟩).measure_preimage
      hA.nullMeasurableSet]
    refine measure_mono_null (fun X hX => ?_) (ae_iff.1 H)
    exact fun hX' : ∀ k, X k ∉ A => hX' ⟨0, hn⟩ hX
  refine ae_all_iff.2 fun i => ?_
  refine (measurePreserving_eval (fun _ : Fin n => law g) i).quasiMeasurePreserving.ae
    (p := fun x => x ∉ A) ?_
  rw [ae_iff]
  simpa [law_eq hA e] using h1

end TwoNormal.Out
