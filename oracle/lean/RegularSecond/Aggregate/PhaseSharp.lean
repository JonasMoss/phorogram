module

public import RegularSecond.Aggregate.PhaseLocal
public import RegularSecond.Aggregate.PhaseSplit
public import RegularSecond.Aggregate.PhaseFew
public import RegularSecond.Aggregate.PhaseErrorBound

/-! # Uniform score accuracy on all competitive grids -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f v f' : ℝ → ℝ} {C c : ℝ}

open Anchored

variable (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
  (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')
  (H : Integrable v ∨ LogMoment f (1/2))

include hf hs D hv H

private theorem one_phase (b : ℕ → ℝ) (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    Likely f fun n X => ∀ g d r, Moving.Fine b f v c 1 n g d r →
      ∀ m ∈ menu n, competitive f v n (loss f (1/m) (b m) X) →
        2 * |Moving.exc b f v d c (fun x => g x - f x) r n m| ≤
          η * Gap.gapScale (LineSpline.pr v) n := by
  have hb := Moving.bad_likely b hf hc D hv
  have ho := Moving.exc_off b D hc (τ := 1) ⟨zero_le_one, le_rfl⟩ (thr C c)
    (fun _ he => by simpa only [one_mul] using Shift.spread_near b D hc H he) hη
  apply ((localized hf hs D hv b).and hb).mono
  filter_upwards [ho] with n h X hx g d r F m hm hl
  obtain ⟨hw,hu⟩ := hx.1 m hm hl
  refine h g d r F m hw (not_lt.mp fun ht => ?_)
  exact hu.not_ge (hx.2 m ((Moving.mem_bad b).mpr ⟨hw,ht⟩))

theorem sharp_likely (η : ℝ) (hη : 0 < η) : Likely f fun _ X => Sharp f v η X := by
  unfold Sharp
  apply likely_finset lineMultipliers (fun a n X => ∃ t : ℝ, ∀ m ∈ menu n, ∀ p : Fin 8,
    competitive f v n (loss f (1/m) (edge m p) X) →
      2 * |errorAt f a X m p - t| ≤ η * Gap.gapScale (LineSpline.pr v) n)
  intro a ha
  obtain ⟨c,hc,h⟩ := lineKernels_valid domain a ha
  have K : ∀ n, 0 < n → Ker univ (gap4 c n) (lineKernels domain a n) := by
    intro n hn
    have hk := ker_cut (Or.inl ⟨rfl,rfl⟩ : Pair univ univ)
      (by unfold gap4; positivity) (h n hn)
    rwa [show cut univ (lineKernels domain a n) = lineKernels domain a n by
      ext x y; simp [cut]] at hk
  have he := likely_finset (Finset.univ : Finset (Fin 8))
    (fun p n X => ∀ g d r, Moving.Fine (fun m => edge m p) f v c 1 n g d r →
      ∀ m ∈ menu n, competitive f v n (loss f (1/m) (edge m p) X) →
        2 * |Moving.exc (fun m => edge m p) f v d c (fun x => g x - f x) r n m| ≤
          η * Gap.gapScale (LineSpline.pr v) n)
    (fun p _ => one_phase hf hs D hv H (fun m => edge m p) hc hη)
  refine ((split_likely D hc K).and he).mono (.of_forall fun n X hx => ?_)
  obtain ⟨⟨t,ht⟩,he'⟩ := hx
  refine ⟨t, fun m hm p hl => ?_⟩
  obtain ⟨d,r,F,hF⟩ := ht p
  unfold errorAt Origins.errorAt
  rw [hF m hm]
  exact he' p (Finset.mem_univ _) _ _ _ F m hm hl

end OracleCount.RegularSecond.Aggregate.Phases
