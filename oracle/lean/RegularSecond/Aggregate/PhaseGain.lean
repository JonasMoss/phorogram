module

public import RegularSecond.Aggregate.PhaseExpansion

/-! # Hindsight gain of the empirical eight-phase rule -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

variable {f v f' : ℝ → ℝ} {C c η : ℝ} {k : ℕ → ℝ → ℝ → ℝ}

theorem single_drift (D : LineSpline.Dens univ f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker univ (gap4 c n) (k n)) (he : 0 < η) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∃ t : ℝ,
      ∀ m ∈ menu n, ∀ p, |drift f (k n) X m p - t| ≤
        η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
  have P : Pair univ univ := Or.inl ⟨rfl,rfl⟩
  obtain ⟨Y,hy,hY⟩ := Anchored.slope_remainder D P hc K
  obtain ⟨A,ha,hW⟩ := Moving.wave_gap D hc he
  let L := 2 + 1/(2*η)
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨_, hy.scale (show 0 ≤ L+A by positivity), ?_⟩
  filter_upwards [hY,hW,Anchored.drift_gap D hc he,nums D hc] with n h1 hw hd O X
  obtain ⟨d,E,R,hr,hu,hd'⟩ := h1 X
  have hs := (mul_le_mul_of_nonneg_right (show 1 ≤ R^2 by nlinarith)
    (by positivity : 0 ≤ (n:ℝ)^(-(5/6):ℝ))).trans hu
  rw [one_mul] at hs
  refine ⟨sig v d (gap4 c n)/(6 * bestCount (LineSpline.pr v) n ^ 2), ?_⟩
  intro m hm p
  have h3 := hd m hm R _ hr hd'
  dsimp only at h3
  apply (Moving.exc_le (edge m p) D E O.pos O.le (O.menu m hm).1 O.Mpos).trans
  unfold L at *
  linarith only [h3,hw m hm (edge m p),mul_le_mul_of_nonneg_left hs ha,
    mul_le_mul_of_nonneg_left hu hl]

theorem frozen_drift (D : LineSpline.Dens univ f v C) : DriftBound f v := by
  classical
  intro η he
  have single (a : ℝ) (ha : a ∈ lineMultipliers) :
      ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∃ t : ℝ,
        ∀ m ∈ menu n, ∀ p, |drift f (lineKernels domain a n) X m p - t| ≤
          η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
    obtain ⟨c,hc,h⟩ := lineKernels_valid domain a ha
    apply single_drift (k := lineKernels domain a) D hc _ he
    intro n hn
    have K := ker_cut (Or.inl ⟨rfl,rfl⟩ : Pair univ univ)
      (by unfold gap4; positivity) (h n hn)
    rwa [show cut univ (lineKernels domain a n) = lineKernels domain a n by
      ext x y; simp [cut]] at K
  choose! Y hy h using single
  refine ⟨_,sum_remainders lineMultipliers Y hy,?_⟩
  filter_upwards [(eventually_all_finset lineMultipliers).mpr h] with n hn
  refine ae_of_all _ fun X a ha => ?_
  obtain ⟨t,ht⟩ := hn a ha X
  refine ⟨t,fun m hm p => ?_⟩
  exact (ht m hm p).trans (add_le_add le_rfl (Finset.single_le_sum
    (f := fun i => Y i ⟨n,X⟩) (fun i hi => (hy i hi).1 _) ha))

/-- The joint empirical choice of count and phase on ℝ attains the full
leading expected gain against all positive widths and arbitrary origins. -/
theorem eight_phase (hf : LineH1 univ f f') (hs : HalfSmooth univ f') (hm : LogMoment f (1/4)) :
    Tendsto (fun n => (∫ X, selected f X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) ∧
    Tendsto (fun n => (bestRisk freeGrids f n -
      ∫ X, selected f X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 1) :=
  eight_phase_of_drift hf hs hm fun _ _ => frozen_drift

end Phases
end OracleCount.RegularSecond.Aggregate
