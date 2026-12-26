module

public import RegularSecond.Aggregate.PhaseLaw

/-! # Direct comparison with the phase-zero winner -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

variable {n : ℕ} {f f' : ℝ → ℝ}


/-- Twice the empirical mean of the within-bin pilot error residual.
Only differences between candidate grids matter. -/
def residual (e : ℝ → ℝ) (h b : ℝ) (X : Fin n → ℝ) :=
  2 * ((∑ i, (e (X i) - avg e h b (X i))) / n)

theorem score_identity {h : ℝ} (hh : 0 < h) (b : ℝ) {g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (X : Fin n → ℝ) :
    (∫ x, (hist h b X x - g x) ^ 2) = loss f h b X + base f g X +
      residual (fun x => g x - f x) h b X := by
  let e := fun x => g x - f x
  have he : MemLp e 2 volume := hg.sub hf
  have hH := memLp_hist (a := b) hh X
  have i1 : Integrable fun x => (hist h b X x - f x) ^ 2 := (hH.sub hf).integrable_sq
  have i2 : Integrable fun x => g x ^ 2 - f x ^ 2 := hg.integrable_sq.sub hf.integrable_sq
  have i3 : Integrable fun x => hist h b X x * e x := hH.integrable_mul he
  have i4 : Integrable fun x => (hist h b X x - f x) ^ 2 + (g x ^ 2 - f x ^ 2) := i1.add i2
  have eq : (∫ x, (hist h b X x - g x) ^ 2) =
      loss f h b X + (∫ x, (g x ^ 2 - f x ^ 2)) - 2 * ∫ x, hist h b X x * e x := by
    rw [loss, ← integral_add i1 i2, ← integral_const_mul, ← integral_sub i4 (i3.const_mul 2)]
    congr 1; ext x; simp only [e]; ring
  rw [eq, hist_pair_at b hh X he, base, residual, Finset.sum_sub_distrib]
  simp only [e, Finset.sum_sub_distrib]
  ring

def errorAt (f : ℝ → ℝ) (a : ℝ) (X : Fin n → ℝ) (m : ℕ) (p : Fin 8) :=
  residual (fun x => linePilot (lineKernels domain a n) X x - f x) (1 / m) (edge m p) X

/-- The same positive weights are used at both grids. Some individual
pilot therefore witnesses the score ordering. -/
theorem compare_grids (hf : MemLp f 2 volume) (hn : 0 < n) (X : Fin n → ℝ)
    {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (p q : Fin 8)
    (hw : score m X p ≤ score j X q) :
    ∃ a ∈ lineMultipliers, loss f (1/m) (edge m p) X - loss f (1/j) (edge j q) X ≤
      errorAt f a X j q - errorAt f a X m p := by
  by_contra! h
  apply hw.not_gt
  apply Finset.sum_lt_sum_of_nonempty lineMultipliers_nonempty
  intro a ha
  apply mul_lt_mul_of_pos_left _ (show 0 < cvWeight _ X from exp_pos _)
  obtain ⟨c,hc,hk⟩ := lineKernels_valid domain a ha
  have P : Pair univ univ := Or.inl ⟨rfl,rfl⟩
  have K := ker_cut P (by unfold gap4; positivity) (hk n hn)
  rw [show cut univ (lineKernels domain a n) = lineKernels domain a n by
    ext x y; simp [cut]] at K
  have hg := (pilot_spl K X).sq
  rw [score_identity (by positivity) _ hf hg, score_identity (by positivity) _ hf hg]
  have ht := h a ha
  unfold errorAt at ht
  linarith only [ht]

abbrev anchor (X : Fin n → ℝ) := frozenLinePick domain X

theorem compare_anchor (hf : MemLp f 2 volume) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∃ a ∈ lineMultipliers,
      selected f X - atPhase f 0 X ≤ errorAt f a X (anchor X) 0 -
        errorAt f a X (pick X) (phase (pick X) X) := by
  have hp : 0 < slopeEnergy (fun _ => 1) := by simp [slopeEnergy]
  filter_upwards [pick_spec, count_spec (empiricalLine lineMultipliers (lineKernels domain)) hp,
    menu_pos, eventually_gt_atTop 0] with n h hw hu hn X
  have hj : anchor X ∈ menu n := (hw X).1.1
  have ht := compare_grids hf hn X (hu _ (h X).1) (hu _ hj) _ 0 ((h X).2 _ hj 0).1
  rw [at_zero]
  simpa only [selected, lossAt, anchor, show edge (frozenLinePick domain X) 0 = 0 by
    simp [edge]] using ht

/-- A one-sided bound at the two selected grids suffices. Half the
realized regret can be absorbed. No rate on the opposite tail is needed. -/
def ResidualBound (f f' : ℝ → ℝ) : Prop :=
  ∃ Y : (n : ℕ) → (Fin n → ℝ) → ℝ,
    Tendsto (fun n => (∫ X, Y n X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Integrable (Y n) (sampleLaw f n) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ a ∈ lineMultipliers,
        errorAt f a X (anchor X) 0 - errorAt f a X (pick X) (phase (pick X) X) ≤
          (selected f X - bestLoss freeGrids f X) / 2 + Y n X

theorem regret_of_residual (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (hm : LogMoment f (1/4)) (hb : ResidualBound f f') :
    Tendsto (fun n => (∫ X, selected f X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) := by
  obtain ⟨Y,hy,hu⟩ := hb
  have hG : freeGrids ∈ lineFamilies univ := Or.inl ⟨rfl,rfl⟩
  have ha : Tendsto (fun n => (∫ X, atPhase f 0 X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) := by
    simp only [at_zero]
    exact frozen_line_family_regret domain hf hs hG hm
  have ht := (ha.add hy).const_mul 2
  rw [add_zero, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [regret_le_sum f, hf.scale_facts domain 1] with n h ⟨_,_,_,_,hg⟩
    exact div_nonneg (integral_nonneg fun X => (h X).1) hg.le
  filter_upwards [hu, compare_anchor hf.sq, selected_integrable hf, fixed_integrable hf 0,
    hf.scale_facts domain 1] with n ⟨hi,h⟩ hc hl hj ⟨_,_,_,_,hg⟩
  have h0 := hf.integrable_best domain hG n
  have h1 : Integrable (fun X => atPhase f 0 X - bestLoss freeGrids f X) (sampleLaw f n) := hj.sub h0
  have h2 := (h1.add hi).const_mul 2
  have hle : ∀ᵐ X ∂sampleLaw f n, selected f X - bestLoss freeGrids f X ≤
      2 * ((atPhase f 0 X - bestLoss freeGrids f X) + Y n X) := by
    filter_upwards [h] with X hx
    obtain ⟨a,ha,hc'⟩ := hc X
    linarith only [hc', hx a ha]
  have he := integral_mono_ae (hl.sub h0) h2 hle
  simp only [Pi.sub_apply, Pi.add_apply] at he
  rw [integral_const_mul, integral_add h1 hi] at he
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he hg.le

/-- A sufficient hypothesis involving only individual candidate grids.
The center may depend on both the sample and the pilot. It must be
common to all counts and phases for that pilot. -/
def MenuBound (f f' : ℝ → ℝ) : Prop :=
  ∃ Y : (n : ℕ) → (Fin n → ℝ) → ℝ,
    Tendsto (fun n => (∫ X, Y n X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Integrable (Y n) (sampleLaw f n) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ a ∈ lineMultipliers, ∃ t : ℝ, ∀ m ∈ menu n, ∀ p,
        |errorAt f a X m p - t| ≤
          (loss f (1/m) (edge m p) X - bestLoss freeGrids f X) / 2 + Y n X

theorem residual_of_menu (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (hm : LogMoment f (1/4)) (hb : MenuBound f f') : ResidualBound f f' := by
  obtain ⟨Y,hy,hu⟩ := hb
  have hG : freeGrids ∈ lineFamilies univ := Or.inl ⟨rfl,rfl⟩
  have ha := frozen_line_family_regret domain hf hs hG hm
  have hp : 0 < slopeEnergy (fun _ => 1) := by simp [slopeEnergy]
  refine ⟨fun n X => (lossAt f (anchor X) X - bestLoss freeGrids f X) / 2 + 2 * Y n X, ?_⟩
  have hi := empirical_line_bound domain hf hs lineMultipliers_nonempty
    (lineKernels_valid domain) one_pos
  have hr : ∀ᶠ n : ℕ in atTop, Integrable
      (fun X => lossAt f (anchor X) X - bestLoss freeGrids f X) (sampleLaw f n) :=
    hi.mono fun n h => h.1.sub (hf.integrable_best domain hG n)
  constructor
  · have ht := (ha.div_const 2).add (hy.const_mul 2)
    rw [zero_div, mul_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [hu, hr] with n h h1
    rw [integral_add (h1.div_const 2) (h.1.const_mul 2), integral_div, integral_const_mul]
    unfold anchor
    ring
  filter_upwards [hu, hr, pick_spec, count_spec (empiricalLine lineMultipliers
    (lineKernels domain)) hp] with n h h1 hw hj
  refine ⟨(h1.div_const 2).add (h.1.const_mul 2), ?_⟩
  filter_upwards [h.2] with X hx a ha'
  obtain ⟨t,ht⟩ := hx a ha'
  have h2 := (abs_le.mp (ht (anchor X) (hj X).1.1 0)).2
  have h3 := (abs_le.mp (ht (pick X) (hw X).1 (phase (pick X) X))).1
  rw [show edge (anchor X) 0 = 0 by simp [edge]] at h2
  unfold selected lossAt
  linarith only [h2,h3]

/-- The joint selector attains free hindsight if the centered residual
estimate holds over the menu. -/
theorem eight_phase_of_menu (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (hm : LogMoment f (1/4)) (hb : MenuBound f f') :
    Tendsto (fun n => (∫ X, selected f X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) ∧
    Tendsto (fun n => (bestRisk freeGrids f n -
      ∫ X, selected f X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 1) := by
  have hr := regret_of_residual hf hs hm (residual_of_menu hf hs hm hb)
  refine ⟨hr, ?_⟩
  have hG : freeGrids ∈ lineFamilies univ := Or.inl ⟨rfl,rfl⟩
  have ht := (hindsight_line univ domain f f' hf hs freeGrids hG (Or.inl hm)).sub hr
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [selected_integrable hf] with n hi
  dsimp only [gain]
  rw [integral_sub hi (hf.integrable_best domain hG n)]
  ring

end Phases
end OracleCount.RegularSecond.Aggregate
