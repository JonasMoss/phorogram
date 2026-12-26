module

public import RegularSecond.Aggregate.PhaseNoise

/-! # Two remaining estimates for joint selection -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

variable {f v f' : ℝ → ℝ} {C : ℝ}

/-- The centered population term, uniformly over the candidate grids. -/
def DriftBound (f v : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ X ∂sampleLaw f n, ∀ a ∈ lineMultipliers, ∃ t : ℝ, ∀ m ∈ menu n, ∀ p,
      |drift f (lineKernels domain a n) X m p - t| ≤
        η * gap (LineSpline.pr v) n m + Y ⟨n,X⟩

/-- A lower bound on the loss over the menu. An O(γ) envelope suffices
here because its coefficient in the comparison can be arbitrarily small. -/
def Curvature (f v : ℝ → ℝ) (F : Set (ℝ × ℝ) := freeGrids) : Prop :=
  ∃ L > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ B : (Fin n → ℝ) → ℝ,
    Integrable B (sampleLaw f n) ∧
    (∫ X, B X ∂sampleLaw f n) ≤ L * lineScale f v n ∧
    ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n, ∀ p,
      gap (LineSpline.pr v) n m ≤
        2 * (loss f (1/m) (edge m p) X - bestLoss F f X) + B X

private theorem absorb {x y g j t u b z η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hη : 0 < η) (he : η ≤ 1/8)
    (hg : g ≤ 2*x + b) (hj : j ≤ 2*y + b)
    (h : x-y ≤ t-u) (ht : |t| ≤ 2*η*j + z) (hu : |u| ≤ 2*η*g + z) :
    x ≤ 3*y + 8*η*b + 4*z := by
  linarith only [h, (abs_le.mp ht).2, (abs_le.mp hu).1,
    mul_le_mul_of_nonneg_left hg hη.le, mul_le_mul_of_nonneg_left hj hη.le,
    mul_le_mul_of_nonneg_right he hx, mul_le_mul_of_nonneg_right he hy]

private theorem centered (D : LineSpline.Dens univ f v C) (hd : DriftBound f v)
    {η : ℝ} (he : 0 < η) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      ∀ a ∈ lineMultipliers, ∃ t : ℝ, ∀ m ∈ menu n, ∀ p,
        |errorAt f a X m p - t| ≤ 2*η*gap (LineSpline.pr v) n m + Y ⟨n,X⟩ := by
  obtain ⟨Y,hy,hY⟩ := hd η he
  obtain ⟨Z,hz,hZ⟩ := frozen_noise D he
  refine ⟨_,hy.add hz,?_⟩
  filter_upwards [hY,hZ] with n hy' hz'
  filter_upwards [hy',hz'] with X hx hu a ha
  obtain ⟨t,ht⟩ := hx a ha
  refine ⟨t, fun m hm p => ?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add (hu a ha m hm p) (ht m hm p)).trans_eq (by ring))

/-- The benchmark includes the entire shifted integer family. -/
def Covers (F : Set (ℝ × ℝ)) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ p, (1/(m:ℝ),edge m p) ∈ F

theorem free_covers : Covers freeGrids :=
  fun m hm _ => (show 0 < 1/(m:ℝ) by positivity)

theorem selected_ge {F : Set (ℝ × ℝ)} (hF : Covers F) (f : ℝ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, 0 ≤ selected f X - bestLoss F f X := by
  filter_upwards [pick_spec,menu_pos] with n h hp X
  have lower (m : ℕ) (hm : 0 < m) (p : Fin 8) :
      0 ≤ loss f (1 / m) (edge m p) X - bestLoss F f X :=
    sub_nonneg.mpr (bestLoss_le f X (G := (1/(m:ℝ), edge m p)) (hF m hm p))
  unfold selected
  exact lower _ (hp _ (h X).1) _

private theorem pathwise {F : Set (ℝ × ℝ)} (hF : Covers F) (D : LineSpline.Dens univ f v C) (hd : DriftBound f v)
    {η : ℝ} (he : 0 < η) (he1 : η ≤ 1/8) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ b : ℝ,
      (∀ m ∈ menu n, ∀ p, gap (LineSpline.pr v) n m ≤
        2 * (loss f (1/m) (edge m p) X - bestLoss F f X) + b) →
      selected f X - bestLoss F f X ≤
        3*(atPhase f 0 X - bestLoss F f X) + 8*η*b + 4*Y ⟨n,X⟩ := by
  obtain ⟨Y,hy,hu⟩ := centered D hd he
  refine ⟨Y,hy,?_⟩
  filter_upwards [hu, compare_anchor D.h1.sq, pick_spec, selected_ge hF f, menu_pos,
    count_spec (empiricalLine lineMultipliers (lineKernels domain)) D.energy_pos]
    with n h hc hw hr hp hj
  filter_upwards [h] with X hx b hb
  obtain ⟨a,ha,h1⟩ := hc X
  obtain ⟨t,ht⟩ := hx a ha
  have hm : anchor X ∈ menu n := (hj X).1.1
  have hj0 := hp _ hm
  have heq : atPhase f 0 X = loss f (1 / anchor X) (edge (anchor X) 0) X := by
    rw [at_zero, show edge (anchor X) 0 = 0 by simp [edge]]
    rfl
  have h0 : 0 ≤ atPhase f 0 X - bestLoss F f X := by
    rw [heq]
    exact sub_nonneg.mpr (bestLoss_le f X (G := (1 / (anchor X:ℝ), edge (anchor X) 0))
      (hF _ hj0 0))
  have hc0 := hb _ hm 0
  rw [← heq] at hc0
  exact absorb (hr X) h0 he he1 (hb _ (hw X).1 (phase (pick X) X)) hc0
    (by simpa only [sub_sub_sub_cancel_right] using h1)
    (ht _ hm 0) (ht _ (hw X).1 (phase (pick X) X))

/-- The empirical joint winner attains the given benchmark once the
population drift and lower loss estimates have been verified. -/
theorem regret_transfer {F : Set (ℝ × ℝ)} (hF : Covers F)
    (hf : LineH1 univ f f') (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')
    (hd : DriftBound f v) (hc : Curvature f v F)
    (hint : ∀ n, Integrable (bestLoss F f (n := n)) (sampleLaw f n))
    (ha : Tendsto (fun n => (∫ X, atPhase f 0 X - bestLoss F f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ X, selected f X - bestLoss F f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) := by
  obtain ⟨L,hl,hu⟩ := hc
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := min (1/8) (ε / (2*(7+8*L)))
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1/8 := min_le_left _ _
  have hη2 : η * (2*(7+8*L)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 2*(7+8*L))).mp (min_le_right _ _)
  obtain ⟨Y,hy,hY⟩ := pathwise hF D hd hη hη1
  filter_upwards [hY,hu,Anchored.small D hy hη,ha.eventually (gt_mem_nhds hη),
    selected_integrable hf,fixed_integrable hf 0,selected_ge hF f,hf.scale_facts domain 1]
    with n h1 h2 h3 h4 hi hj hr ⟨_,_,_,_,hg⟩
  obtain ⟨B,hb,hB,hw⟩ := h2
  rw [scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv] at hB h3
  have h0 := hint n
  have hA : Integrable (fun X => atPhase f 0 X - bestLoss F f X) (sampleLaw f n) :=
    hj.sub h0
  have hle : ∀ᵐ X ∂sampleLaw f n, selected f X - bestLoss F f X ≤
      3*(atPhase f 0 X - bestLoss F f X) + 8*η*B X + 4*Y ⟨n,X⟩ := by
    filter_upwards [h1,hw] with X hx hh
    exact hx _ hh
  have hi' := (hA.const_mul 3).add (hb.const_mul (8*η))
  have ht := integral_mono_ae (hi.sub h0) (hi'.add (h3.1.const_mul 4)) hle
  erw [integral_add hi' (h3.1.const_mul 4), integral_add (hA.const_mul 3) (hb.const_mul (8*η)),
    integral_const_mul, integral_const_mul, integral_const_mul] at ht
  simp only [Pi.sub_apply] at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (integral_nonneg fun X => hr X) hg.le), div_lt_iff₀ hg]
  have h5 := (div_lt_iff₀ hg).mp h4
  apply ht.trans_lt
  linarith only [h5, h3.2, mul_le_mul_of_nonneg_left hB hη.le,
    mul_le_mul_of_nonneg_right hη2 hg.le, mul_pos he hg]

theorem regret_of_drift_curvature (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (hm : LogMoment f (1/4)) (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')
    (hd : DriftBound f v) (hc : Curvature f v) :
    Tendsto (fun n => (∫ X, selected f X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) := by
  have hG : freeGrids ∈ lineFamilies univ := Or.inl ⟨rfl, rfl⟩
  have ha : Tendsto (fun n => (∫ X, atPhase f 0 X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) := by
    simp only [at_zero]
    exact frozen_line_family_regret domain hf hs hG hm
  exact regret_transfer free_covers hf D hv hd hc (hf.integrable_best domain hG) ha

end Phases
end OracleCount.RegularSecond.Aggregate
