module

public import RegularSecond.Origins.Noise
public import RegularSecond.Origins.Curvature
public import RegularSecond.Aggregate.PhaseFinite

/-! # Finitely many origins

Fix functions o(·,0) = 0, o(·,1), …, o(·,q) of the number m of bins per unit length. `grids o` has all
grids of width 1/m, m ≥ 1, with one of the origins o m p. The rule `selected` of `Origins.Rule` picks both m
and p from the sample. It matches hindsight over `grids o` up to a smaller order than what hindsight gains
(`finite_origins`). So does the rule that only uses origin zero (`anchor_regret`). -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Origins
open Anchored LineSpline
open Phases (domain anchor phaseGrids)

variable {q : ℕ} (o : ℕ → Fin (q+1) → ℝ) {f v f' : ℝ → ℝ} {C : ℝ}

/-- All grids of width 1/m with one of the origins o m p. -/
def grids : Set (ℝ × ℝ) := ⋃ p, phaseGrids (fun m => o m p)

theorem grids_covers : Covers o (grids o) :=
  fun m hm p => mem_iUnion.mpr ⟨p, m, hm, rfl⟩

theorem grids_free : grids o ⊆ freeGrids := by
  intro G hG
  obtain ⟨p,h⟩ := mem_iUnion.mp hG
  exact Phases.phase_subset _ h

theorem best_integrable (hf : LineH1 univ f f') (n : ℕ) :
    Integrable (bestLoss (grids o) f (n := n)) (sampleLaw f n) := by
  have hw := hf.weak domain
  have hc : (grids o).Countable := by
    refine countable_iUnion fun p => ?_
    refine (countable_range fun m : ℕ => ((1 / (m:ℝ), o m p) : ℝ × ℝ)).mono ?_
    rintro _ ⟨m, _, rfl⟩
    exact ⟨m, rfl⟩
  refine (integrable_loss_weak hw (h := 1) (a := o 1 0) zero_lt_one n).mono'
    (measurable_bestLoss_weak hw hc (fun _ h => grids_free o h) n).aestronglyMeasurable
    (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (bestLoss_nonneg _ _ _)]
  exact bestLoss_le f X (G := (1, o 1 0)) (by simpa using grids_covers o 1 one_pos 0)

private def excess (f f' : ℝ → ℝ) (p : Fin (q+1)) {n : ℕ} (X : Fin n → ℝ) :=
  max ((bestRisk freeGrids f n - bestLoss (phaseGrids fun m => o m p) f X) / lineScale f f' n - 1) 0

private theorem union_bound {n : ℕ} (hγ : 0 < lineScale f f' n) (X : Fin n → ℝ) :
    (bestRisk freeGrids f n - bestLoss (grids o) f X) / lineScale f f' n ≤
      1 + ∑ p, excess o f f' p X := by
  have : Nonempty (grids o) := ⟨⟨_,grids_covers o 1 one_pos 0⟩⟩
  rw [div_le_iff₀ hγ, sub_le_comm]
  apply le_ciInf
  rintro ⟨G,hG⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp hG
  apply le_trans _ (bestLoss_le f X hp)
  rw [sub_le_comm, ← div_le_iff₀ hγ]
  have hs : excess o f f' p X ≤ ∑ r, excess o f f' r X :=
    Finset.single_le_sum (fun r _ => show 0 ≤ excess o f f' r X from le_max_right _ _)
      (Finset.mem_univ p)
  exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans hs)

private theorem anchor_integrable (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∀ᶠ n : ℕ in atTop, Integrable (fun X : Fin n → ℝ => lossAt f (anchor X) X) (sampleLaw f n) :=
  (empirical_line_bound domain hf hs lineMultipliers_nonempty (lineKernels_valid domain) one_pos).mono
    fun _ h => h.1

/-- **Origin zero is enough.** The rule that only picks the count, at origin zero, matches hindsight over
finitely many origins up to o(γ). No moment is needed. -/
theorem anchor_regret (h0 : ∀ m, o m 0 = 0) (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    Tendsto (fun n => (∫ X, lossAt f (anchor X) X - bestLoss (grids o) f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) := by
  have ha : Tendsto (fun n => (bestRisk freeGrids f n -
      ∫ X, lossAt f (anchor X) X ∂sampleLaw f n) / lineScale f f' n) atTop (𝓝 1) :=
    frozen_line_family_gain domain hf hs (Or.inl ⟨rfl,rfl⟩)
  have hsum := tendsto_finsetSum Finset.univ fun p _ => Phases.phase_upper hf hs (fun m => o m p)
  have ht := (hsum.const_add 1).sub ha
  simp only [Finset.sum_const_zero, add_zero, sub_self] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · have hpos : 0 < slopeEnergy (fun _ => 1) := by simp [slopeEnergy]
    filter_upwards [menu_pos, count_spec (empiricalLine lineMultipliers (lineKernels domain)) hpos,
      hf.scale_facts domain 1] with n hp hc ⟨_,_,_,_,hg⟩
    refine div_nonneg (integral_nonneg fun X => sub_nonneg.mpr ?_) hg.le
    have hj : 0 < anchor X := hp _ (hc X).1.1
    have h := bestLoss_le f X (G := (1/(anchor X:ℝ),o (anchor X) 0)) (grids_covers o _ hj 0)
    simpa only [h0,lossAt] using h
  filter_upwards [anchor_integrable hf hs,hf.scale_facts domain 1] with n hi ⟨_,_,_,_,hg⟩
  have := (hf.weak domain).isProbability_sample n
  have hb := best_integrable o hf n
  have he (p) : Integrable (excess o f f' p (n := n)) (sampleLaw f n) :=
    ((((integrable_const _).sub (Phases.phase_integrable hf (fun m => o m p) n)).div_const _).sub
      (integrable_const _)).sup (integrable_const _)
  have hsum' := integrable_finsetSum Finset.univ fun p _ => he p
  have hu := integral_mono (((integrable_const (bestRisk freeGrids f n)).sub hb).div_const
    (lineScale f f' n)) ((integrable_const 1).add hsum') (union_bound o hg)
  simp only [Pi.sub_apply,Pi.add_apply] at hu
  erw [integral_div, integral_sub (integrable_const _) hb, integral_const, probReal_univ,
    one_smul, integral_add (integrable_const _) hsum', integral_const, probReal_univ,
    one_smul, integral_finsetSum _ fun p _ => he p] at hu
  rw [integral_sub hi hb]
  unfold excess at hu
  rw [le_sub_iff_add_le, add_comm, ← add_div, sub_add_sub_cancel]
  exact hu

theorem selected_ge {F : Set (ℝ × ℝ)} (hF : Covers o F) (f : ℝ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, 0 ≤ selected o f X - bestLoss F f X := by
  filter_upwards [pick_spec o,menu_pos] with n h hp X
  exact sub_nonneg.mpr (bestLoss_le f X (G := (1/(pick o X:ℝ), o (pick o X) (phase o (pick o X) X)))
    (hF _ (hp _ (h X).1) _))

private theorem absorb {x y g j t u b z η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hη : 0 < η) (he : η ≤ 1/8) (hg : g ≤ 2*x + b) (hj : j ≤ 2*y + b)
    (h : x-y ≤ t-u) (ht : |t| ≤ 2*η*j + z) (hu : |u| ≤ 2*η*g + z) :
    x ≤ 3*y + 8*η*b + 4*z := by
  linarith only [h, (abs_le.mp ht).2, (abs_le.mp hu).1,
    mul_le_mul_of_nonneg_left hg hη.le, mul_le_mul_of_nonneg_left hj hη.le,
    mul_le_mul_of_nonneg_right he hx, mul_le_mul_of_nonneg_right he hy]

/-- On almost every sample the regret of the rule is at most three times that of the anchored rule, plus
small terms. -/
private theorem pathwise (h0 : ∀ m, o m 0 = 0) {F : Set (ℝ × ℝ)} (hF : Covers o F)
    (D : LineSpline.Dens univ f v C) {η : ℝ} (he : 0 < η) (he1 : η ≤ 1/8) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ b : ℝ,
      (∀ m ∈ menu n, ∀ p, gap (LineSpline.pr v) n m ≤
        2 * (loss f (1/m) (o m p) X - bestLoss F f X) + b) →
      selected o f X - bestLoss F f X ≤
        3*(lossAt f (anchor X) X - bestLoss F f X) + 8*η*b + 4*Y ⟨n,X⟩ := by
  obtain ⟨Y,hy,hY⟩ := frozen_drift o D η he
  obtain ⟨Z,hz,hZ⟩ := frozen_noise o D he
  refine ⟨_,hy.add hz,?_⟩
  filter_upwards [hY, hZ, compare_anchor o h0 D.h1.sq, pick_spec o, selected_ge o hF f, menu_pos,
    count_spec (empiricalLine lineMultipliers (lineKernels domain)) D.energy_pos]
    with n hy' hz' hc hw hr hp hj
  filter_upwards [hy',hz'] with X hx hu b hb
  obtain ⟨a,ha,h1⟩ := hc X
  obtain ⟨t,ht⟩ := hx a ha
  have cen (m) (hm : m ∈ menu n) (p) :
      |errorAt o f a X m p - t| ≤ 2*η*gap (LineSpline.pr v) n m + (Y ⟨n,X⟩ + Z ⟨n,X⟩) :=
    (abs_sub_le _ _ _).trans ((add_le_add (hu a ha m hm p) (ht m hm p)).trans_eq (by ring))
  have hm : anchor X ∈ menu n := (hj X).1.1
  have hc0 := hb _ hm 0
  rw [h0] at hc0
  have h2 : 0 ≤ lossAt f (anchor X) X - bestLoss F f X :=
    sub_nonneg.mpr (bestLoss_le f X (G := (1 / (anchor X:ℝ), 0)) (by simpa only [h0] using hF _ (hp _ hm) 0))
  exact absorb (hr X) h2 he he1 (hb _ (hw X).1 (phase o (pick o X) X)) hc0
    (by simpa only [sub_sub_sub_cancel_right] using h1) (cen _ hm 0) (cen _ (hw X).1 _)

/-- If the rule that only uses origin zero matches hindsight over a family F that contains all the grids,
then so does the rule that also picks an origin. -/
theorem regret_transfer (h0 : ∀ m, o m 0 = 0) (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    {F : Set (ℝ × ℝ)} (hF : Covers o F)
    (hI : ∀ n, Integrable (bestLoss F f (n := n)) (sampleLaw f n))
    (ha : Tendsto (fun n => (∫ X, lossAt f (anchor X) X - bestLoss F f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ X, selected o f X - bestLoss F f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  obtain ⟨L,hl,hu⟩ := curvature_for o hf hs D hv h0 hF
  rw [Metric.tendsto_nhds]
  intro ε he
  let η := min (1/8) (ε / (2*(7+8*L)))
  have hη : 0 < η := by unfold η; positivity
  have hη2 : η * (2*(7+8*L)) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 2*(7+8*L))).mp (min_le_right _ _)
  obtain ⟨Y,hy,hY⟩ := pathwise o h0 hF D hη (min_le_left _ _)
  filter_upwards [hY,hu,Anchored.small D hy hη,ha.eventually (gt_mem_nhds hη),
    selected_integrable o hf,anchor_integrable hf hs,selected_ge o hF f,hf.scale_facts domain 1]
    with n h1 h2 h3 h4 hi hj hr ⟨_,_,_,_,hg⟩
  obtain ⟨B,hb,hB,hw⟩ := h2
  rw [scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv] at hB h3
  have hA : Integrable (fun X => lossAt f (anchor X) X - bestLoss F f X) (sampleLaw f n) :=
    hj.sub (hI n)
  have hle : ∀ᵐ X ∂sampleLaw f n, selected o f X - bestLoss F f X ≤
      3*(lossAt f (anchor X) X - bestLoss F f X) + 8*η*B X + 4*Y ⟨n,X⟩ := by
    filter_upwards [h1,hw] with X hx hh
    exact hx _ hh
  have hi' := (hA.const_mul 3).add (hb.const_mul (8*η))
  have ht := integral_mono_ae (hi.sub (hI n)) (hi'.add (h3.1.const_mul 4)) hle
  erw [integral_add hi' (h3.1.const_mul 4), integral_add (hA.const_mul 3) (hb.const_mul (8*η)),
    integral_const_mul, integral_const_mul, integral_const_mul] at ht
  simp only [Pi.sub_apply] at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (integral_nonneg fun X => hr X) hg.le), div_lt_iff₀ hg]
  have h5 := (div_lt_iff₀ hg).mp h4
  apply ht.trans_lt
  linarith only [h5, h3.2, mul_le_mul_of_nonneg_left hB hη.le,
    mul_le_mul_of_nonneg_right hη2 hg.le, mul_pos he hg]

/-- With a logarithmic moment the same holds against hindsight over all widths and all origins. -/
theorem free_origins (h0 : ∀ m, o m 0 = 0) (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (hm : LogMoment f (1/4)) :
    Tendsto (fun n => (∫ X, selected o f X - bestLoss freeGrids f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) ∧
    Tendsto (fun n => (bestRisk freeGrids f n - ∫ X, selected o f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 1) := by
  have hG : freeGrids ∈ lineFamilies univ := Or.inl ⟨rfl, rfl⟩
  have hr := regret_transfer o h0 hf hs (F := freeGrids)
    (fun m hm _ => (show 0 < 1/(m:ℝ) by positivity)) (hf.integrable_best domain hG)
    (frozen_line_family_regret domain hf hs hG hm)
  refine ⟨hr, ?_⟩
  have ht := (hindsight_line univ domain f f' hf hs freeGrids hG (Or.inl hm)).sub hr
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [selected_integrable o hf] with n hi
  dsimp only [gain]
  rw [integral_sub hi (hf.integrable_best domain hG n)]
  ring

/-- **Any fixed finite number of origins.** Let f and f' be square integrable on ℝ, with the half-order
modulus (S) for f'. Fix origins o m 0 = 0, o m 1, …, o m q for the grids of width 1/m, m ≥ 1. The rule
that picks m and one of the q + 1 origins from the sample loses o(γ) against hindsight over all these
grids. Both gain γ, to first order, on the best grid fixed in advance, which may have any width and any
origin. No moment is needed. -/
theorem finite_origins (h0 : ∀ m, o m 0 = 0) (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    Tendsto (fun n => (∫ X, selected o f X - bestLoss (grids o) f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 0) ∧
    Tendsto (fun n => (bestRisk freeGrids f n - ∫ X, selected o f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 1) ∧
    Tendsto (fun n => (bestRisk freeGrids f n - ∫ X, bestLoss (grids o) f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 1) := by
  have hr := regret_transfer o h0 hf hs (grids_covers o) (best_integrable o hf) (anchor_regret o h0 hf hs)
  have hg := (frozen_line_family_gain domain hf hs (Or.inl ⟨rfl,rfl⟩)).add (anchor_regret o h0 hf hs)
  rw [add_zero] at hg
  have h3 : Tendsto (fun n => (bestRisk freeGrids f n - ∫ X, bestLoss (grids o) f X ∂sampleLaw f n) /
      lineScale f f' n) atTop (𝓝 1) := by
    refine hg.congr' ?_
    filter_upwards [anchor_integrable hf hs] with n hi
    rw [integral_sub hi (best_integrable o hf n)]
    unfold anchor
    ring
  refine ⟨hr, ?_, h3⟩
  have h2 := h3.sub hr
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [selected_integrable o hf] with n hi
  rw [integral_sub hi (best_integrable o hf n)]
  ring

/-- Hindsight over the family also gains γ, to first order, on the best grid of the family itself. -/
theorem family_gain (h0 : ∀ m, o m 0 = 0) (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    Tendsto (fun n => gain (grids o) f n / lineScale f f' n) atTop (𝓝 1) := by
  have hI : integerGrids ⊆ grids o := by
    rintro _ ⟨m,hm,rfl⟩
    simpa only [h0] using grids_covers o m hm 0
  have hu := (frozen_line_gain domain hf hs).add (anchor_regret o h0 hf hs)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (finite_origins o h0 hf hs).2.2 hu ?_ ?_
  · filter_upwards [hf.scale_facts domain 1] with n ⟨_,_,_,_,hp⟩
    have : Nonempty (grids o) := ⟨⟨_,grids_covers o 1 one_pos 0⟩⟩
    have h : bestRisk freeGrids f n ≤ bestRisk (grids o) f n :=
      le_ciInf fun g : grids o => bestRisk_le f n (grids_free o g.2)
    exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hp.le
  · filter_upwards [hf.scale_facts domain 1, anchor_integrable hf hs] with n ⟨_,_,_,_,hp⟩ hi
    have : Nonempty integerGrids := ⟨⟨_,1,one_pos,rfl⟩⟩
    have h : bestRisk (grids o) f n ≤ bestRisk integerGrids f n :=
      le_ciInf fun g : integerGrids => bestRisk_le f n (hI g.2)
    rw [← add_div, integral_sub hi (best_integrable o hf n)]
    unfold anchor gain
    exact div_le_div_of_nonneg_right (by linarith) hp.le

end OracleCount.RegularSecond.Aggregate.Origins
