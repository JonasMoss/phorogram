module

public import RegularSecond.Aggregate.PhaseLocalizationRate

/-! # Quantitative attainment of unrestricted eight-phase hindsight

The reference grid puts the infimum below the distant-grid threshold by
a positive margin. Thus the entire near-minimum set lies on the finite
menu, even before assuming half-smoothness of the derivative. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases
open LineSpline

variable {f f' v : ℝ → ℝ} {C : ℝ}

/-- The infimum over all positive integer counts and all eight phases is
attained, and the menu includes every grid within one gap scale of it. -/
def menuAttainment (f f' : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  (∃ m ∈ menu n, ∃ p : Fin 8, loss f (1/m) (edge m p) X = bestLoss eightGrids f X) ∧
  ∀ m : ℕ, 0 < m → ∀ p : Fin 8,
    loss f (1/m) (edge m p) X ≤ bestLoss eightGrids f X + LineGap.gapScale f' n →
    m ∈ menu n

theorem attainment_rate (hf : LineH1 univ f f') :
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ menuAttainment f f' X} ≤
      ENNReal.ofReal (2 * (n:ℝ)^(-(1/400):ℝ)) := by
  obtain ⟨ρ,hρ,B,hB,hfar⟩ :=
    hf.far_margin domain (𝒢 := freeGrids) (Or.inl ⟨rfl,rfl⟩) (by norm_num : (0:ℝ) < 1/2)
  have ha : 0 < slopeEnergy (LineSpline.pr f') := by
    rw [LineSpline.pr_energy]
    exact hf.slope_pos domain
  filter_upwards [hfar,reference_rate hf hρ,near_menu ha,Noise.menu_facts,
    (hf.count_tendsto domain).eventually_gt_atTop 0,eventually_gt_atTop 0,
    (tendsto_natCast_rpow (by norm_num : (0:ℝ) < 399/400)).eventually_ge_atTop B]
    with n hfar href hnear hmenu hM hn hB'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < log (n:ℝ) := by linarith [hmenu.1]
  have hpos : 0 < LineGap.gapScale f' n := by unfold LineGap.gapScale; positivity
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add href hfar).trans ?_))
  · intro X hX
    by_contra h
    simp only [mem_union,mem_ofPred_eq,not_or] at h
    have hmem (m : ℕ) (hm : 0 < m) (p : Fin 8)
        (hl : loss f (1/m) (edge m p) X ≤ bestLoss eightGrids f X + LineGap.gapScale f' n) :
        m ∈ menu n := by
      apply hnear
      rw [CloseTo,pr_count]
      by_contra! hout
      refine h.2 ⟨(1/m,edge m p),?_,?_,hl.trans_lt (lt_of_not_ge h.1)⟩
      · change 0 < 1/(m:ℝ); positivity
      · simp only [one_div_one_div]
        linarith only [hout]
    apply hX
    refine ⟨attain_near X hpos ?_,hmem⟩
    intro m hm p hl
    have hw := hmem m hm p hl
    exact Finset.mem_product.mpr ⟨Noise.mem_menuF.mpr ⟨hmenu.2 m hw,hw⟩,Finset.mem_univ _⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),two_mul]
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add le_rfl
    rw [div_le_iff₀ hn',← rpow_add_one hn'.ne']
    norm_num
    exact hB'

/-- Under (S) even the narrower paper window captures all the unrestricted
near-minimizers, simultaneously with attainment. -/
theorem window_attainment_rate (hf : LineH1 univ f f') (hs : HalfSmooth univ f') :
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ (menuAttainment f f' X ∧
      ∀ m : ℕ, 0 < m → ∀ p : Fin 8,
        loss f (1/m) (edge m p) X ≤ bestLoss eightGrids f X + LineGap.gapScale f' n →
        |(m:ℝ) - lineCount f' n| ≤ lineCount f' n ^ (3/4 + 1/100 : ℝ))} ≤
      ENNReal.ofReal (3 * (n:ℝ)^(-(1/400):ℝ)) := by
  obtain ⟨v,C,D,hv⟩ := exists_dens (Or.inl ⟨rfl,rfl⟩ : Pair univ univ) hf hs
  rw [Set.indicator_univ] at D
  filter_upwards [attainment_rate hf,
    localization_rate hf hs (by norm_num : (0:ℝ) < 1/100) (by norm_num),
    Origins.selected_ge edge eight_covers f,line_small D 1 one_pos,Noise.menu_facts,eventually_gt_atTop 0]
    with n ha hl hb hsc hm hn
  rw [one_mul,one_mul,pr_count,LineSpline.count_congr hv,
    scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv] at hsc
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hg : LineGap.gapScale f' n ≤ lineScale f f' n := by
    refine le_trans ?_ hsc
    exact div_le_div_of_nonneg_left (sqrt_nonneg _) hn'
      (le_mul_of_one_le_right hn'.le (Real.one_le_sqrt.2 (by linarith [hm.1])))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add ha hl).trans ?_))
  · intro X hx
    by_cases h : menuAttainment f f' X
    · right
      by_contra hno
      apply hx
      refine ⟨h,fun m hp p he => le_of_not_gt fun ho => hno ?_⟩
      exact ⟨m,h.2 m hp p he,p,he.trans (add_le_add (sub_nonneg.mp (hb X)) hg),ho⟩
    · exact .inl h
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (1/100:ℝ)/4 = 1/400 by norm_num]
    exact le_of_eq (by ring)

/-- Only two local score probabilities remain in the fine pilot bound.
The polynomial remainder is uniform in the fine tolerance. -/
theorem pilotTail_local (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
    (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f') :
    ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      pilotTail f n t ≤ (n:ℝ)^(-α) +
        (sampleLaw f n).real {X | ¬ windowError f v (fun _ => True) (1/100 * lineScale f v n) X} +
        (sampleLaw f n).real {X | ¬ windowError f v (fun m => ¬ exceptional v C n m) t X} := by
  have ha : PolyLikely f fun _ X => menuAttainment f f' X := by
    refine ⟨_,half_pos (by norm_num : (0:ℝ) < 1/400),?_⟩
    filter_upwards [attainment_rate hf,LineH1.absorb_power 2 (by norm_num : (0:ℝ) < 1/400)]
      with n h h'
    exact h.trans (ENNReal.ofReal_le_ofReal h')
  obtain ⟨α,hα,h⟩ := ha.and (local_comparison hf hs D hv)
  refine ⟨α,hα,?_⟩
  filter_upwards [h] with n hn t
  have := D.weak.isProbability_sample n
  have hu := ENNReal.toReal_le_of_le_ofReal (by positivity) hn
  unfold pilotTail
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hu le_rfl)) le_rfl))
  intro X hx
  by_contra hno
  simp only [mem_union,mem_ofPred_eq,not_or,not_not] at hno
  exact hx (hno.1.1.2 hno.1.1.1.1 hno.1.2 t hno.2)

end OracleCount.RegularSecond.Aggregate.Phases
