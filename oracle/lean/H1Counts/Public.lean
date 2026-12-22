module

public import H1Counts.Counts
public import Count.FreeRange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Densities in H¹[0,1], and the passage to a function on the whole line.

H¹[0,1] is the space of absolutely continuous f on [0,1] with ∫₀¹ f'² < ∞
(the continuous representative). `h1_iff` states the equivalent form
f(x) = f(0) + ∫₀ˣ g with g square integrable. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {f f' g : ℝ → ℝ} {n : ℕ}

/-- A probability density on [0,1] that belongs to H¹[0,1]. Zeros are allowed.
Values of f outside [0,1] play no role. -/
structure H1Density (f : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval f 0 1
  sq : IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : (∫ x in (0:ℝ)..1, f x) = 1

/-- The two usual descriptions of H¹[0,1] agree. -/
theorem h1_iff : (AbsolutelyContinuousOnInterval f 0 1 ∧
      IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1) ↔
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 1 ∧
      IntervalIntegrable (fun x => g x ^ 2) volume 0 1 ∧
      ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, g t := by
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨deriv f, h.intervalIntegrable_deriv, hs, fun x hx => ?_⟩
    have h1 := (h.mono (c := 0) (d := x) (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)).integral_deriv_eq_sub
    linarith
  · rintro ⟨g, hg, hs, h⟩
    have h1 : AbsolutelyContinuousOnInterval (fun x => f 0 + ∫ t in (0:ℝ)..x, g t) 0 1 :=
      ((LipschitzWith.const (f 0)).lipschitzOnWith (s := uIcc (0:ℝ) 1)
        |>.absolutelyContinuousOnInterval).add
        (hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
    refine ⟨h1.congr fun x hx => (h x (by rwa [uIcc_of_le zero_le_one] at hx)).symm, ?_⟩
    refine hs.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have h2 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hg.ae_hasDerivAt_integral, h2] with x hx hx1 hx'
    rw [uIoc_of_le zero_le_one] at hx'
    have h3 := (hx (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx') 0 (by simp)).const_add (f 0)
    have h4 : f =ᶠ[𝓝 x] fun y => f 0 + ∫ t in (0:ℝ)..y, g t := by
      filter_upwards [Ioo_mem_nhds hx'.1 (hx'.2.lt_of_ne hx1)] with y hy
      exact h y (Ioo_subset_Icc_self hy)
    rw [h4.deriv_eq, h3.deriv]

/-! ### Extension to the line -/

/-- Constant extension beyond [0,1]. -/
def ext (f : ℝ → ℝ) (x : ℝ) : ℝ := f (max 0 (min x 1))

theorem ext_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ext f x = f x := by
  rw [ext, min_eq_left hx.2, max_eq_right hx.1]

theorem clip_mem (x : ℝ) : max 0 (min x 1) ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem H1Density.dens (h : H1Density f) :
    Dens (ext f) ((Ioc (0:ℝ) 1).indicator (deriv f)) := by
  have hint (φ : ℝ → ℝ) (hφ : IntervalIntegrable φ volume 0 1) (a b : ℝ) :
      IntervalIntegrable ((Ioc (0:ℝ) 1).indicator φ) volume a b := by
    have : Integrable ((Ioc (0:ℝ) 1).indicator φ) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hφ).integrable_indicator
        measurableSet_Ioc
    exact this.intervalIntegrable
  have hg := hint _ h.ac.intervalIntegrable_deriv
  have key (x : ℝ) : ext f x - f 0 = ∫ t in (0:ℝ)..x, (Ioc (0:ℝ) 1).indicator (deriv f) t := by
    have hin (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
        f y - f 0 = ∫ t in (0:ℝ)..y, (Ioc (0:ℝ) 1).indicator (deriv f) t := by
      rw [← (h.ac.mono (c := 0) (d := y) (by
        rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right hy.2)).integral_deriv_eq_sub]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hy.1] at ht
      rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.trans hy.2⟩)]
    rcases le_total x 0 with hx | hx
    · rw [ext, min_eq_left (hx.trans zero_le_one), max_eq_left hx, sub_self]
      symm
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))
        (Eventually.of_forall fun t ht => ?_), intervalIntegral.integral_zero]
      rw [uIoc_of_ge hx] at ht
      exact indicator_of_notMem (fun h' : t ∈ Ioc (0:ℝ) 1 => ht.2.not_gt h'.1) _
    · rcases le_total x 1 with h1 | h1
      · rw [ext_eq ⟨hx, h1⟩]; exact hin x ⟨hx, h1⟩
      · rw [ext, min_eq_right h1, max_eq_right zero_le_one, hin 1 ⟨zero_le_one, le_rfl⟩,
          ← intervalIntegral.integral_add_adjacent_intervals (hg 0 1) (hg 1 x),
          intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (a := 1) (b := x)
            (Eventually.of_forall fun t ht => ?_), intervalIntegral.integral_zero, add_zero]
        rw [uIoc_of_le h1] at ht
        exact indicator_of_notMem (fun h' : t ∈ Ioc (0:ℝ) 1 => h'.2.not_gt ht.1) _
  refine ⟨?_, fun x => h.nonneg _ (clip_mem x), hg, fun a b => ?_, fun a b => ?_, ?_⟩
  · have hc := h.ac.continuousOn
    rw [uIcc_of_le zero_le_one] at hc
    exact hc.comp_continuous (by fun_prop) clip_mem
  · refine (hint _ h.sq a b).congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [hx]
  · rw [← intervalIntegral.integral_interval_sub_left (hg 0 b) (hg 0 a), ← key, ← key]; ring
  · refine Eq.trans ?_ h.mass
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact ext_eq hx

theorem densLaw_congr (h : ∀ x ∈ Icc (0:ℝ) 1, f x = f' x) : densLaw f = densLaw f' := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [h x (Ioc_subset_Icc_self hx)]

theorem oracleCounts_congr (h : ∀ x ∈ Icc (0:ℝ) 1, f x = f' x) (X : Fin n → ℝ) :
    oracleCounts f X = oracleCounts f' X := by
  have hl (B : Bins) : histLoss f X B = histLoss f' X B := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [h x hx]
  simp only [oracleCounts, hl]

theorem counts_congr (h : ∀ x ∈ Icc (0:ℝ) 1, f x = f' x) :
    loCount (n := n) f = loCount f' ∧ hiCount (n := n) f = hiCount f' := by
  have hs (X : Fin n → ℝ) : countSet f X = countSet f' X := by
    ext k; rw [mem_countSet, mem_countSet, oracleCounts_congr h]
  exact ⟨funext fun X => congrArg countMin (hs X), funext fun X => congrArg countMax (hs X)⟩

theorem H1Density.law_ext (_ : H1Density f) : densLaw (ext f) = densLaw f :=
  densLaw_congr fun _ hx => ext_eq hx

theorem counts_ext : loCount (n := n) (ext f) = loCount f ∧ hiCount (n := n) (ext f) = hiCount f :=
  counts_congr fun _ hx => ext_eq hx

theorem H1Density.prob (h : H1Density f) : IsProbabilityMeasure (densLaw f) := by
  rw [← h.law_ext]; exact h.dens.prob

theorem H1Density.counts_measurable (h : H1Density f) (n : ℕ) :
    Measurable (loCount (n := n) f) ∧ Measurable (hiCount (n := n) f) := by
  rw [← counts_ext.1, ← counts_ext.2]; exact OracleCount.counts_measurable h.dens.cont n

theorem H1Density.counts_integrable (h : H1Density f) (n : ℕ) :
    Integrable (loCount f) (iidLaw (densLaw f) n) ∧
      Integrable (hiCount f) (iidLaw (densLaw f) n) := by
  rw [← counts_ext.1, ← counts_ext.2, ← h.law_ext]; exact h.dens.counts_integrable n

/-! ### Agreement with the linear density -/

theorem linear_law : densLaw density = linearLaw := rfl

theorem density_h1 : H1Density density := by
  have hd (x : ℝ) : HasDerivAt density 1 x := (hasDerivAt_id' x).const_add _
  have hd' : deriv density = fun _ => 1 := funext fun x => (hd x).deriv
  refine ⟨?_, ?_, fun x hx => ?_, ?_⟩
  · have hl : LipschitzWith 1 density := LipschitzWith.of_dist_le_mul fun x y => by
      simp [density, Real.dist_eq]
    exact hl.lipschitzOnWith.absolutelyContinuousOnInterval
  · rw [hd']; exact intervalIntegrable_const
  · unfold density; linarith [hx.1]
  · rw [integral_density]; norm_num [cdf]

theorem limitCounts_eq (X : Fin n → ℝ) : limitCounts X = countSet density X := by
  have hc : Continuous density := by unfold density; fun_prop
  have hl : freeLoss X = infLoss density X := rfl
  ext k
  rw [mem_countSet, mem_oracleCounts_iff hc, mem_limitCounts]
  constructor
  · intro h j
    obtain ⟨i, h1, h2⟩ := mem_nearCounts_grid.mp (h (1/((j:ℝ)+1)) (by positivity))
    exact ⟨i, h1, h2⟩
  · intro h τ hτ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hτ
    obtain ⟨i, h1, h2⟩ := h j
    refine mem_nearCounts_grid.mpr ⟨i, ?_, h2⟩
    have h1' : totalLoss X i.2.val < freeLoss X + 1/((j:ℝ)+1) := h1
    linarith

/-- For f = 1/2 + x the counts are the ones of the existing development. -/
theorem linear_counts : loCount (n := n) density = freeMinCount ∧
    hiCount (n := n) density = freeMaxCount :=
  ⟨funext fun X => congrArg countMin (limitCounts_eq X).symm,
    funext fun X => congrArg countMax (limitCounts_eq X).symm⟩

end OracleCount
