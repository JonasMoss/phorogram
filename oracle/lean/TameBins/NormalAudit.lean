module

public import TameBins.NormalCriticalNamed
public import TameBins.TameShape
import Mathlib.Tactic

/-!
# What the normal limit says

Checks of the statement `NormalLimit`:

* `normalLimit_tame`: it holds for every density that is definable in an o-minimal structure.
* `masses`: the flat intervals and the rest have the total probability 1.
* `var_least`: the variance of the least count, divided by `n`, converges to `v · slopeMass f`.
* `same_height`: neighbouring bins of the same height count as two bins. So `greatest` is the greatest
  number of occupied bins of a best partition, not the greatest number of different heights.
* `fejer_not_shape`: a density with infinitely many zeros is not in the class.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
open FreeCuts (Knot below upto loss)
@[expose] public section
namespace TameBins


/-- **The normal limit for definable densities.** One `v` serves all o-minimal structures on the
real field and all densities that are definable in one of them. Without flat intervals both limits
are `N(0, v)`. -/
theorem normalLimit_tame.{u, w} : ∃ v : ℝ≥0, 0 < v ∧
    ∀ (L : FirstOrder.Language.{u, w}) [L.Structure ℝ], OMinimal L →
      ∀ f D, DefinableFun L f → Density f → IsDomain f D → HasNormalLimit v f D ∧
        (Flats f (fun k : Fin 0 => k.elim0) → ClassicLimit v f D) := by
  obtain ⟨v, hv, h⟩ := normalLimit
  refine ⟨v, hv, fun L _ hL f D hd hf hD => ?_⟩
  have hs := tame_shape L hL f hd hf
  have h1 : HasNormalLimit v f D := h f D hs hD
  exact ⟨h1, h1.classic hs⟩

/-- Infinitely many zeros: not in the class -/
theorem fejer_not_shape : ¬ Shape fun x : ℝ => (1 - Real.cos x) / (Real.pi * x ^ 2) := by
  intro hf
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨b, hb⟩ := Z.bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt (max b 1)
  have hk1 : (1 : ℝ) < k := (le_max_right _ _).trans_lt hk
  have hkb : b < k := (le_max_left _ _).trans_lt hk
  have hp := Real.pi_gt_three
  have h1 : b < k * (2 * Real.pi) := by nlinarith
  have m1 : (k * (2 * Real.pi)) ∈ Ioo b (k * (2 * Real.pi) + 4) := ⟨h1, by linarith⟩
  have m2 : (k * (2 * Real.pi) + Real.pi) ∈ Ioo b (k * (2 * Real.pi) + 4) :=
    ⟨by linarith, by linarith [Real.pi_lt_d2]⟩
  have z1 : Real.cos (k * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi k
  have z2 : Real.cos (k * (2 * Real.pi) + Real.pi) = -1 := by rw [Real.cos_add_pi, z1]
  have h0 : 0 < k * (2 * Real.pi) + Real.pi := by positivity
  rcases hZ b (k * (2 * Real.pi) + 4) (h1.trans (by linarith))
    (fun z hz hz' => (hb hz).not_gt hz'.1) with h | ⟨c, hc, h⟩ | h
  · have := h _ m2
    rw [z2] at this
    have : 0 < (1 - -1) / (Real.pi * (k * (2 * Real.pi) + Real.pi) ^ 2) := by positivity
    linarith
  · have := h _ m1
    simp only [z1, sub_self, zero_div] at this
    linarith
  · have := h.pos _ m1
    simp only [z1, sub_self, zero_div] at this
    exact lt_irrefl _ this

/-- Bins of the same height are counted one by one -/
theorem same_height : let X : Fin 2 → ℝ := ![1/4, 3/4]
    let s : List Knot := [(0, 0), (1, 2)]
    let s' : List Knot := [(0, 0), (1/2, 1), (1, 2)]
    IsHist (Icc 0 1) X s ∧ IsHist (Icc 0 1) X s' ∧ loss (uniformOn 0 1) 2 s = loss (uniformOn 0 1) 2 s' ∧
    (contents s).length = 1 ∧ (contents s').length = 2 := by
  intro X s s'
  have c0 : below X 0 = 0 ∧ upto X 0 = 0 := by
    constructor <;> simp [below, upto, X, Fin.forall_fin_two] <;> norm_num
  have c1 : below X 1 = 2 ∧ upto X 1 = 2 := by
    constructor <;> simp only [below, upto, X] <;>
      rw [Finset.filter_true_of_mem (by simp [Fin.forall_fin_two]; norm_num)] <;> simp
  have c2 : below X (1/2) = 1 ∧ upto X (1/2) = 1 := by
    constructor <;> simp [below, upto, X, Finset.filter, Fin.univ_succ] <;> norm_num
  have u (a b : ℝ) (h0 : 0 ≤ a) (h : a ≤ b) (h1 : b ≤ 1) : ∫ x in a..b, uniformOn 0 1 x = b - a := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun x hx => ?_]
    · simp
    · rw [uIcc_of_le h] at hx
      rw [uniformOn, indicator_of_mem (show x ∈ Icc (0:ℝ) 1 from ⟨h0.trans hx.1, hx.2.trans h1⟩)]; norm_num
  refine ⟨⟨by simp [s], ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp [s], ?_⟩,
    ⟨by simp [s']; norm_num, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, by simp [s']; norm_num, ?_⟩, ?_, by simp [s, contents],
    by simp [s', contents]⟩
  · simp [s, c0, c1]
  · simp only [s', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, c0, c1, c2]; simp
  · simp only [s, s', loss, FreeCuts.binLoss, FreeCuts.height]
    rw [u 0 1 (by norm_num) (by norm_num) (by norm_num), u 0 (1/2) (by norm_num) (by norm_num) (by norm_num),
      u (1/2) 1 (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- The masses add up to one -/
theorem masses {f : ℝ → ℝ} (hf : Shape f) {K : ℕ} {J : Fin K → Set ℝ} (hJ : Flats f J) :
    slopeMass f + ∑ k, (law f).real (J k) = 1 := by
  have := hf.density.prob
  have hac : law f ≪ volume := withDensity_absolutelyContinuous _ _
  have hdis : Pairwise fun i j => Disjoint (J i) (J j) := by
    intro i j hij
    by_contra h
    rw [Set.not_disjoint_iff_nonempty_inter] at h
    have hu := (hJ.flat i).union (hJ.flat j) h
    obtain ⟨k, hk, -⟩ := hJ.all _ hu
    have e1 := (hJ.all _ (hJ.flat i)).unique subset_rfl (subset_union_left.trans hk)
    have e2 := (hJ.all _ (hJ.flat j)).unique subset_rfl (subset_union_right.trans hk)
    exact hij (e1.trans e2.symm)
  have hmJ : MeasurableSet (⋃ k, J k) := .iUnion fun k => (hJ.flat k).isOpen.measurableSet
  have e : (law f).real (⋃ k, J k) = ∑ k, (law f).real (J k) :=
    measureReal_iUnion_fintype hdis fun k => (hJ.flat k).isOpen.measurableSet
  rw [← e, slopeMass]
  have key : ∀ᵐ x ∂law f, (deriv f x ≠ 0 ↔ x ∉ ⋃ k, J k) := by
    obtain ⟨Z, hZ⟩ := hf.pieces
    have hfin : (⋃ k, {x ∈ J k | f x ≠ (hJ.flat k).const.choose}).Finite :=
      finite_iUnion fun k => (hJ.flat k).const.choose_spec.2
    have h1 : ∀ᵐ x ∂law f, x ∉ (Z : Set ℝ) := hac.ae_le (measure_eq_zero_iff_ae_notMem.1 (Z.finite_toSet.measure_zero _))
    have h2 : ∀ᵐ x ∂law f, x ∉ (⋃ k, {x ∈ J k | f x ≠ (hJ.flat k).const.choose}) :=
      hac.ae_le (measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero _))
    have h3 : ∀ᵐ x ∂law f, f x ≠ 0 := by
      rw [law, ae_withDensity_iff hf.density.meas.ennreal_ofReal]
      exact .of_forall fun x h hx => h (by simp [hx])
    filter_upwards [h1, h2, h3] with x a b c
    constructor
    · intro hd hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      refine hd (((hasDerivAt_const x (hJ.flat k).const.choose).congr_of_eventuallyEq ?_).deriv)
      filter_upwards [(hJ.flat k).isOpen.mem_nhds hk, hfin.isClosed.isOpen_compl.mem_nhds b] with y p q
      by_contra r
      exact q (mem_iUnion.2 ⟨k, p, r⟩)
    · intro hx
      obtain ⟨α, β, hab, h'⟩ := mem_nhds_iff_exists_Ioo_subset.1 (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds a)
      rcases hZ α β (hab.1.trans hab.2) (fun y hy hy' => h' hy' hy) with h | ⟨d, hd, h⟩ | h
      · exact (c (h x hab)).elim
      · obtain ⟨k, hk, -⟩ := hJ.all _ (isFlat_Ioo (hab.1.trans hab.2) hd h)
        exact (hx (mem_iUnion.2 ⟨k, hk hab⟩)).elim
      · exact h.slope x hab
  have e2 : (law f).real {x | deriv f x ≠ 0} = (law f).real (⋃ k, J k)ᶜ := by
    refine measureReal_congr ?_
    filter_upwards [key] with x hx using hx
  rw [e2, probReal_compl_eq_one_sub hmJ]; ring

/-- The variance -/
theorem var_least : ∃ v : ℝ≥0, 0 < v ∧ ∀ f D, Shape f → IsDomain f D → Tendsto (fun n : ℕ =>
    (∫ X, ((least f D X : ℝ) - ∫ Y, (least f D Y : ℝ) ∂samples f n) ^ 2 ∂samples f n) / n) atTop
      (𝓝 (v * slopeMass f)) := by
  obtain ⟨v, hv, h⟩ := normalLimit
  refine ⟨v, hv, fun f D hf hD => ?_⟩
  obtain ⟨K, J, hJ⟩ := exists_flats hf
  have h1 := (h f D hf hD K J hJ).1.2 (fun z => z ^ 2) (by fun_prop) ⟨1, fun z => by
    rw [abs_of_nonneg (sq_nonneg z), Real.norm_eq_abs, sq_abs]; linarith⟩
  have key (v : ℝ≥0) : ∫ z, z ^ 2 ∂gaussianReal 0 v = v := by
    have h1 := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (by fun_prop)] at h1
    simpa using h1
  rw [key] at h1
  have h0 : 0 ≤ slopeMass f := measureReal_nonneg
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ h0] at h1
  refine h1.congr fun n => ?_
  simp only [centred, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [integral_div]

end TameBins
