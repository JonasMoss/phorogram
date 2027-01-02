module
public import HistogramAIC.ClusterScale
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-! Bias of the exceptional-cluster optimisation. See
oracle/notes/fit-then-count.md, section 6, "Why the bias derivative exists".

Fix the prices, rewards and direction of the vector of locations, including
the two forced endpoints. A design specifies the used marks and the integer
subdivision counts. Its price P includes discounts. Its bias at unit radius
is B. The scalar v is the cube of the radius. Only the conditional law of v
needs to give zero mass to singletons. Rewards may have atoms.

This module treats the optimisation on a ray. Passing from the sample to
the marked Poisson process and the tile decomposition are separate steps. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Clusters.Exceptional

variable {ι : Type*}

/-- Several sample tuples can share an anchor. A single realising tuple
works at every price. Its cut price is the minimum of the two ordinary
options and all the exceptional options at that location. -/
theorem best_mark (I : Finset ι) (hI : I.Nonempty) (g : ι → ℝ) :
    ∃ i ∈ I, (∀ j ∈ I, g j ≤ g i) ∧ ∀ s p z : ℝ,
      z ≤ base s p - bonus s p (g i) ↔
      z ≤ p ∧ z ≤ 2*p-s^2 ∧ ∀ j ∈ I, z ≤ 2*p-g j := by
  obtain ⟨i,hi,hmax⟩ := I.exists_max_image g hI
  refine ⟨i,hi,hmax,?_⟩
  intro s p z
  rw [price_eq, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨hp,hs,hg⟩
    exact ⟨hp,hs,fun j hj => by linarith [hmax j hj]⟩
  · rintro ⟨hp,hs,hg⟩
    exact ⟨hp,hs,hg i hi⟩

/-- Bias after equal subdivision of the selected stretches. -/
def stretchBias (a : ℝ) (I : Finset ι) (x y : ι → ℝ) (l : ι → ℕ) : ℝ :=
  ∑ i ∈ I, a * (y i - x i)^3 / (l i : ℝ)^2

theorem stretchBias_nonneg {a : ℝ} (ha : 0 ≤ a) (I : Finset ι) (x y : ι → ℝ)
    (l : ι → ℕ) (hxy : ∀ i ∈ I, x i ≤ y i) : 0 ≤ stretchBias a I x y l := by
  unfold stretchBias
  apply Finset.sum_nonneg
  intro i hi
  have h := sub_nonneg.mpr (hxy i hi)
  positivity

/-- Both endpoints of every stretch participate in the dilation. -/
theorem stretchBias_scale (a r : ℝ) (I : Finset ι) (x y : ι → ℝ) (l : ι → ℕ) :
    stretchBias a I (fun i => r * x i) (fun i => r * y i) l = r^3 * stretchBias a I x y l := by
  unfold stretchBias
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- Bounded discounts and a positive price per interval reduce any bounded
price search to finitely many designs. -/
theorem finite_prices (N : ι → ℕ) (discount : ι → ℝ)
    (hN : ∀ k, {i | N i ≤ k}.Finite) {τ G : ℝ} (ht : 0 < τ)
    (hg : ∀ i, discount i ≤ G) (C : ℝ) :
    {i | τ * (N i : ℝ) - discount i ≤ C}.Finite := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((C+G)/τ)
  apply (hN k).subset
  intro i hi
  change τ * (N i : ℝ) - discount i ≤ C at hi
  change N i ≤ k
  have h : (N i : ℝ) ≤ (k : ℝ) := by
    apply le_of_mul_le_mul_left _ ht
    linarith [(div_lt_iff₀ ht).mp hk, hg i]
  exact_mod_cast h

/-- Affine in the tilt q, with v times the unit bias as slope. -/
def cost (P B : ι → ℝ) (v : ℝ) (i : ι) (q : ℝ) : ℝ :=
  P i + v * B i + q * (v * B i)

def value (P B : ι → ℝ) (v q : ℝ) : ℝ := ⨅ i, cost P B v i q

variable {P B : ι → ℝ} {v q : ℝ}

theorem price_le (hB : ∀ i, 0 ≤ B i) (hv : 0 ≤ v) (hq : -1 ≤ q) (i : ι) :
    P i ≤ cost P B v i q := by
  unfold cost
  linarith [mul_nonneg (show 0 ≤ 1+q by linarith) (mul_nonneg hv (hB i))]

theorem exists_min (hP : ∀ C, {i | P i ≤ C}.Finite)
    (hB : ∀ i, 0 ≤ B i) (hv : 0 ≤ v) (hq : -1 ≤ q) (a : ι) :
    ∃ b, ∀ i, cost P B v b q ≤ cost P B v i q := by
  let I := {i | P i ≤ cost P B v a q}
  have ha : a ∈ I := price_le (P := P) hB hv hq a
  obtain ⟨b, _, hb⟩ := Set.exists_min_image I (fun i => cost P B v i q)
    (hP _) ⟨a, ha⟩
  refine ⟨b, fun i => ?_⟩
  by_cases hi : P i ≤ cost P B v a q
  · exact hb i hi
  · exact (hb a ha).trans ((le_of_not_ge hi).trans (price_le hB hv hq i))

theorem value_eq {a : ι} (h : ∀ i, cost P B v a q ≤ cost P B v i q) :
    value P B v q = cost P B v a q := by
  have hl : IsLeast (Set.range (fun i => cost P B v i q)) (cost P B v a q) := by
    refine ⟨⟨a, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hl.csInf_eq

/-- One possible crossing per pair of different unit biases. Countability
suffices even before restricting to the finite set of competitive designs. -/
theorem ae_same_bias [Countable ι] (P B : ι → ℝ) (μ : Measure ℝ)
    [NullSingletonClass μ] :
    ∀ᵐ v ∂μ, ∀ i j, cost P B v i 0 = cost P B v j 0 → v * B i = v * B j := by
  let crossing := fun ij : ι × ι => (P ij.2 - P ij.1) / (B ij.1 - B ij.2)
  filter_upwards [(Set.countable_range crossing).ae_notMem μ] with v hv
  intro i j he
  by_cases h : B i = B j
  · rw [h]
  exfalso
  apply hv
  refine ⟨(i,j), ?_⟩
  change (P j - P i) / (B i - B j) = v
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  unfold cost at he
  linarith

/-- At a scale without unequal-slope ties, every minimiser at zero stays
optimal in a neighbourhood of zero. No uniqueness of the design is needed. -/
theorem locally_affine (hP : ∀ C, {i | P i ≤ C}.Finite)
    (hB : ∀ i, 0 ≤ B i) (hv : 0 ≤ v)
    (hs : ∀ i j, cost P B v i 0 = cost P B v j 0 → v * B i = v * B j)
    {a : ι} (ha : ∀ i, cost P B v a 0 ≤ cost P B v i 0) :
    value P B v =ᶠ[𝓝 0] cost P B v a := by
  let C := cost P B v a 0 + 1
  have hc (i : ι) : ContinuousAt (cost P B v i) 0 := by unfold cost; fun_prop
  have htrial : ∀ᶠ q in 𝓝 (0:ℝ), cost P B v a q < C :=
    (hc a).eventually_lt (show ContinuousAt (fun _ : ℝ => C) 0 from continuousAt_const)
      (by dsimp [C]; linarith)
  have hnear : ∀ᶠ q in 𝓝 (0:ℝ), ∀ i ∈ {i | P i ≤ C}, cost P B v a q ≤ cost P B v i q := by
    apply (eventually_all_finite (hP C)).mpr
    intro i _
    rcases (ha i).eq_or_lt with he | hl
    · have hb := hs a i he
      filter_upwards with q
      unfold cost at he ⊢
      rw [hb] at he ⊢
      linarith
    · filter_upwards [(hc a).eventually_lt (hc i) hl] with q hq
      exact hq.le
  have hq : ∀ᶠ q in 𝓝 (0:ℝ), -1 < q := Ioi_mem_nhds (by norm_num : (-1:ℝ) < 0)
  filter_upwards [hnear, htrial, hq] with q h hC hq'
  apply value_eq
  intro i
  by_cases hi : P i ≤ C
  · exact h i hi
  · exact hC.le.trans ((le_of_not_ge hi).trans (price_le hB hv hq'.le i))

theorem ae_bias_derivative [Countable ι] (μ : Measure ℝ) [NullSingletonClass μ]
    (hP : ∀ C, {i | P i ≤ C}.Finite) (hB : ∀ i, 0 ≤ B i)
    (hv : ∀ᵐ v ∂μ, 0 ≤ v) :
    ∀ᵐ v ∂μ, ∀ a, (∀ i, cost P B v a 0 ≤ cost P B v i 0) →
      HasDerivAt (value P B v) (v * B a) 0 := by
  filter_upwards [ae_same_bias P B μ, hv] with v hs hv'
  intro a ha
  have hd : HasDerivAt (cost P B v a) (v * B a) 0 :=
    (hasDerivAt_mul_const (x := (0:ℝ)) (v * B a)).const_add (P a + v * B a)
  exact hd.congr_of_eventuallyEq (locally_affine hP hB hv' hs ha)

/-- Use a single trial a at positive tilt and a common lower bound -G
on prices. This gives an integrable bound even with infinitely many
subdivision counts. -/
def cap (P B : ι → ℝ) (a : ι) (G v : ℝ) : ℝ := |P a| + 2 * (v * B a) + G

variable {G : ℝ}

theorem trial_le (hB : ∀ i, 0 ≤ B i) (hv : 0 ≤ v) (a : ι)
    (hq : q ≤ 1/2) : cost P B v a q ≤ cap P B a G v - G := by
  have h := mul_nonneg hv (hB a)
  unfold cost cap
  linarith [le_abs_self (P a), mul_le_mul_of_nonneg_right hq h]

theorem bias_le (hB : ∀ i, 0 ≤ B i) (hv : 0 ≤ v) (hg : ∀ i, -G ≤ P i)
    (a : ι) (hq : q ∈ Set.Icc (-(1/2:ℝ)) (1/2)) {b : ι}
    (hb : ∀ i, cost P B v b q ≤ cost P B v i q) :
    v * B b ≤ 2 * cap P B a G v := by
  have hu := (hb a).trans (trial_le (P := P) (G := G) hB hv a hq.2)
  have hl := mul_le_mul_of_nonneg_right hq.1 (mul_nonneg hv (hB b))
  unfold cost at hu
  linarith [hg b]

theorem value_sub_le (hP : ∀ C, {i | P i ≤ C}.Finite) (hB : ∀ i, 0 ≤ B i)
    (hv : 0 ≤ v) (hg : ∀ i, -G ≤ P i) (a : ι)
    {x y : ℝ} (hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (hy : y ∈ Set.Icc (-(1/2:ℝ)) (1/2)) :
    value P B v x - value P B v y ≤ 2 * cap P B a G v * |x-y| := by
  obtain ⟨i, hi⟩ := exists_min hP hB hv (show -1 ≤ y by linarith [hy.1]) a
  obtain ⟨j, hj⟩ := exists_min hP hB hv (show -1 ≤ x by linarith [hx.1]) a
  rw [value_eq hi, value_eq hj]
  calc
    _ ≤ cost P B v i x - cost P B v i y := by linarith [hj i]
    _ = (x-y) * (v * B i) := by unfold cost; ring
    _ ≤ |x-y| * (2 * cap P B a G v) :=
      mul_le_mul (le_abs_self _) (bias_le hB hv hg a hy hi)
        (mul_nonneg hv (hB i)) (abs_nonneg _)
    _ = _ := mul_comm _ _

theorem value_lipschitz (hP : ∀ C, {i | P i ≤ C}.Finite) (hB : ∀ i, 0 ≤ B i)
    (hv : 0 ≤ v) (hg : ∀ i, -G ≤ P i) (a : ι) :
    LipschitzOnWith (Real.nnabs (2 * cap P B a G v)) (value P B v)
      (Set.Icc (-(1/2:ℝ)) (1/2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs]
  have hxy := value_sub_le hP hB hv hg a hx hy
  have hyx := value_sub_le hP hB hv hg a hy hx
  rw [abs_sub_comm y x] at hyx
  have hu := mul_le_mul_of_nonneg_right (le_abs_self (2 * cap P B a G v)) (abs_nonneg (x-y))
  exact abs_le.mpr ⟨by linarith, hxy.trans hu⟩

theorem measurable_value [Countable ι] (P B : ι → ℝ) (q : ℝ) :
    Measurable (fun v => value P B v q) := by
  unfold value
  apply Measurable.iInf (f := fun i v => cost P B v i q)
  intro i
  unfold cost
  fun_prop

/-- After fixing the direction, prices and rewards, differentiate the
expected minimum itself. The law of the cubed radius may be any finite
measure on the nonnegative half-line with finite first moment and no atoms.
No measurable tie-breaking rule is required. -/
theorem mean_derivative [Countable ι] (μ : Measure ℝ) [NullSingletonClass μ]
    [IsFiniteMeasure μ] (hP : ∀ C, {i | P i ≤ C}.Finite) (hB : ∀ i, 0 ≤ B i)
    (hG : 0 ≤ G) (hg : ∀ i, -G ≤ P i) (a : ι)
    (hv : ∀ᵐ v ∂μ, 0 ≤ v) (hint : Integrable (fun v : ℝ => v) μ) :
    Integrable (fun v => deriv (value P B v) 0) μ ∧
    HasDerivAt (fun q => ∫ v, value P B v q ∂μ)
      (∫ v, deriv (value P B v) 0 ∂μ) 0 := by
  have hd : ∀ᵐ v ∂μ, HasDerivAt (value P B v) (deriv (value P B v) 0) 0 := by
    filter_upwards [ae_bias_derivative μ hP hB hv, hv] with v hs hv'
    obtain ⟨b, hb⟩ := exists_min hP hB hv' (show (-1:ℝ) ≤ 0 by norm_num) a
    have h := hs b hb
    rw [h.deriv]
    exact h
  have hm (q : ℝ) : Measurable (fun v => value P B v q) := measurable_value P B q
  have hdm : AEStronglyMeasurable (fun v => deriv (value P B v) 0) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ))
      (f := fun q v => slope (value P B v) 0 q) ?_ ?_
    · intro q
      simp only [slope_def_field]
      exact (((hm q).sub (hm 0)).div_const (q-0)).aestronglyMeasurable
    · exact hd.mono fun v h => h.tendsto_slope
  have hcap : Integrable (cap P B a G) μ := by
    exact ((integrable_const |P a|).add ((hint.mul_const (B a)).const_mul 2)).add
      (integrable_const G)
  have hzero : Integrable (fun v => value P B v 0) μ := by
    apply hcap.mono' (hm 0).aestronglyMeasurable
    filter_upwards [hv] with v hv'
    obtain ⟨b,hb⟩ := exists_min hP hB hv' (show (-1:ℝ) ≤ 0 by norm_num) a
    rw [Real.norm_eq_abs, value_eq hb]
    have hu := (hb a).trans (trial_le (P := P) (G := G) (q := 0) hB hv' a (by norm_num))
    have hl : -G ≤ cost P B v b 0 :=
      (hg b).trans (price_le (P := P) (q := 0) hB hv' (by norm_num) b)
    have hc : G ≤ cap P B a G v := by
      unfold cap
      linarith [abs_nonneg (P a), mul_nonneg hv' (hB a)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun q v => value P B v q) (F' := fun v => deriv (value P B v) 0)
    (bound := fun v => 2 * cap P B a G v) (x₀ := (0:ℝ)) (s := Set.Icc (-(1/2:ℝ)) (1/2))
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun q => (hm q).aestronglyMeasurable) hzero hdm
    (hv.mono fun v hv' => value_lipschitz hP hB hv' hg a)
    (hcap.const_mul 2) hd

end OracleCount.HistogramAIC.Clusters.Exceptional
