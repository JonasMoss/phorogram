module

public import TameBins.LongGain
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-!
# The noise is not small

`sum_spread`: a sum of `n` independent centred variables with a variance `v > 0` is larger than
`ε √n` with a probability of at least `1 - δ`, if `ε` is small. This is the central limit theorem.
`second_spread`: the same for the second difference of the error of the counts at three places.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Base
open FreeCuts (Knot below upto)
open Profile.Tails.Cut (dist)
open OracleCount.LineCount (LMostly)

variable {f : ℝ → ℝ} {δ : ℝ}

/-- A normal law gives a small probability to a short interval. -/
theorem gauss_short {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ gaussianReal 0 v (Icc (-ε) ε) < δ := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have h1 : Tendsto (fun k : ℕ => gaussianReal 0 v (Icc (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1))))
      atTop (𝓝 (gaussianReal 0 v (⋂ k : ℕ, Icc (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1))))) := by
    refine tendsto_measure_iInter_atTop (fun _ => measurableSet_Icc.nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro i j hij
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by gcongr
    exact Icc_subset_Icc (neg_le_neg this) this
  have h2 : (⋂ k : ℕ, Icc (-(1 / ((k : ℝ) + 1))) (1 / ((k : ℝ) + 1))) ⊆ {0} := by
    intro x hx
    rw [mem_iInter] at hx
    by_contra h0
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 h0)
    exact (abs_le.2 (hx k)).not_gt hk
  rw [measure_mono_null h2 (measure_singleton 0)] at h1
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const hδ).exists
  exact ⟨_, by positivity, hk⟩

/-- **The noise of a sum.** -/
theorem sum_spread (hf : Density f) {g : ℝ → ℝ} (hg : Measurable g) (h2 : MemLp g 2 (law f))
    (hv : Var[g; law f] ≠ 0) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧
      LMostly f δ fun n X => ε * √n < |∑ i, g (X i) - n * ∫ x, g x ∂law f| := by
  have := hf.prob
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => law f with hP
  set Y : ℕ → (ℕ → ℝ) → ℝ := fun k ω => g (ω k)
  have hmap (k : ℕ) : P.map (fun ω => ω k) = law f := Measure.infinitePi_map_eval _ k
  have hY (k : ℕ) : Measurable (Y k) := hg.comp (measurable_pi_apply k)
  have hE : ∫ ω, Y 0 ω ∂P = ∫ x, g x ∂law f := by
    rw [← hmap 0, integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable]
  have hL : MemLp (Y 0) 2 P := by
    rw [← hmap 0] at h2
    exact h2.comp_of_map (measurable_pi_apply 0).aemeasurable
  have hV : Var[Y 0; P] = Var[g; law f] := by
    rw [← hmap 0, variance_map hg.aemeasurable (measurable_pi_apply 0).aemeasurable]; rfl
  have hv0 : Var[Y 0; P].toNNReal ≠ 0 := by
    rw [hV, Ne, Real.toNNReal_eq_zero, not_le]
    exact lt_of_le_of_ne (variance_nonneg _ _) hv.symm
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P) (X := Y) (Y := id)
    (P' := gaussianReal 0 Var[Y 0; P].toNNReal) HasLaw.id hL
    (iIndepFun_infinitePi (P := fun _ : ℕ => law f) (X := fun _ => g) fun _ => hg) fun k =>
      ⟨(hY k).aemeasurable, (hY 0).aemeasurable, by
        rw [show Y k = g ∘ fun ω => ω k from rfl, show Y 0 = g ∘ fun ω => ω 0 from rfl,
          ← Measure.map_map hg (measurable_pi_apply k), ← Measure.map_map hg (measurable_pi_apply 0),
          hmap, hmap]⟩
  obtain ⟨ε, hε, h3⟩ := gauss_short hv0 (ENNReal.ofReal_pos.2 hδ)
  refine ⟨ε, hε, ?_⟩
  have h4 := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hclt.tendsto
    (F := Icc (-ε) ε) isClosed_Icc)
  have h5 := eventually_lt_of_limsup_lt (h4.trans_lt (by
    simpa [Measure.map_id] using h3))
  filter_upwards [h5, eventually_gt_atTop 0] with n h6 hn
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  -- the first `n` coordinates
  have hr : P.map (fun ω (i : Fin n) => ω i) = samples f n := by
    rw [hP, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => law f) Fin.val_injective,
      Measure.infinitePi_eq_pi]; rfl
  have hm : Measurable fun (ω : ℕ → ℝ) (i : Fin n) => ω i := by fun_prop
  have hS : MeasurableSet {X : Fin n → ℝ | ¬ ε * √n < |∑ i, g (X i) - n * ∫ x, g x ∂law f|} := by
    have h7 : Measurable fun X : Fin n → ℝ => ∑ i, g (X i) :=
      Finset.measurable_sum _ fun i _ => hg.comp (measurable_pi_apply i)
    exact (measurableSet_lt (measurable_const (a := ε * √(n : ℝ)))
      ((h7.sub_const (n * ∫ x, g x ∂law f)).abs)).compl
  change samples f n _ ≤ _
  rw [← hr, Measure.map_apply hm hS]
  refine le_trans (le_of_eq ?_) h6.le
  change _ = (P.map _) _
  rw [Measure.map_apply (by
    refine Measurable.const_mul (Measurable.sub ?_ measurable_const) _
    exact Finset.measurable_sum _ fun i _ => hY i) measurableSet_Icc]
  congr 1
  ext ω
  simp only [mem_preimage, mem_ofPred_eq, not_lt, hE]
  rw [Fin.sum_univ_eq_sum_range (fun i => g (ω i)) n, mem_Icc, ← abs_le, abs_mul,
    abs_of_pos (inv_pos.2 hn'), inv_mul_le_iff₀ hn', mul_comm ε]

/-- The error of the count up to `z`. -/
def dif {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (t : ℝ) : ℝ := below X t - n * dist f t

/-- The indicator of the half-line to the left of `t`. -/
def left (t : ℝ) : ℝ → ℝ := (Iio t).indicator 1

theorem left_facts (hf : Density f) (t : ℝ) : Measurable (left t) ∧ MemLp (left t) 2 (law f) ∧
    Integrable (left t) (law f) ∧ ∫ x, left t x ∂law f = dist f t := by
  have := hf.prob
  have h1 : Measurable (left t) := measurable_one.indicator measurableSet_Iio
  have h2 : MemLp (left t) 2 (law f) := (memLp_const (1 : ℝ)).indicator
    measurableSet_Iio.nullMeasurableSet
  refine ⟨h1, h2, h2.integrable one_le_two, ?_⟩
  have : NullSingletonClass (law f) := by unfold law; infer_instance
  have := hf.tail
  rw [left, integral_indicator_one measurableSet_Iio, Profile.Tails.Cut.dist, cdf_eq_real]
  exact measureReal_congr (Iio_ae_eq_Iic (μ := law f))

theorem below_sum {n : ℕ} (X : Fin n → ℝ) (t : ℝ) : (below X t : ℝ) = ∑ i, left t (X i) := by
  classical
  simp only [left, indicator_apply, mem_Iio, Pi.one_apply, Finset.sum_boole]; rfl

/-- **The second difference of the errors is not small.** -/
theorem second_spread (hf : Density f) {t₁ t₂ t₃ : ℝ} (h1 : t₁ < t₂) (h2 : t₂ < t₃)
    (hpos : ∀ x ∈ Ioo t₁ t₃, 0 < f x) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧
      LMostly f δ fun n X => ε * √n < |dif f X t₁ - 2 * dif f X t₂ + dif f X t₃| := by
  have := hf.prob
  obtain ⟨a1, a2, a3, a4⟩ := left_facts hf t₁
  obtain ⟨b1, b2, b3, b4⟩ := left_facts hf t₂
  obtain ⟨c1, c2, c3, c4⟩ := left_facts hf t₃
  set g : ℝ → ℝ := fun x => left t₁ x - 2 * left t₂ x + left t₃ x with hg
  have hgm : Measurable g := (a1.sub (b1.const_mul 2)).add c1
  have hg2 : MemLp g 2 (law f) := (a2.sub (b2.const_mul 2)).add c2
  have hgi : ∫ x, g x ∂law f = dist f t₁ - 2 * dist f t₂ + dist f t₃ := by
    have e1 := integral_add (a3.sub (b3.const_mul 2)) c3
    have e2 := integral_sub a3 (b3.const_mul 2)
    rw [integral_const_mul] at e2
    simp only [Pi.sub_apply] at e1
    rw [e2, a4, b4, c4] at e1
    exact e1
  have hv : Var[g; law f] ≠ 0 := by
    intro h0
    have k := ae_eq_integral_of_variance_eq_zero hg2 h0
    have hit {x y : ℝ} (hxy : x < y) (hx : t₁ ≤ x) (hy : y ≤ t₃) :
        ∃ z ∈ Ioo x y, g z = ∫ x, g x ∂law f := by
      by_contra! hno
      have k1 : law f (Ioo x y) = 0 := measure_mono_null (fun z hz => hno z hz) k
      have k2 : (law f).real (Ioo x y) = ∫ t in x..y, f t := by
        rw [show law f = OracleCount.tailLaw f from rfl, hf.real_eq measurableSet_Ioo,
          intervalIntegral.integral_of_le hxy.le, integral_Ioc_eq_integral_Ioo]
      have k3 : 0 < ∫ t in x..y, f t :=
        intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
          (fun z hz => hpos z ⟨hx.trans_lt hz.1, hz.2.trans_le hy⟩) hxy
      rw [measureReal_def, k1] at k2
      simp at k2; linarith
    obtain ⟨y, hy, e1⟩ := hit h1 le_rfl h2.le
    obtain ⟨z, hz, e2⟩ := hit h2 h1.le le_rfl
    rw [← e2] at e1
    simp only [hg, left, indicator_apply, mem_Iio, Pi.one_apply] at e1
    rw [ite_eq_right hy.1.not_gt, ite_eq_left hy.2, ite_eq_left (hy.2.trans h2),
      ite_eq_right (h1.trans hz.1).not_gt, ite_eq_right hz.1.not_gt, ite_eq_left hz.2] at e1
    norm_num at e1
  obtain ⟨ε, hε, h⟩ := sum_spread hf hgm hg2 hv hδ
  refine ⟨ε, hε, h.transfer le_rfl (.of_forall fun n X hX => ?_)⟩
  convert hX using 2
  rw [hgi]
  simp only [dif, below_sum, hg, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end TameBins.Base
