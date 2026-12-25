module

public import TameBins.GreedyNumbers
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The greedy rule: independent exponential gaps

A Poisson process of rate one is given by its gaps `w 0, w 1, …`, which are independent with the
standard exponential law. The observations are the partial sums `time w (n + 1)`. If a bin that has
an observation is in the state `r`, then with probability `stop j r` it ends after `j` more
observations, and the gaps seen from its end on are independent of this and have the same law again.
-/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Greedy

/-- The law of the gaps: independent, exponential, mean one. -/
def gapLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => expMeasure 1

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure gapLaw := by unfold gapLaw; infer_instance

/-- A measure with product values on the boxes in the first coordinates is the product measure. -/
theorem eq_infinitePi_nat {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {ν : Measure (ℕ → E)} (h : ∀ (n : ℕ) (t : ℕ → Set E), (∀ i, MeasurableSet (t i)) →
      ν {w | ∀ i < n, w i ∈ t i} = ∏ i ∈ Finset.range n, μ (t i)) :
    ν = Measure.infinitePi fun _ => μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  have h1 := h n (fun i => if i ∈ s then t i else univ) fun i => by
    split_ifs with hi
    · exact ht i hi
    · exact .univ
  have h2 : {w : ℕ → E | ∀ i < n, w i ∈ (if i ∈ s then t i else univ)} = Set.pi s t := by
    ext w
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe]
    refine ⟨fun H i hi => by simpa [hi] using H i (Finset.mem_range.1 (hn hi)), fun H i _ => ?_⟩
    split_ifs with hi
    · exact H i hi
    · trivial
  rw [← h2, h1, ← Finset.prod_subset hn fun i _ hi => by simp [hi]]
  exact Finset.prod_congr rfl fun i hi => by simp [hi]

/-- Put a gap in front. -/
def push (x : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => w n

@[simp] theorem push_zero (x : ℝ) (w : ℕ → ℝ) : push x w 0 = x := rfl
@[simp] theorem push_succ (x : ℝ) (w : ℕ → ℝ) (n : ℕ) : push x w (n + 1) = w n := rfl

/-- Drop the first `k` gaps. -/
def drop (k : ℕ) (w : ℕ → ℝ) : ℕ → ℝ := fun n => w (k + n)

theorem push_drop (w : ℕ → ℝ) : push (w 0) (drop 1 w) = w := by
  ext n; cases n with
  | zero => rfl
  | succ n => exact congrArg w (Nat.add_comm 1 n)

theorem drop_push (k : ℕ) (x : ℝ) (w : ℕ → ℝ) : drop (k + 1) (push x w) = drop k w := by
  ext n; simp only [drop]; rw [Nat.add_right_comm]; rfl

theorem drop_zero (w : ℕ → ℝ) : drop 0 w = w := by ext n; simp [drop]

@[fun_prop] theorem measurable_drop (k : ℕ) : Measurable (drop k) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem measurable_push : Measurable fun p : ℝ × (ℕ → ℝ) => push p.1 p.2 :=
  measurable_pi_iff.2 fun n => by
    cases n with
    | zero => exact measurable_fst
    | succ n => exact (measurable_pi_apply n).comp measurable_snd

@[fun_prop] theorem _root_.Measurable.push {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    {g : α → ℕ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => push (f a) (g a) := measurable_push.comp (hf.prodMk hg)

theorem map_push : ((expMeasure 1).prod gapLaw).map (fun p => push p.1 p.2) = gapLaw := by
  refine eq_infinitePi_nat fun n t ht => ?_
  have hm : MeasurableSet {w : ℕ → ℝ | ∀ i < n, w i ∈ t i} := by
    simp only [ofPred_forall]
    exact .iInter fun i => .iInter fun _ => measurable_pi_apply i (ht i)
  rw [Measure.map_apply measurable_push hm]
  cases n with
  | zero => simp
  | succ n =>
    have h1 : (fun p : ℝ × (ℕ → ℝ) => push p.1 p.2) ⁻¹' {w | ∀ i < n + 1, w i ∈ t i} =
        t 0 ×ˢ Set.pi (Finset.range n : Set ℕ) fun i => t (i + 1) := by
      ext ⟨x, w⟩
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, Set.mem_pi, Finset.coe_range, mem_Iio]
      refine ⟨fun H => ⟨H 0 (by omega), fun i hi => H (i + 1) (by omega)⟩, fun H i hi => ?_⟩
      cases i with
      | zero => exact H.1
      | succ i => exact H.2 i (by omega)
    rw [h1, Measure.prod_prod, gapLaw, Measure.infinitePi_pi _ fun i _ => ht _,
      Finset.prod_range_succ', mul_comm]

/-- Integrate over the first gap, and then over the others. -/
theorem lintegral_gapLaw {h : (ℕ → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w, h w ∂gapLaw = ∫⁻ x, ∫⁻ w, h (push x w) ∂gapLaw ∂expMeasure 1 := by
  conv_lhs => rw [← map_push]
  rw [lintegral_map hh measurable_push, lintegral_prod (fun p : ℝ × (ℕ → ℝ) => h (push p.1 p.2))
    (hh.comp measurable_push).aemeasurable]

/-! ### Integrals over one gap -/

theorem lintegral_expMeasure {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂expMeasure 1 = ∫⁻ x in Ioi 0, ENNReal.ofReal (exp (-x)) * g x := by
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have h : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [h, lintegral_withDensity_eq_lintegral_mul _ hm hg, setLIntegral_congr Ioi_ae_eq_Ici,
    ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun x => ?_
  by_cases hx : 0 ≤ x
  · simp [exponentialPDF_of_nonneg hx, hx]
  · simp [exponentialPDF_of_neg (not_le.1 hx), hx]

theorem ae_pos_expMeasure : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  rw [ae_iff]
  have hs : MeasurableSet {x : ℝ | ¬0 < x} := measurableSet_Ioi.compl
  rw [← lintegral_indicator_one hs, lintegral_expMeasure (measurable_one.indicator hs)]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_).trans lintegral_zero
  have : 0 < x := hx
  simp [this]

theorem ae_pos_gapLaw : ∀ᵐ w ∂gapLaw, ∀ n, 0 < w n := by
  rw [ae_all_iff]
  intro n
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1) n).quasiMeasurePreserving
  exact h.ae ae_pos_expMeasure

/-- The exponential law has no memory. -/
theorem lintegral_memoryless {g : ℝ → ℝ≥0∞} (hg : Measurable g) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x, (Ioi r).indicator (fun x => g (x - r)) x ∂expMeasure 1 =
      ENNReal.ofReal (exp (-r)) * ∫⁻ x, g x ∂expMeasure 1 := by
  have h1 : Measurable fun x => g (x - r) := by fun_prop
  rw [lintegral_expMeasure (h1.indicator measurableSet_Ioi), lintegral_expMeasure hg,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_sub_right_eq_self ((Ioi 0).indicator fun x =>
      ENNReal.ofReal (exp (-r)) * (ENNReal.ofReal (exp (-x)) * g x)) r]
  refine lintegral_congr fun x => ?_
  by_cases hx : r < x
  · have h0 : 0 < x := hr.trans_lt hx
    simp only [indicator_of_mem (show x ∈ Ioi (0:ℝ) from h0),
      indicator_of_mem (show x ∈ Ioi r from hx),
      indicator_of_mem (show x - r ∈ Ioi (0:ℝ) from sub_pos.2 hx)]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    congr 3; ring
  · have h2 : x - r ∉ Ioi (0:ℝ) := fun h => hx (sub_pos.1 h)
    rw [indicator_of_notMem h2]
    by_cases h0 : x ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem h0, indicator_of_notMem (show x ∉ Ioi r from hx), mul_zero]
    · rw [indicator_of_notMem h0]

private theorem lintegral_piece {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r)
    (h0 : ∀ x ∈ Ioc 0 r, 0 ≤ f x) :
    ∫⁻ x in Ioc 0 r, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in (0:ℝ)..r, f x) := by
  rw [intervalIntegral.integral_of_le hr, ofReal_integral_eq_lintegral_ofReal
    (hf.integrableOn_Ioc) ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall h0))]

theorem lintegral_step {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x, 0 ≤ x → 0 ≤ g x) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫⁻ x, (Iic r).indicator (fun x => ENNReal.ofReal (g (r - x + 1 / 2))) x ∂expMeasure 1 =
      ENNReal.ofReal (step g r) := by
  have hm : Measurable fun x => ENNReal.ofReal (g (r - x + 1 / 2)) := by fun_prop
  rw [lintegral_expMeasure (hm.indicator measurableSet_Iic), step,
    ← lintegral_piece (by fun_prop) hr fun x hx =>
      mul_nonneg (exp_pos _).le (h0 _ (by linarith [hx.2])),
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun x => ?_
  by_cases h1 : 0 < x <;> by_cases h2 : x ≤ r <;>
    simp [h1, h2, ENNReal.ofReal_mul (exp_pos _).le]

theorem lintegral_first {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (g (max 0 (1 / 2 - x))) ∂expMeasure 1 = ENNReal.ofReal (first g) := by
  have hm : Measurable fun x => ENNReal.ofReal (g (max 0 (1 / 2 - x))) := by fun_prop
  have hu : Ioi (0:ℝ) = Ioc 0 (1 / 2) ∪ Ioi (1 / 2) := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have h1 : ∫⁻ x in Ioc (0:ℝ) (1 / 2), ENNReal.ofReal (exp (-x)) *
      ENNReal.ofReal (g (max 0 (1 / 2 - x))) =
      ENNReal.ofReal (∫ x in (0:ℝ)..(1 / 2), exp (-x) * g (1 / 2 - x)) := by
    rw [← lintegral_piece (by fun_prop) (by norm_num) fun x hx =>
      mul_nonneg (exp_pos _).le (h0 _ (by linarith [hx.2]))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [max_eq_right (sub_nonneg.2 hx.2), ENNReal.ofReal_mul (exp_pos _).le]
  have h2 : ∫⁻ x in Ioi (1 / 2 : ℝ), ENNReal.ofReal (exp (-x)) *
      ENNReal.ofReal (g (max 0 (1 / 2 - x))) = ENNReal.ofReal (exp (-(1 / 2)) * g 0) := by
    have := lintegral_memoryless (g := fun _ => 1) measurable_const (r := 1 / 2) (by norm_num)
    rw [lintegral_expMeasure (measurable_const.indicator measurableSet_Ioi)] at this
    simp only [lintegral_const, measure_univ, mul_one] at this
    rw [ENNReal.ofReal_mul (exp_pos _).le, ← this,
      ← lintegral_mul_const _ (by fun_prop (disch := measurability)),
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : 1 / 2 < x
    · have h0 : 0 < x := by linarith
      have h3 : max 0 (1 / 2 - x) = 0 := max_eq_left (by linarith)
      rw [indicator_of_mem (show x ∈ Ioi _ from hx), indicator_of_mem (show x ∈ Ioi _ from h0),
        indicator_of_mem (show x ∈ Ioi _ from hx), h3, mul_one]
    · by_cases h0 : 0 < x
      · rw [indicator_of_notMem (show x ∉ Ioi _ from hx),
          indicator_of_mem (show x ∈ Ioi _ from h0), indicator_of_notMem (show x ∉ Ioi _ from hx)]
        simp
      · rw [indicator_of_notMem (show x ∉ Ioi _ from hx),
          indicator_of_notMem (show x ∉ Ioi _ from h0)]
  rw [lintegral_expMeasure hm, hu, lintegral_union measurableSet_Ioi (by
    rw [Set.disjoint_left]; exact fun x hx hy => absurd hx.2 (not_le.2 hy)), h1, h2, first,
    ENNReal.ofReal_add]
  · refine intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_
    exact mul_nonneg (exp_pos _).le (h0 _ (by linarith [hx.2]))
  · exact mul_nonneg (exp_pos _).le (h0 _ le_rfl)

end TameBins.Greedy
