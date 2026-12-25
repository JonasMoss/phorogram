module

public import TameBins.LongMonoEvent
public import TameBins.LongFits
import Mathlib.Tactic

/-!
# The probability of the event for a monotone density

`Model.scales`: if the allowed error `g` is at least `A` and at least a multiple of the expected count,
an error above `θ g` has a probability of at most `C exp (-c A)`, for all places at once. The dyadic
scales of `g` give a geometric sum, so there is no logarithm. `Model.tame` is the case `g = n Φ`.
`Model.far` is the case of an event that holds near the stretch and fails further away. `tame` and
`tame_far` are the results for the Poisson model and for exactly `n` observations.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Long
open OracleCount (Batch draw poissonSample)
open FreeCuts (below upto)
open Profile.Tails.Cut (pop dist)

variable {n : ℕ} {f g : ℝ → ℝ} {w : Batch} {I J T : Set ℝ} {α β φ s p t z A K θ C μ : ℝ}
  {Q : Measure Batch}

theorem geometric {a : ℝ} (hC : 0 ≤ C) (ha : 1 ≤ a) :
    ∑' j : ℕ, ENNReal.ofReal (8 * C * Real.exp (-(2 ^ j * a))) ≤
      ENNReal.ofReal (16 * C * Real.exp (-a)) := by
  have he : Real.exp (-a) ≤ 1 / 2 := by
    have h1 := Real.add_one_le_exp a
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h1 (j : ℕ) : 8 * C * Real.exp (-(2 ^ j * a)) ≤ 8 * C * Real.exp (-a) * (1 / 2) ^ j := by
    have h2 : ((j : ℝ) + 1) ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
    calc 8 * C * Real.exp (-(2 ^ j * a)) ≤ 8 * C * Real.exp (-(((j : ℝ) + 1) * a)) := by gcongr
      _ = 8 * C * Real.exp (-a) * Real.exp (-a) ^ j := by
        rw [← Real.exp_natCast_mul, mul_assoc (8 * C), ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by gcongr
  refine (tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (h1 j)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  refine ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **All scales at once**, without a logarithm. -/
theorem Model.scales [IsProbabilityMeasure Q] (h : Model C f n Q) (hf : Density f) (p : ℝ)
    (hA : 0 < A) (hK : 1 ≤ K) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hT : ∀ t ∈ T, A ≤ g t ∧
      pop f n p t ≤ K * g t) :
    Q {w | ∃ t ∈ T, ∃ i : ℕ, below w.2 t ≤ i ∧ i ≤ upto w.2 t ∧ θ * g t < |miss f n w p t i|} ≤
      ENNReal.ofReal ((16 * C + 3) * Real.exp (-(θ ^ 2 * A / (512 * K)))) := by
  have hC := h.1
  set a := θ ^ 2 * A / (512 * K) with ha
  rcases lt_or_ge a 1 with h1 | h1
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : 1 ≤ 3 * Real.exp (-a) := by
      have h3 : Real.exp a ≤ 3 := (Real.exp_le_exp.2 h1.le).trans (by linarith [Real.exp_one_lt_d9])
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; linarith
    have := mul_pos hC (Real.exp_pos (-a))
    linarith
  have hsub : {w : Batch | ∃ t ∈ T, ∃ i : ℕ, below w.2 t ≤ i ∧ i ≤ upto w.2 t ∧
      θ * g t < |miss f n w p t i|} ⊆ ⋃ j : ℕ, {w | ∃ r, pop f n p r ≤ K * (2 ^ (j + 1) * A) ∧
        θ * (2 ^ j * A) ≤ |devB f n w p r|} := by
    rintro w ⟨t, ht, i, h1, h2, h3⟩
    obtain ⟨a1, a2⟩ := hT t ht
    obtain ⟨j, b1, b2⟩ := exists_nat_pow_near ((one_le_div hA).2 a1) one_lt_two
    rw [le_div_iff₀ hA] at b1
    rw [div_lt_iff₀ hA] at b2
    refine mem_iUnion.2 ⟨j, miss_near hf h1 h2 (lt_of_le_of_lt ?_ h3) (a2.trans_lt ?_)⟩
    · gcongr
    · gcongr
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hj (j : ℕ) : Q {w | ∃ r, pop f n p r ≤ K * (2 ^ (j + 1) * A) ∧
      θ * (2 ^ j * A) ≤ |devB f n w p r|} ≤ ENNReal.ofReal (8 * C * Real.exp (-(2 ^ j * a))) := by
    refine (h.tail hf p (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have key : 2 ^ j * a ≤ rateOf (K * (2 ^ (j + 1) * A)) (θ * (2 ^ j * A)) / 256 := by
      have e : 2 ^ j * a = θ ^ 2 * (2 ^ j * A) / (2 * K) / 256 := by rw [ha]; field_simp; ring
      rw [e, rateOf]
      gcongr
      refine le_min (le_of_eq ?_) ?_
      · rw [pow_succ]; field_simp; ring
      · rw [div_le_iff₀ (by positivity)]
        have h5 : θ ^ 2 ≤ θ * (2 * K) := by nlinarith
        calc θ ^ 2 * (2 ^ j * A) ≤ θ * (2 * K) * (2 ^ j * A) := by gcongr
          _ = _ := by ring
    gcongr
  refine (tsum_le_tsum hj).trans ((geometric hC.le h1).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr; linarith

namespace MonoStretch

/-- The mass between the middle and `t`, up to a factor, is at most `Φ`. -/
theorem mass_abs (h : MonoStretch f I α β φ s) (hf : Density f) (ht : t ∈ I)
    (hE : t ≤ α ∨ β ≤ t) :
    |∫ x in mid α β..t, f x| ≤ 9 * φ / (s * (β - α)) * bend f (mid α β) t := by
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  obtain ⟨σ, hσ, hr, hl⟩ := h.mass hf
  have b := h.bend_ge hf ht hE
  have b0 := bend_nonneg (f := f) (p := mid α β) (t := t)
  have hL : 0 < s * (β - α) := mul_pos h.slope_pos (sub_pos.2 h.lt)
  have h1 : s * (β - α) ≤ φ := h.top_pos hf
  have hF : f (mid α β) ≤ φ := h.top _ ⟨c1.le, c2.le⟩
  have hF0 := hf.nonneg (mid α β)
  set p := mid α β
  have key : |∫ x in p..t, f x| ≤ φ * |t - p| + bend f p t := by
    have hσ' : |σ * bend f p t| = bend f p t := by
      rw [abs_mul, abs_of_nonneg b0]; rcases hσ with rfl | rfl <;> norm_num
    rcases le_total p t with k | k
    · rw [hr t ht k]
      refine (abs_add_le _ _).trans ?_
      rw [hσ', abs_mul, abs_of_nonneg hF0]; gcongr
    · rw [intervalIntegral.integral_symm, abs_neg, hl t ht k]
      refine (abs_sub _ _).trans ?_
      rw [hσ', abs_mul, abs_of_nonneg hF0, abs_sub_comm p t]; gcongr
  refine key.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  have h2 : φ * (8 * (s * ((β - α) / 2) / 4 * |t - p|)) ≤ φ * (8 * bend f p t) := by
    have : 0 ≤ φ := hL.le.trans h1
    gcongr
  have h3 := mul_le_mul_of_nonneg_right h1 b0
  linarith

/-- `Φ` at the ends of the stretch and beyond. -/
theorem bend_low (h : MonoStretch f I α β φ s) (hf : Density f) (ht : t ∈ I)
    (hE : t ≤ α ∨ β ≤ t) : s * (β - α) ^ 2 / 16 ≤ bend f (mid α β) t := by
  have b := h.bend_ge hf ht hE
  have hL : 0 < s * (β - α) := mul_pos h.slope_pos (sub_pos.2 h.lt)
  have hd : (β - α) / 2 ≤ |t - mid α β| := by
    unfold mid
    rcases hE with k | k
    · rw [abs_of_nonpos (by linarith [h.lt])]; linarith
    · rw [abs_of_nonneg (by linarith [h.lt])]; linarith
  have := mul_le_mul_of_nonneg_left hd hL.le
  linarith

/-- Beyond `z` the growth of `Φ` is at least `μ` times the mass, if `|f - f(p)| ≥ μ f` there. -/
theorem bend_far (h : MonoStretch f I α β φ s) (hf : Density f) (hz : z ∈ I) (ht : t ∈ I)
    (hzt : t ≤ z ∧ z ≤ α ∨ β ≤ z ∧ z ≤ t)
    (hμ : ∀ x ∈ I, x < z ∧ z ≤ α ∨ β ≤ z ∧ z < x → μ * f x ≤ |f x - f (mid α β)|) :
    μ * |∫ x in z..t, f x| ≤ bend f (mid α β) t - bend f (mid α β) z := by
  obtain ⟨c1, c2⟩ := mid_mem h.lt
  set p := mid α β
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.integrable.intervalIntegrable
  have hg (a b : ℝ) : IntervalIntegrable (fun x => |f x - f p|) volume a b :=
    ((hi a b).sub intervalIntegrable_const).abs
  have add := intervalIntegral.integral_add_adjacent_intervals (hg p z) (hg z t)
  rcases hzt with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have a1 : 0 ≤ ∫ x in t..z, f x := intervalIntegral.integral_nonneg k1 fun x _ => hf.nonneg x
    have a2 : 0 ≤ ∫ x in z..p, |f x - f p| :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => abs_nonneg _
    have a3 : 0 ≤ ∫ x in t..z, |f x - f p| :=
      intervalIntegral.integral_nonneg k1 fun x _ => abs_nonneg _
    have a4 := intervalIntegral.integral_mono_on_of_le_Ioo k1 ((hi t z).const_mul μ) (hg t z)
      fun x hx => hμ x (h.interval.out ht hz (Ioo_subset_Icc_self hx)) (.inl ⟨hx.2, k2⟩)
    rw [intervalIntegral.integral_const_mul] at a4
    rw [bend, bend, ← add, intervalIntegral.integral_symm z p,
      intervalIntegral.integral_symm t z (f := fun x => |f x - f p|),
      intervalIntegral.integral_symm t z (f := f), abs_neg, abs_neg, abs_of_nonneg a1,
      abs_of_nonneg a2, abs_of_nonpos (by linarith)]
    linarith
  · have a1 : 0 ≤ ∫ x in z..t, f x := intervalIntegral.integral_nonneg k2 fun x _ => hf.nonneg x
    have a2 : 0 ≤ ∫ x in p..z, |f x - f p| :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => abs_nonneg _
    have a3 : 0 ≤ ∫ x in z..t, |f x - f p| :=
      intervalIntegral.integral_nonneg k2 fun x _ => abs_nonneg _
    have a4 := intervalIntegral.integral_mono_on_of_le_Ioo k2 ((hi z t).const_mul μ) (hg z t)
      fun x hx => hμ x (h.interval.out hz ht (Ioo_subset_Icc_self hx)) (.inr ⟨k1, hx.1⟩)
    rw [intervalIntegral.integral_const_mul] at a4
    rw [bend, bend, ← add, abs_of_nonneg a1, abs_of_nonneg a2, abs_of_nonneg (by linarith)]
    linarith

end MonoStretch

theorem pop_eq (hf : Density f) (n : ℕ) (p t : ℝ) : pop f n p t = n * |∫ x in p..t, f x| := by
  have h : dist f t - dist f p = ∫ x in p..t, f x := hf.cdf_diff p t
  rw [pop, h]

theorem not_tame : ¬Tame f n I α β θ w ↔ ∃ t ∈ {t ∈ I | t ≤ α ∨ β ≤ t}, ∃ i : ℕ, below w.2 t ≤ i ∧
    i ≤ upto w.2 t ∧ θ * (n * bend f (mid α β) t) < |miss f n w (mid α β) t i| := by
  simp only [Tame, mem_ofPred_eq]; push Not
  exact ⟨fun ⟨t, a, b, i, c⟩ => ⟨t, ⟨a, b⟩, i, c⟩, fun ⟨t, ⟨a, b⟩, i, c⟩ => ⟨t, a, b, i, c⟩⟩

/-- **The event fails with a small probability.** -/
theorem Model.tame [IsProbabilityMeasure Q] (h : Model C f n Q) (hf : Density f)
    (hm : MonoStretch f I α β φ s) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Q {w | ¬Tame f n I α β θ w} ≤ ENNReal.ofReal
      ((16 * C + 3) * Real.exp (-(θ ^ 2 / 73728 * cube n α β φ s))) := by
  have hC := h.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [cube, Nat.cast_zero, zero_mul, zero_div, mul_zero, neg_zero, Real.exp_zero]; linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := hm.slope_pos
  have hlt : 0 < β - α := sub_pos.2 hm.lt
  have hL : 0 < s * (β - α) := mul_pos hs hlt
  have h1 : s * (β - α) ≤ φ := hm.top_pos hf
  have hφ : 0 < φ := hL.trans_le h1
  have key := h.scales hf (mid α β) (T := {t ∈ I | t ≤ α ∨ β ≤ t}) (A := n * (s * (β - α) ^ 2 / 16))
    (K := 9 * φ / (s * (β - α))) (g := fun t => n * bend f (mid α β) t) (by positivity)
    (by rw [one_le_div hL]; linarith) hθ hθ1 fun t ht => ⟨by
      have := hm.bend_low hf ht.1 ht.2
      gcongr, by
      have := mul_le_mul_of_nonneg_left (hm.mass_abs hf ht.1 ht.2) hn'.le
      rw [pop_eq hf]; linarith⟩
  simp only [not_tame]
  refine key.trans (le_of_eq ?_)
  congr 4
  rw [cube]; field_simp; ring

/-- **Far from the stretch.** If the event holds near the stretch, with `θ = 1/2`, it fails beyond `z`,
with `θ = 3/4`, with a small probability. -/
theorem Model.far [IsProbabilityMeasure Q] (h : Model C f n Q) (hf : Density f)
    (hm : MonoStretch f I α β φ s) (hz : z ∈ I) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμ : ∀ x ∈ I, x < z ∧ z ≤ α ∨ β ≤ z ∧ z < x → μ * f x ≤ |f x - f (mid α β)|) :
    Q {w | |miss f n w (mid α β) z (below w.2 z)| ≤ 1 / 2 * (n * bend f (mid α β) z) ∧
      ∃ t ∈ {t ∈ I | t ≤ z ∧ z ≤ α ∨ β ≤ z ∧ z ≤ t}, ∃ i : ℕ, below w.2 t ≤ i ∧ i ≤ upto w.2 t ∧
        3 / 4 * (n * bend f (mid α β) t) < |miss f n w (mid α β) t i|} ≤
      ENNReal.ofReal ((16 * C + 3) * Real.exp (-(1 / 4096 * (μ * (n * bend f (mid α β) z))))) := by
  have hC := h.1
  set p := mid α β
  set b := n * bend f p z with hb
  have hb0 : 0 ≤ b := mul_nonneg n.cast_nonneg bend_nonneg
  rcases hb0.eq_or_lt with h0 | hb1
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one, ← h0]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [mul_zero, neg_zero, Real.exp_zero]; linarith
  have key := h.scales hf z (T := {t ∈ I | t ≤ z ∧ z ≤ α ∨ β ≤ z ∧ z ≤ t}) (A := b / 4)
    (K := 2 / μ) (g := fun t => b / 4 + 3 / 4 * (n * bend f p t - b)) (θ := 1) (by positivity)
    (by rw [one_le_div hμ0]; linarith) one_pos le_rfl fun t ht => by
      have h1 := hm.bend_far hf hz ht.1 ht.2 hμ
      have h2 := mul_le_mul_of_nonneg_left h1 (n.cast_nonneg (α := ℝ))
      have h3 : 0 ≤ (n:ℝ) * (μ * |∫ x in z..t, f x|) := by positivity
      refine ⟨by simp only [p] at *; linarith, ?_⟩
      rw [pop_eq hf, div_mul_eq_mul_div, le_div_iff₀ hμ0]
      simp only [p] at *; linarith
  refine (measure_mono ?_).trans (key.trans (le_of_eq ?_))
  · rintro w ⟨h1, t, ht, i, h2, h3, h4⟩
    refine ⟨t, ht, i, h2, h3, ?_⟩
    have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.integrable.intervalIntegrable
    have e : miss f n w p t i = miss f n w p z (below w.2 z) + miss f n w z t i := by
      rw [miss, miss, miss, ← intervalIntegral.integral_add_adjacent_intervals (hi p z) (hi z t)]
      ring
    rw [e] at h4
    have := abs_add_le (miss f n w p z (below w.2 z)) (miss f n w z t i)
    linarith
  · congr 4; field_simp; ring

/-- **Lemma 4, probability.** The constants are absolute, `n` is any number, and nothing is asked of `f`
outside of `I`. -/
theorem tame : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (f : ℝ → ℝ) (I : Set ℝ) (α β φ s θ : ℝ), Density f →
    MonoStretch f I α β φ s → 0 < θ → θ ≤ 1 → ∀ n : ℕ,
    poissonSample (law f) n {w | ¬Tame f n I α β θ w} ≤
      ENNReal.ofReal (C * Real.exp (-(c * θ ^ 2 * cube n α β φ s))) ∧
    samples f n {X | ¬Tame f n I α β θ (draw n X)} ≤
      ENNReal.ofReal (C * Real.exp (-(c * θ ^ 2 * cube n α β φ s))) := by
  obtain ⟨C, h⟩ := models
  refine ⟨16 * |C| + 3, 1 / 73728, by positivity, by norm_num,
    fun f I α β φ s θ hf hm hθ hθ1 n => ?_⟩
  have := hf.prob
  have := hf.prob_samples n
  have : IsProbabilityMeasure ((samples f n).map (draw n)) :=
    (Measure.isProbabilityMeasure_map_iff (OracleCount.measurable_draw n).aemeasurable).2 this
  have le : ENNReal.ofReal ((16 * C + 3) * Real.exp (-(θ ^ 2 / 73728 * cube n α β φ s))) ≤
      ENNReal.ofReal ((16 * |C| + 3) * Real.exp (-(1 / 73728 * θ ^ 2 * cube n α β φ s))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show θ ^ 2 / 73728 = 1 / 73728 * θ ^ 2 by ring]
    gcongr; exact le_abs_self C
  exact ⟨((h f hf n).1.tame hf hm hθ hθ1).trans le, (Measure.le_map_apply
    (OracleCount.measurable_draw n).aemeasurable _).trans (((h f hf n).2.tame hf hm hθ hθ1).trans le)⟩

/-- **The far part.** `Z` holds the ends of `J` that are not ends of `I`. The event with `θ = 1/2` on `J`
gives that with `θ = 3/4` on `I`, off an event of small probability. -/
theorem tame_far : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (f : ℝ → ℝ) (I J : Set ℝ) (Z : Finset ℝ)
    (α β φ s μ : ℝ), Density f → MonoStretch f I α β φ s → J ⊆ I →
    (∀ z ∈ Z, z ∈ J ∧ (z ≤ α ∨ β ≤ z)) →
    (∀ t ∈ I, t ∉ J → ∃ z ∈ Z, t ≤ z ∧ z ≤ α ∨ β ≤ z ∧ z ≤ t) → 0 < μ → μ ≤ 1 →
    (∀ z ∈ Z, ∀ x ∈ I, x < z ∧ z ≤ α ∨ β ≤ z ∧ z < x → μ * f x ≤ |f x - f (mid α β)|) →
    ∀ n : ℕ,
    poissonSample (law f) n {w | Tame f n J α β (1 / 2) w ∧ ¬Tame f n I α β (3 / 4) w} ≤
      ∑ z ∈ Z, ENNReal.ofReal (C * Real.exp (-(c * (μ * (n * bend f (mid α β) z))))) ∧
    samples f n {X | Tame f n J α β (1 / 2) (draw n X) ∧ ¬Tame f n I α β (3 / 4) (draw n X)} ≤
      ∑ z ∈ Z, ENNReal.ofReal (C * Real.exp (-(c * (μ * (n * bend f (mid α β) z))))) := by
  obtain ⟨C, h⟩ := models
  refine ⟨16 * |C| + 3, 1 / 4096, by positivity, by norm_num,
    fun f I J Z α β φ s μ hf hm hJ hZ hcov hμ0 hμ1 hμ n => ?_⟩
  have := hf.prob
  have := hf.prob_samples n
  have : IsProbabilityMeasure ((samples f n).map (draw n)) :=
    (Measure.isProbabilityMeasure_map_iff (OracleCount.measurable_draw n).aemeasurable).2 this
  have main (Q : Measure Batch) [IsProbabilityMeasure Q] (hQ : Model C f n Q) :
      Q {w | Tame f n J α β (1 / 2) w ∧ ¬Tame f n I α β (3 / 4) w} ≤ ∑ z ∈ Z, ENNReal.ofReal
        ((16 * |C| + 3) * Real.exp (-(1 / 4096 * (μ * (n * bend f (mid α β) z))))) := by
    refine (measure_mono ?_).trans ((measure_biUnion_finset_le Z _).trans (Finset.sum_le_sum
      fun z hz => (hQ.far hf hm (hJ (hZ z hz).1) hμ0 hμ1 (hμ z hz)).trans
        (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self C))))
    rintro w ⟨h1, h2⟩
    obtain ⟨t, ht, i, a1, a2, a3⟩ := not_tame.1 h2
    have htJ : t ∉ J := fun k => by
      have b1 := h1 t k ht.2 i a1 a2
      have b2 : 0 ≤ (n:ℝ) * bend f (mid α β) t := mul_nonneg n.cast_nonneg bend_nonneg
      linarith
    obtain ⟨z, hz, hzt⟩ := hcov t ht.1 htJ
    exact mem_biUnion hz ⟨h1 z (hZ z hz).1 (hZ z hz).2 _ le_rfl (FreeCuts.below_le_upto _ _),
      t, ⟨ht.1, hzt⟩, i, a1, a2, a3⟩
  exact ⟨main _ (h f hf n).1, (Measure.le_map_apply
    (OracleCount.measurable_draw n).aemeasurable _).trans (main _ (h f hf n).2)⟩

end TameBins.Long
