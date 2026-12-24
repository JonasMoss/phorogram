module

public import StringSlope.Rare
public import TautString.NearString
public import GeneralPilot.Excess
public import CountClt.RunProb
public import CountClt.Envelope
import Mathlib.Tactic

/-! # The two events

With probability tending to one, for all intervals at once:

* `runs_event`: an interval with ends in the grid of mesh n⁻² that contains a run of length K has
  n ∫ (f-a)² > aK/2, if K/log n → ∞.
* `errors_event`: the error of the empirical mass of an interval with mass p is at most
  40 ((p log n/n)^{1/2} + log n/n) (1 + sup f). -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {u v s t y z M : ℝ}

/-- P holds with probability tending to one. -/
def Likely (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  Tendsto (fun n => (sampleLaw f n).real {X | ¬ P n X}) atTop (𝓝 0)

/-- P fails with probability O(n^{-2}). -/
def Rare (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, (sampleLaw f n).real {X | ¬ P n X} ≤ C / (n:ℝ)^2

theorem Rare.of_bound {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {q : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n in atTop, sampleLaw f n {X | ¬ P n X} ≤ ENNReal.ofReal (q n))
    (hq0 : ∀ᶠ n in atTop, 0 ≤ q n) (hq : ∀ᶠ n : ℕ in atTop, q n ≤ C / (n:ℝ)^2) : Rare f P := by
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, hq0, hq] with n h1 h2 h3
  exact (ENNReal.toReal_le_of_le_ofReal h2 h1).trans h3

theorem Rare.likely {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Rare f P) : Likely f P := by
  obtain ⟨C, -, h⟩ := hP
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) h ?_
  exact ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop).const_div_atTop C

theorem Rare.and (h : H1Density f) {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Rare f P)
    (hQ : Rare f Q) : Rare f fun n X => P n X ∧ Q n X := by
  obtain ⟨C, hC, h1⟩ := hP
  obtain ⟨D, hD, h2⟩ := hQ
  refine ⟨C + D, by positivity, ?_⟩
  filter_upwards [h1, h2] with n k1 k2
  have := sampleLaw_prob h n
  rw [add_div]
  refine ((measureReal_mono ?_).trans (measureReal_union_le _ _)).trans (add_le_add k1 k2)
  intro X hX
  simp only [mem_union, mem_ofPred_eq] at hX ⊢
  tauto

theorem Likely.and (h : H1Density f) {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : Likely f P)
    (hQ : Likely f Q) : Likely f fun n X => P n X ∧ Q n X := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (by simpa using hP.add hQ)
  have := sampleLaw_prob h n
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro X hX
  simp only [mem_union, mem_ofPred_eq] at hX ⊢
  tauto

/-! ### Runs -/

theorem harm_le (n : ℕ) : harm n ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [harm] using this

theorem runBound_le (hn : 1 ≤ n) (K : ℕ) :
    Real.exp K * runBound n K ≤ Real.exp (9 * Real.log n + 9 - K) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn'
  have h0 := harm_nonneg n
  have h1 := Real.pow_div_factorial_le_exp (x := 8 * harm n) (by positivity) K
  have h2 : Real.exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have h3 : Real.exp 2 ^ K ≤ 8 ^ K := by gcongr
  have h4 : Real.exp 2 ^ K = Real.exp (2*K) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h5 : harm n ^ K / K.factorial ≤ Real.exp (8 * harm n) * Real.exp (-(2*K)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), ← h4]
    calc harm n ^ K / K.factorial * Real.exp 2 ^ K ≤ harm n ^ K / K.factorial * 8 ^ K := by gcongr
      _ = (8 * harm n) ^ K / K.factorial := by rw [mul_pow]; ring
      _ ≤ _ := h1
  have h6 : (n:ℝ) + 1 ≤ Real.exp (Real.log n + 1) := by
    rw [Real.exp_add, Real.exp_log (by linarith)]
    nlinarith [Real.add_one_le_exp 1]
  calc Real.exp K * runBound n K = Real.exp K * ((n+1) * (harm n ^ K / K.factorial)) := by
        rw [runBound, mul_div_assoc]
    _ ≤ Real.exp K * (Real.exp (Real.log n + 1) * (Real.exp (8 * harm n) * Real.exp (-(2*K)))) := by
        gcongr
    _ = Real.exp (K + (Real.log n + 1 + (8 * harm n + -(2*K)))) := by simp only [Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [harm_le n])

/-- Every interval with ends in the grid that contains a run has a slope. -/
def NoRun (f : ℝ → ℝ) (K n : ℕ) (X : Fin n → ℝ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ n^2 → ∀ s : ℝ, s = 1 ∨ s = -1 → RunIn s K (i/(n^2:ℕ)) (j/(n^2:ℕ)) X →
    ∀ a : ℝ, 0 < a → ∫ x in (i/(n^2:ℕ) : ℝ)..(j/(n^2:ℕ)), f x = a * (j/(n^2:ℕ) - i/(n^2:ℕ)) →
      a * K / 2 < n * ∫ x in (i/(n^2:ℕ) : ℝ)..(j/(n^2:ℕ)), (f x - a)^2

theorem runs_rare (h : H1Density f) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n : ℝ) / Real.log n) atTop atTop) :
    Rare f fun n => NoRun f (K n) n := by
  let e (n : ℕ) : ℝ := Real.exp (K n) * runBound n (K n) + Real.exp (-((K n : ℝ)/2))
  have he0 (n) : 0 ≤ e n := by have := runBound_nonneg n (K n); positivity
  refine .of_bound (q := fun n => ((n^2+1:ℕ) * (n^2+1:ℕ) * 2 : ℕ) * e n)
    (show 0 ≤ 8 * (Real.exp 9 + 1) by positivity) ?_
    (.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (he0 n)) ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hN : (0:ℝ) < (n^2:ℕ) := by positivity
    let I : Finset ((ℕ × ℕ) × ℝ) :=
      (Finset.range (n^2+1) ×ˢ Finset.range (n^2+1)) ×ˢ {1, -1}
    let E (q : (ℕ × ℕ) × ℝ) : Set (Fin n → ℝ) := {X | q.1.1 < q.1.2 ∧
      RunIn q.2 (K n) (q.1.1/(n^2:ℕ)) (q.1.2/(n^2:ℕ)) X ∧
      ∃ a : ℝ, 0 < a ∧ ∫ x in (q.1.1/(n^2:ℕ) : ℝ)..(q.1.2/(n^2:ℕ)), f x =
          a * (q.1.2/(n^2:ℕ) - q.1.1/(n^2:ℕ)) ∧
        n * ∫ x in (q.1.1/(n^2:ℕ) : ℝ)..(q.1.2/(n^2:ℕ)), (f x - a)^2 ≤ a * K n / 2}
    have h1 : {X | ¬ NoRun f (K n) n X} ⊆ ⋃ q ∈ I, E q := by
      intro X hX
      simp only [NoRun, mem_ofPred_eq, not_forall, not_lt] at hX
      obtain ⟨i, j, hij, hj, s, hs, hr, a, ha, hm, hle⟩ := hX
      refine mem_iUnion₂.mpr ⟨((i, j), s), ?_, hij, hr, a, ha, hm, hle⟩
      simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨⟨by omega, by omega⟩, hs⟩
    have h2 : ∀ q ∈ I, sampleLaw f n (E q) ≤ ENNReal.ofReal (e n) := by
      intro q hq
      simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton] at hq
      by_cases hc : q.1.1 < q.1.2 ∧ ∃ a : ℝ, 0 < a ∧
          ∫ x in (q.1.1/(n^2:ℕ) : ℝ)..(q.1.2/(n^2:ℕ)), f x =
            a * (q.1.2/(n^2:ℕ) - q.1.1/(n^2:ℕ)) ∧
          n * ∫ x in (q.1.1/(n^2:ℕ) : ℝ)..(q.1.2/(n^2:ℕ)), (f x - a)^2 ≤ a * K n / 2
      · obtain ⟨h3, a, ha, hm, hle⟩ := hc
        refine (measure_mono (by rintro X ⟨-, h, -⟩; exact h)).trans (run_rare h ?_ (by positivity)
          (by gcongr) ?_ ha hm hle)
        · rcases hq.2 with h | h <;> rw [h] <;> norm_num
        · rw [div_le_one hN]; exact_mod_cast (by omega : q.1.2 ≤ n^2)
      · have : E q = ∅ := by
          ext X; simp only [E, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hX => hc ⟨hX.1, hX.2.2⟩
        rw [this, measure_empty]; exact zero_le
    calc _ ≤ ∑ q ∈ I, sampleLaw f n (E q) := (measure_mono h1).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _q ∈ I, ENNReal.ofReal (e n) := Finset.sum_le_sum h2
      _ = _ := by
        have hc : I.card = (n^2+1) * (n^2+1) * 2 := by
          simp only [I, Finset.card_product, Finset.card_range]
          rw [Finset.card_pair (by norm_num)]
        rw [Finset.sum_const, hc, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
  · -- the size of the bound
    filter_upwards [hK.eventually_ge_atTop 20, eventually_ge_atTop 3] with n h1 hn
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    rw [le_div_iff₀ hl] at h1
    have e5 : Real.exp (-(6 * Real.log n)) = ((n:ℝ)^6)⁻¹ := by
      rw [Real.exp_neg, show (6:ℝ) = (6:ℕ) by norm_num, Real.exp_natCast_mul,
        Real.exp_log (by linarith)]
    have h2 : e n ≤ (Real.exp 9 + 1) * ((n:ℝ)^6)⁻¹ := by
      rw [← e5, add_mul, one_mul, ← Real.exp_add]
      refine add_le_add ((runBound_le (by omega) _).trans (Real.exp_le_exp.mpr ?_))
        (Real.exp_le_exp.mpr ?_) <;> linarith
    have h3 : (((n^2+1) * (n^2+1) * 2 : ℕ) : ℝ) ≤ 8 * (n:ℝ)^4 := by
      push_cast; nlinarith [sq_nonneg ((n:ℝ)^2), sq_nonneg (n:ℝ), one_le_pow₀ (n := 2) (by linarith : (1:ℝ) ≤ n)]
    calc _ ≤ 8 * (n:ℝ)^4 * ((Real.exp 9 + 1) * ((n:ℝ)^6)⁻¹) :=
          mul_le_mul h3 h2 (he0 n) (by positivity)
      _ = _ := by field_simp

theorem runs_event (h : H1Density f) {K : ℕ → ℕ}
    (hK : Tendsto (fun n : ℕ => (K n : ℝ) / Real.log n) atTop atTop) :
    Likely f fun n => NoRun f (K n) n := (runs_rare h hK).likely

/-! ### The empirical masses -/

/-- The number of observations in [u,v]. -/
def cnt (X : Fin n → ℝ) (u v : ℝ) : ℝ := ∑ i, (Icc u v).indicator (fun _ => (1:ℝ)) (X i)

theorem cnt_eq (hn : 0 < n) (huv : u ≤ v) : cnt X u v / n = upCdf X v - loCdf X u := by
  rw [upCdf, loCdf, ← sub_div, ← Finset.sum_sub_distrib, cnt]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [indicator_apply, mem_Icc]
  split_ifs <;> grind

theorem exp_sq {r : ℝ} (hr : |r| ≤ 1) : Real.exp r - 1 ≤ r + r^2 := by
  have := Real.abs_exp_sub_one_sub_id_le hr
  linarith [(abs_le.mp this).2]

/-- The exponential moment of a count, with a sign. -/
theorem cnt_moment (h : H1Density f) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {r : ℝ}
    (hr : |r| ≤ 1) (n : ℕ) : ∫⁻ X, ENNReal.ofReal (Real.exp (r * cnt X u v)) ∂sampleLaw f n ≤
      ENNReal.ofReal (Real.exp (n * (∫ x in u..v, f x) * (r + r^2))) := by
  have hp := h.prob
  set p := ∫ x in u..v, f x
  have hpm : (densLaw f).real (Icc u v) = p := by
    rw [measureReal_congr Ico_ae_eq_Icc.symm]; exact CLT.densLaw_mass h hu huv hv
  have hp0 : 0 ≤ p := hpm ▸ measureReal_nonneg
  let φ (t : ℝ) : ℝ := Real.exp (r * (Icc u v).indicator (fun _ => (1:ℝ)) t)
  have hφ (t) : φ t = 1 + (Icc u v).indicator (fun _ => Real.exp r - 1) t := by
    by_cases ht : t ∈ Icc u v <;> simp [φ, ht]
  have hφm : Measurable φ := by
    have : Measurable ((Icc u v).indicator fun _ : ℝ => (1:ℝ)) :=
      measurable_const.indicator measurableSet_Icc
    fun_prop
  have h1 : ∫⁻ t, ENNReal.ofReal (φ t) ∂densLaw f = ENNReal.ofReal (1 + p * (Real.exp r - 1)) := by
    have hi : Integrable ((Icc u v).indicator fun _ => Real.exp r - 1) (densLaw f) :=
      (integrable_const _).indicator measurableSet_Icc
    have hi' : Integrable φ (densLaw f) :=
      ((integrable_const 1).add hi).congr (ae_of_all _ fun t => (hφ t).symm)
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun t => (Real.exp_pos _).le)]
    simp only [hφ]
    rw [integral_add (integrable_const _) hi, integral_indicator_const _ measurableSet_Icc, hpm]
    simp
  have h2 (X : Fin n → ℝ) : ENNReal.ofReal (Real.exp (r * cnt X u v)) =
      ∏ i, ENNReal.ofReal (φ (X i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, cnt, Finset.mul_sum,
      Real.exp_sum]
  have e0 : sampleLaw f n = Measure.pi fun _ : Fin n => densLaw f := by unfold sampleLaw iidLaw; rfl
  simp only [h2]
  have hpos : 0 ≤ 1 + p * (Real.exp r - 1) := by
    have hp1 : p ≤ 1 := hpm ▸ measureReal_le_one
    nlinarith [Real.exp_pos r]
  rw [e0, lintegral_prod_coord fun _ => hφm.ennreal_ofReal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, h1, ← ENNReal.ofReal_pow hpos]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 + p * (Real.exp r - 1))^n ≤ (Real.exp (p * (r + r^2)))^n := by
        gcongr
        have := Real.add_one_le_exp (p * (r + r^2))
        have := mul_le_mul_of_nonneg_left (exp_sq hr) hp0
        linarith
    _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf

/-- The tail of a count on either side. -/
theorem cnt_tail (h : H1Density f) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hs : s = 1 ∨ s = -1)
    (hy : 0 < y) (n : ℕ) : sampleLaw f n {X | 2 * √(n * (∫ x in u..v, f x) * y) + 2 * y ≤
      s * (cnt X u v - n * ∫ x in u..v, f x)} ≤ ENNReal.ofReal (Real.exp (-y)) := by
  have hprob := sampleLaw_prob h n
  have hp0 : 0 ≤ ∫ x in u..v, f x := intervalIntegral.integral_nonneg huv fun x hx =>
    h.nonneg x ⟨hu.trans hx.1, hx.2.trans hv⟩
  set m := n * ∫ x in u..v, f x
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) hp0
  set T := 2 * √(m * y) + 2 * y
  have hs2 : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the choice of the exponent
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ m * r^2 - r * T ≤ -y := by
    rcases le_total m y with h1 | h1
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      have := Real.sqrt_nonneg (m*y); simp only [T]; linarith
    · have hm0 : 0 < m := hy.trans_le h1
      refine ⟨√(y/m), Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one hm0).mpr h1), ?_⟩
      have h2 : √(y/m)^2 = y/m := Real.sq_sqrt (by positivity)
      have h3 : √(y/m) * √(m*y) = y := by
        rw [← Real.sqrt_mul (by positivity), show y/m*(m*y) = y^2 by field_simp, Real.sqrt_sq hy.le]
      have h4 : m * (y/m) = y := by field_simp
      have h5 := Real.sqrt_nonneg (y/m)
      simp only [T]; rw [h2, h4]; nlinarith
  have hmom := cnt_moment h hu huv hv (r := s*r) (by rw [abs_mul, hsa, abs_of_nonneg hr0]; linarith) n
  have hsub : {X : Fin n → ℝ | T ≤ s * (cnt X u v - m)} ⊆
      {X | ENNReal.ofReal (Real.exp (r*T + s*r*m)) ≤ ENNReal.ofReal (Real.exp (s*r*cnt X u v))} := by
    intro X (hX : T ≤ _)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left hX hr0]
  have hme : AEMeasurable (fun X : Fin n → ℝ => ENNReal.ofReal (Real.exp (s*r*cnt X u v)))
      (sampleLaw f n) := by
    have h1 : Measurable fun X : Fin n → ℝ => cnt X u v :=
      Finset.measurable_fun_sum _ fun i _ =>
        (measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply i)
    exact (by fun_prop : Measurable _).aemeasurable
  have h3 := (meas_ge_le_lintegral_div hme (ENNReal.ofReal_pos.mpr (Real.exp_pos (r*T + s*r*m))).ne'
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hmom _)
  refine (measure_mono hsub).trans (h3.trans ?_)
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have : m * (s*r + (s*r)^2) - (r*T + s*r*m) = m * r^2 - r*T := by rw [mul_pow, hs2]; ring
  linarith

/-- The errors of all intervals with ends in the grid. -/
def GridErr (f : ℝ → ℝ) (n : ℕ) (X : Fin n → ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ n^2 →
    |cnt X (i/(n^2:ℕ)) (j/(n^2:ℕ)) - n * ∫ x in (i/(n^2:ℕ) : ℝ)..(j/(n^2:ℕ)), f x| ≤
      2 * √(n * (∫ x in (i/(n^2:ℕ) : ℝ)..(j/(n^2:ℕ)), f x) * (6 * Real.log n)) + 12 * Real.log n

theorem gridErr_rare (h : H1Density f) : Rare f fun n => GridErr f n := by
  refine .of_bound (q := fun n => ((n^2+1:ℕ) * (n^2+1:ℕ) * 2 : ℕ) * Real.exp (-(6 * Real.log n)))
    (show (0:ℝ) ≤ 8 by norm_num) ?_ (.of_forall fun n => by positivity) ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hN : (0:ℝ) < (n^2:ℕ) := by positivity
    let I : Finset ((ℕ × ℕ) × ℝ) :=
      (Finset.range (n^2+1) ×ˢ Finset.range (n^2+1)) ×ˢ {1, -1}
    let E (q : (ℕ × ℕ) × ℝ) : Set (Fin n → ℝ) := {X | q.1.1 ≤ q.1.2 ∧
      2 * √(n * (∫ x in (q.1.1/(n^2:ℕ) : ℝ)..(q.1.2/(n^2:ℕ)), f x) * (6 * Real.log n)) +
        2 * (6 * Real.log n) ≤ q.2 * (cnt X (q.1.1/(n^2:ℕ)) (q.1.2/(n^2:ℕ)) -
          n * ∫ x in (q.1.1/(n^2:ℕ) : ℝ)..(q.1.2/(n^2:ℕ)), f x)}
    have h1 : {X | ¬ GridErr f n X} ⊆ ⋃ q ∈ I, E q := by
      intro X hX
      simp only [GridErr, mem_ofPred_eq, not_forall, not_le] at hX
      obtain ⟨i, j, hij, hj, hlt⟩ := hX
      have hI : ∀ s : ℝ, s = 1 ∨ s = -1 → ((i, j), s) ∈ I := fun s hs => by
        simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨⟨by omega, by omega⟩, hs⟩
      rcases lt_abs.mp hlt with h3 | h3
      · exact mem_iUnion₂.mpr ⟨((i, j), 1), hI 1 (.inl rfl), hij, by linarith⟩
      · exact mem_iUnion₂.mpr ⟨((i, j), -1), hI (-1) (.inr rfl), hij, by linarith⟩
    have h2 : ∀ q ∈ I, sampleLaw f n (E q) ≤ ENNReal.ofReal (Real.exp (-(6 * Real.log n))) := by
      intro q hq
      simp only [I, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton] at hq
      by_cases hc : q.1.1 ≤ q.1.2
      · have hv : (q.1.2:ℝ)/(n^2:ℕ) ≤ 1 := by
          rw [div_le_one hN]; exact_mod_cast (by omega : q.1.2 ≤ n^2)
        exact (measure_mono (by rintro X ⟨-, h⟩; exact h)).trans
          (cnt_tail (u := (q.1.1:ℝ)/(n^2:ℕ)) (v := (q.1.2:ℝ)/(n^2:ℕ)) h (by positivity)
            (by gcongr) hv hq.2 (by positivity) n)
      · have : E q = ∅ := by
          ext X; simp only [E, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hX => hc hX.1
        rw [this, measure_empty]; exact zero_le
    calc _ ≤ ∑ q ∈ I, sampleLaw f n (E q) := (measure_mono h1).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _q ∈ I, ENNReal.ofReal (Real.exp (-(6 * Real.log n))) := Finset.sum_le_sum h2
      _ = _ := by
        have hc : I.card = (n^2+1) * (n^2+1) * 2 := by
          simp only [I, Finset.card_product, Finset.card_range]
          rw [Finset.card_pair (by norm_num)]
        rw [Finset.sum_const, hc, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have e5 : Real.exp (-(6 * Real.log n)) = ((n:ℝ)^6)⁻¹ := by
      rw [Real.exp_neg, show (6:ℝ) = (6:ℕ) by norm_num, Real.exp_natCast_mul,
        Real.exp_log (by linarith)]
    have h3 : (((n^2+1) * (n^2+1) * 2 : ℕ) : ℝ) ≤ 8 * (n:ℝ)^4 := by
      push_cast; nlinarith [sq_nonneg ((n:ℝ)^2), sq_nonneg (n:ℝ), one_le_pow₀ (n := 2) (by linarith : (1:ℝ) ≤ n)]
    rw [e5]
    calc _ ≤ 8 * (n:ℝ)^4 * ((n:ℝ)^6)⁻¹ := by gcongr
      _ = _ := by field_simp

theorem gridErr_event (h : H1Density f) : Likely f fun n => GridErr f n := (gridErr_rare h).likely

/-- The bound for the error of an interval of mass p. -/
def errBound (n : ℕ) (p : ℝ) : ℝ := √(p * (Real.log n / n)) + Real.log n / n

set_option maxHeartbeats 1000000 in
/-- **All intervals at once.** -/
theorem GridErr.gapErr (h : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M)
    (hn : 3 ≤ n) (hX : GridErr f n X) (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ 1) :
    gapErr f X y z ≤ 40 * M * errBound n (∫ x in y..z, f x) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]; linarith [Real.exp_one_lt_d9]
  obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = ((n^2:ℕ):ℝ) := ⟨_, rfl⟩
  have hNe : N = (n:ℝ)^2 := by rw [hN']; push_cast; rfl
  have hN : 0 < N := by rw [hNe]; positivity
  set p := ∫ x in y..z, f x
  set ℓ := Real.log n / n
  have hℓ : 1/n ≤ ℓ := by simp only [ℓ]; gcongr
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  have hp : p = prim f z - prim f y := (prim_diff h hy hyz hz).symm
  have hP {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      0 ≤ prim f b - prim f a ∧ prim f b - prim f a ≤ M * (b-a) := by
    rw [prim_diff h ha hab hb]
    have hi : IntervalIntegrable f volume a b := (h1_contOn h |>.mono (by
      rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
    refine ⟨intervalIntegral.integral_nonneg hab fun x hx => h.nonneg x ⟨ha.trans hx.1,
      hx.2.trans hb⟩, ?_⟩
    refine (intervalIntegral.integral_mono_on hab hi intervalIntegrable_const (g := fun _ => M)
      fun x hx => hM x ⟨ha.trans hx.1, hx.2.trans hb⟩).trans_eq ?_
    simp; ring
  have hp0 : 0 ≤ p := hp ▸ (hP hy hyz hz).1
  have hE0 : ℓ ≤ errBound n p := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  -- a grid interval in terms of the walls
  have key (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n^2) (hd : |prim f (j/N) - prim f (i/N) - p| ≤ 4*M/N) :
      |upCdf X (j/N) - loCdf X (i/N) - p| ≤ 40 * M * errBound n p := by
    have h1 := hX i j hij hj
    rw [← hN'] at h1
    have hj1 : (j:ℝ)/N ≤ 1 := by rw [div_le_one hN]; rw [hN']; exact_mod_cast hj
    have hij' : (i:ℝ)/N ≤ j/N := by gcongr
    rw [← prim_diff h (by positivity) hij' hj1] at h1
    set p' := prim f (j/N) - prim f (i/N)
    have h2 := cnt_eq (X := X) (by omega : 0 < n) hij'
    rw [← h2]
    have h4 : 4*M/N ≤ 2*M*ℓ := by
      rw [hNe]
      calc 4*M/(n:ℝ)^2 = 4*M/n*(1/n) := by field_simp
        _ ≤ 2*M*ℓ := by
          refine mul_le_mul ?_ hℓ (by positivity) (by positivity)
          rw [div_le_iff₀ hn0]; nlinarith
    have h5 : p' ≤ p + 2*M*ℓ := by linarith [(abs_le.mp hd).2]
    have h6 : 0 ≤ p' := (hP (by positivity) hij' hj1).1
    have h7 : √(n * p' * (6 * Real.log n)) ≤ n * (3 * √(p*ℓ) + 4*M*ℓ) := by
      have e1 : n * p' * (6 * Real.log n) = (n:ℝ)^2 * (6 * (p' * ℓ)) := by
        simp only [ℓ]; field_simp
      rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]
      gcongr
      rw [Real.sqrt_le_left (by positivity)]
      have h8 := Real.sq_sqrt (show 0 ≤ p*ℓ by positivity)
      have h9 := Real.sqrt_nonneg (p*ℓ)
      have h10 : p'*ℓ ≤ p*ℓ + 2*M*ℓ^2 := by nlinarith
      have h11 : M*ℓ^2 ≤ M^2*ℓ^2 := by nlinarith [sq_nonneg ℓ, mul_nonneg (sub_nonneg.mpr hM1) (by positivity : 0 ≤ M*ℓ^2)]
      nlinarith [mul_nonneg h9 (by positivity : 0 ≤ M*ℓ)]
    have h8 : |cnt X (i/N) (j/N) / n - p'| ≤ 6 * √(p*ℓ) + 20*M*ℓ := by
      have e2 : cnt X (i/N) (j/N) / n - p' = (cnt X (i/N) (j/N) - n*p')/n := by field_simp
      rw [e2, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
      refine h1.trans ?_
      have e3 : Real.log n = n * ℓ := by simp only [ℓ]; field_simp
      have : n * ℓ ≤ n * (M * ℓ) := by gcongr; nlinarith
      nlinarith
    have h9 := Real.sqrt_nonneg (p*ℓ)
    calc _ ≤ |cnt X (i/N) (j/N) / n - p'| + |p' - p| := abs_sub_le _ _ _
      _ ≤ (6 * √(p*ℓ) + 20*M*ℓ) + 2*M*ℓ := add_le_add h8 (hd.trans h4)
      _ ≤ _ := by simp only [errBound]; nlinarith [mul_nonneg (sub_nonneg.mpr hM1) h9, mul_nonneg (by linarith : 0 ≤ M) h9, mul_nonneg (by linarith : 0 ≤ M) hℓ0.le]
  -- the outer interval
  set i := ⌊y*N⌋₊
  set j := ⌈z*N⌉₊
  have hi1 : (i:ℝ) ≤ y*N := Nat.floor_le (by positivity)
  have hi2 : y*N < i+1 := Nat.lt_floor_add_one _
  have hj1 : z*N ≤ j := Nat.le_ceil _
  have hj2 : (j:ℝ) < z*N+1 := Nat.ceil_lt_add_one (mul_nonneg (hy.trans hyz) hN.le)
  have hij : i ≤ j := by
    have : (i:ℝ) ≤ j := hi1.trans ((mul_le_mul_of_nonneg_right hyz hN.le).trans hj1)
    exact_mod_cast this
  have hjN : j ≤ n^2 := Nat.ceil_le.mpr (by rw [← hN']; nlinarith)
  have q1 : (i:ℝ)/N ≤ y := by rwa [div_le_iff₀ hN]
  have q2 : y ≤ i/N + 1/N := by rw [← add_div, le_div_iff₀ hN]; exact hi2.le
  have q3 : z ≤ j/N := by rwa [le_div_iff₀ hN]
  have q4 : (j:ℝ)/N ≤ z + 1/N := by rw [div_le_iff₀ hN, add_mul, one_div_mul_cancel hN.ne']; exact hj2.le
  have q5 : (j:ℝ)/N ≤ 1 := by rw [div_le_one hN]; rw [hN']; exact_mod_cast hjN
  have q6 : (0:ℝ) ≤ i/N := by positivity
  have a1 := hP q6 q1 (hyz.trans hz)
  have a2 := hP (hy.trans hyz) q3 q5
  have b1 : M*(y - i/N) ≤ M*(1/N) := by gcongr; linarith
  have b2 : M*(j/N - z) ≤ M*(1/N) := by gcongr; linarith
  have b3 : 0 ≤ M*(1/N) := by positivity
  have e4 : 4*M/N = 4*(M*(1/N)) := by ring
  have outer := key i j hij hjN (by
    rw [hp, e4, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
  have up : upCdf X z - loCdf X y ≤ p + 40 * M * errBound n p := by
    have := upCdf_mono X q3
    have := loCdf_mono X q1
    linarith [(abs_le.mp outer).2]
  -- the inner interval
  have lo : p - 40 * M * errBound n p ≤ loCdf X z - upCdf X y := by
    have hE : 0 ≤ errBound n p := hℓ0.le.trans hE0
    rcases lt_or_ge (z-y) (3/N) with hs | hs
    · have h1 : p ≤ M*(3/N) := by
        rw [hp]; refine (hP hy hyz hz).2.trans ?_
        gcongr
      have h2 : M*(3/N) ≤ M*ℓ := by
        gcongr
        rw [hNe]
        calc 3/(n:ℝ)^2 = 3/n*(1/n) := by field_simp
          _ ≤ 1*ℓ := mul_le_mul (by rw [div_le_one hn0]; exact hn') hℓ (by positivity) zero_le_one
          _ = ℓ := one_mul _
      have h3 : M*ℓ ≤ M*errBound n p := by gcongr
      have h5 : 0 ≤ loCdf X z - upCdf X y ∨ z = y := by
        rcases hyz.eq_or_lt with h | h
        · exact .inr h.symm
        · exact .inl (sub_nonneg.mpr (upCdf_le_loCdf X h))
      rcases h5 with h5 | rfl
      · nlinarith
      · -- one point
        have h6 : p = 0 := by simp [p]
        have h7 := cnt_eq (X := X) (by omega : 0 < n) (le_refl z)
        rw [h6] at up ⊢; linarith
    · have hs' : 3 ≤ z*N - y*N := by rw [← sub_mul]; rwa [div_le_iff₀ hN] at hs
      have k1 : i+1 ≤ j-1 := by
        have h1 : (i:ℝ) + 3 ≤ j := by linarith
        have h2 : i + 3 ≤ j := by exact_mod_cast h1
        omega
      have k2 : 1 ≤ j := by omega
      have r1 : ((i+1:ℕ):ℝ)/N = i/N + 1/N := by push_cast; ring
      have r2 : ((j-1:ℕ):ℝ)/N = j/N - 1/N := by rw [Nat.cast_sub k2]; push_cast; ring
      have r3 : y < ((i+1:ℕ):ℝ)/N := by rw [lt_div_iff₀ hN]; push_cast; exact hi2
      have r4 : ((j-1:ℕ):ℝ)/N < z := by
        rw [div_lt_iff₀ hN, Nat.cast_sub k2]; push_cast; linarith
      have r5 : ((i+1:ℕ):ℝ)/N ≤ ((j-1:ℕ):ℝ)/N := by gcongr
      have a1 := hP hy r3.le (r5.trans (r4.le.trans hz))
      have a2 := hP ((hy.trans r3.le).trans r5) r4.le hz
      have b1 : M*(((i+1:ℕ):ℝ)/N - y) ≤ M*(1/N) := by gcongr; linarith
      have b2 : M*(z - ((j-1:ℕ):ℝ)/N) ≤ M*(1/N) := by gcongr; linarith
      have inner := key (i+1) (j-1) k1 (by omega) (by
        rw [hp, e4, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
      have := upCdf_le_loCdf X r4
      have := upCdf_le_loCdf X r3
      linarith [(abs_le.mp inner).1]
  refine gapErr_le fun b c => ?_
  have c1 := loCdf_le_upCdf X z
  have c2 := loCdf_le_upCdf X y
  have e5 : gam f X b z - gam f X c y =
      ((if b then upCdf X z else loCdf X z) - if c then upCdf X y else loCdf X y) - p := by
    rw [hp]; simp only [gam]; ring
  rw [e5, abs_le]
  cases b <;> cases c <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> linarith

end OracleCount.StringSlope
