module

public import CantorBins.StairClt
import Mathlib.Tactic

/-!
# The laws of the counts of a strictly increasing density near a staircase

`near_law`: for all large `n` and all strictly increasing densities `f` close enough to the
staircase `g`, both centred counts of `f` have nearly the law of the centred greatest count of `g`.
With the normal limit for `g` and the central limit theorem for its Rayleigh terms this gives
`staircase`: if all flat intervals have small probability, both laws are close to a normal law with
the variance `v q + (2 - π/2) (1 - q)`, where `1 - q` is the probability of the flat intervals.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins.Stair
open TameBins

variable {n : ℕ} {f g : ℝ → ℝ} {K : ℕ} {J : Fin K → Set ℝ} {δ ε : ℝ}

/-! ## Two samples and two counts -/

/-- The means of a bounded function of a count are close for close laws. -/
theorem count_mean {P Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {η : ℝ} (h : ∀ S, MeasurableSet S → |Q.real S - P.real S| ≤ η) {B : (Fin n → ℝ) → ℕ}
    (hB : Measurable B) (hn : ∀ X, B X ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (φ : ℕ → E) {C : ℝ} (hC : ∀ k, k ≤ n → ‖φ k‖ ≤ C) :
    ‖∫ X, φ (B X) ∂Q - ∫ X, φ (B X) ∂P‖ ≤ (n + 1) * (η * C) := by
  have e (R : Measure (Fin n → ℝ)) [IsProbabilityMeasure R] :
      ∫ X, φ (B X) ∂R = ∑ k ∈ Finset.range (n + 1), R.real (B ⁻¹' {k}) • φ k := by
    have h1 (X) : φ (B X) = ∑ k ∈ Finset.range (n + 1), (B ⁻¹' {k}).indicator (fun _ => φ k) X := by
      rw [Finset.sum_eq_single (B X)]
      · simp
      · intro k _ hk; exact indicator_of_notMem (by simpa using hk.symm) _
      · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hn X))) h
    simp only [h1]
    rw [integral_finsetSum _ fun k _ =>
      (integrable_const _).indicator (hB (measurableSet_singleton k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator (hB (measurableSet_singleton k)), setIntegral_const]
  rw [e Q, e P, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (η * C) fun k hk => ?_).trans
    (le_of_eq (by simp)))
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have h0 : 0 ≤ η := (abs_nonneg _).trans (h _ (hB (measurableSet_singleton k)))
  exact mul_le_mul (h _ (hB (measurableSet_singleton k)))
    (hC k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) (norm_nonneg _) h0

/-- Two counts that are close in `L²` have close centred laws. `V` is a bound for the second moment
of the second one. -/
theorem sq_close {P : Measure (Fin n → ℝ)} [IsProbabilityMeasure P] {U W : (Fin n → ℝ) → ℝ}
    (hU : MemLp U 2 P) (hW : MemLp W 2 P) {η V : ℝ} (h0 : 0 < η)
    (h : ∫ X, (U X - W X) ^ 2 ∂P ≤ η ^ 2) (hV : ∫ X, W X ^ 2 ∂P ≤ V) :
    (∀ t : ℝ, ‖charFun (P.map U) t - charFun (P.map W) t‖ ≤ |t| * η) ∧
      |(∫ x, x ^ 2 ∂P.map U) - ∫ x, x ^ 2 ∂P.map W| ≤ η * (η + 1 + V) := by
  have mU := hU.aestronglyMeasurable.aemeasurable
  have mW := hW.aestronglyMeasurable.aemeasurable
  have hD := hU.sub hW
  have iD : Integrable (fun X => (U X - W X) ^ 2) P := hD.integrable_sq
  have hV0 : 0 ≤ ∫ X, W X ^ 2 ∂P := integral_nonneg fun X => sq_nonneg _
  constructor
  · intro t
    have i {U : (Fin n → ℝ) → ℝ} (mU : AEMeasurable U P) :
        Integrable (fun X => Complex.exp (t * U X * Complex.I)) P :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    rw [charFun_apply_real, charFun_apply_real, integral_map mU (by fun_prop),
      integral_map mW (by fun_prop), ← integral_sub (i mU) (i mW)]
    -- the mean of `|U - W|`
    have h1 : ∫ X, |U X - W X| ∂P ≤ η := by
      have a1 : ∫ X, |U X - W X| ∂P ≤ ∫ X, (η / 2 + (U X - W X) ^ 2 / (2 * η)) ∂P := by
        refine integral_mono (hD.integrable one_le_two).abs
          ((integrable_const _).add (iD.div_const _)) fun X => ?_
        have : 0 ≤ (|U X - W X| - η) ^ 2 / (2 * η) := by positivity
        have e : (|U X - W X| - η) ^ 2 / (2 * η) =
            η / 2 + (U X - W X) ^ 2 / (2 * η) - |U X - W X| := by
          rw [← sq_abs (U X - W X)]; field_simp; ring
        simp only; linarith
      rw [integral_add (integrable_const _) (iD.div_const _)] at a1
      have a2 : (∫ X, (U X - W X) ^ 2 ∂P) / (2 * η) ≤ η / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [integral_const, probReal_univ, one_smul, integral_div (2 * η)] at a1
      linarith
    refine (norm_integral_le_of_norm_le ((hD.integrable one_le_two).abs.const_mul |t|)
      (ae_of_all _ fun X => ?_)).trans ?_
    · have e : Complex.exp (t * U X * Complex.I) - Complex.exp (t * W X * Complex.I) =
          Complex.exp (t * W X * Complex.I) *
            (Complex.exp (Complex.I * (t * (U X - W X) : ℝ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add]; congr 2
        · push_cast; ring
        · ring
      rw [e, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
      rw [Real.norm_eq_abs, abs_mul]; rfl
    · rw [integral_const_mul]; gcongr; exact h1
  · rw [integral_map mU (by fun_prop), integral_map mW (by fun_prop),
      ← integral_sub hU.integrable_sq hW.integrable_sq]
    have iB : Integrable (fun X => (1 + 1 / η) * (U X - W X) ^ 2 + η * W X ^ 2) P :=
      (iD.const_mul _).add (hW.integrable_sq.const_mul _)
    refine (Real.norm_eq_abs _).symm.le.trans ((norm_integral_le_of_norm_le iB
      (ae_of_all _ fun X => ?_)).trans ?_)
    · have e : U X ^ 2 - W X ^ 2 = (U X - W X) ^ 2 + 2 * (U X - W X) * W X := by ring
      have h1 : 0 ≤ (|U X - W X| - η * |W X|) ^ 2 / η := by positivity
      have h2 : (|U X - W X| - η * |W X|) ^ 2 / η =
          1 / η * (U X - W X) ^ 2 + η * W X ^ 2 - 2 * |U X - W X| * |W X| := by
        rw [← sq_abs (U X - W X), ← sq_abs (W X)]; field_simp; ring
      rw [Real.norm_eq_abs, e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_two]
      linarith
    · rw [integral_add (iD.const_mul _) (hW.integrable_sq.const_mul _), integral_const_mul,
        integral_const_mul]
      have a1 : (1 + 1 / η) * ∫ X, (U X - W X) ^ 2 ∂P ≤ (1 + 1 / η) * η ^ 2 := by gcongr
      have a2 : η * ∫ X, W X ^ 2 ∂P ≤ η * V := by gcongr
      have a3 : (1 + 1 / η) * η ^ 2 = η ^ 2 + η := by field_simp
      nlinarith

/-! ## The laws of the counts -/

/-- One count `T` of `f`, for one sample size. -/
theorem one_count (hf : NearTo g δ f) (hg : Density g) (hD : IsDomain g (Icc 0 1)) (hn : 0 < n)
    {T : ∀ {n : ℕ}, (Fin n → ℝ) → ℕ} (hT : AEMeasurable (T (n := n)) (samples f n))
    (hTn : ∀ X : Fin n → ℝ, T X ≤ n) {E : (Fin n → ℝ) → ℝ} (hE : MemLp E 2 (samples g n))
    {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hE2 : ∫ X, E X ^ 2 ∂samples g n ≤ e * n)
    (hδ : (n + 1) * (n * δ * n ^ 2) ≤ e) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S)
    (hS1 : (samples g n).real S ≤ e / n)
    (h : ∀ X ∉ S, (greatest g (Icc 0 1) X : ℝ) - E X ≤ T X ∧ T X ≤ greatest g (Icc 0 1) X)
    {η V : ℝ} (hη : 0 < η) (hη2 : 16 * e ≤ η ^ 2)
    (hV : ∫ X, centred (greatest g (Icc 0 1)) g n X ^ 2 ∂samples g n ≤ V) :
    (∀ t : ℝ, ‖charFun ((samples f n).map (centred T f n)) t -
      charFun ((samples g n).map (centred (greatest g (Icc 0 1)) g n)) t‖ ≤ e + |t| * η) ∧
    |(∫ x, x ^ 2 ∂(samples f n).map (centred T f n)) -
      ∫ x, x ^ 2 ∂(samples g n).map (centred (greatest g (Icc 0 1)) g n)| ≤
        e + η * (η + 1 + V) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hP := hg.prob_samples n
  have hQ := hf.density.prob_samples n
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hf.close 0 (by simp))
  set P := samples g n
  set Q := samples f n
  have hcl (S) (hS : MeasurableSet S) : |Q.real S - P.real S| ≤ n * δ :=
    close_laws n f g δ hf.density hg hf.domain hD hf.close S hS
  -- a measurable version of the count
  let B (X : Fin n → ℝ) : ℕ := min (hT.mk _ X) n
  have hB : Measurable B := hT.measurable_mk.min measurable_const
  have hBn (X) : B X ≤ n := min_le_right _ _
  have hBr (X) : (B X : ℝ) ≤ n := by exact_mod_cast hBn X
  have eQ : ∀ᵐ X ∂Q, T X = B X := hT.ae_eq_mk.mono fun X hX => by
    simp only [B]; rw [← hX, min_eq_left (hTn X)]
  have eP : ∀ᵐ X ∂P, T X = B X := (hf.ac hg hD n).ae_le eQ
  have hc : Measurable ((↑) : ℕ → ℝ) := measurable_of_countable _
  have hBm : Measurable fun X => (B X : ℝ) := hc.comp hB
  set N : (Fin n → ℝ) → ℝ := fun X => (greatest g (Icc 0 1) X : ℝ) with hN
  have hNm : AEMeasurable N P := hc.comp_aemeasurable (aemeasurable_greatest hg hD n)
  have hNn (X) : N X ≤ n := by simp only [N]; exact_mod_cast greatest_le _ _ _
  have hN0 (X) : 0 ≤ N X := Nat.cast_nonneg _
  have mB (R : Measure (Fin n → ℝ)) [IsProbabilityMeasure R] : MemLp (fun X => (B X : ℝ)) 2 R :=
    MemLp.of_bound hBm.aestronglyMeasurable n (ae_of_all _ fun X => by simpa using hBn X)
  have mN : MemLp N 2 P := MemLp.of_bound hNm.aestronglyMeasurable n
    (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (hN0 X)]; exact hNn X)
  have mD : MemLp (fun X => (B X : ℝ) - N X) 2 P := (mB P).sub mN
  -- the two counts are close in `L²`
  have h1 : ∫ X, ((B X : ℝ) - N X) ^ 2 ∂P ≤ 2 * e * n := by
    have a1 : ∫ X, ((B X : ℝ) - N X) ^ 2 ∂P ≤
        ∫ X, (E X ^ 2 + S.indicator (fun _ => (n : ℝ) ^ 2) X) ∂P := by
      refine integral_mono_ae mD.integrable_sq
        (hE.integrable_sq.add ((integrable_const _).indicator hS)) (eP.mono fun X hX => ?_)
      simp only
      by_cases hXS : X ∈ S
      · rw [indicator_of_mem hXS]
        have b1 : ((B X : ℝ) - N X) ^ 2 ≤ (n : ℝ) ^ 2 := by
          refine sq_le_sq' ?_ ?_ <;>
            linarith [hBr X, hNn X, hN0 X, (Nat.cast_nonneg (B X) : (0 : ℝ) ≤ B X)]
        nlinarith [sq_nonneg (E X)]
      · rw [indicator_of_notMem hXS, add_zero]
        obtain ⟨b1, b2⟩ := h X hXS
        rw [hX] at b1 b2
        have b2 : (B X : ℝ) ≤ N X := by simp only [N]; exact_mod_cast b2
        have b1 : N X - E X ≤ B X := b1
        refine sq_le_sq' ?_ ?_ <;> linarith
    rw [integral_add hE.integrable_sq ((integrable_const _).indicator hS), integral_indicator hS,
      setIntegral_const, smul_eq_mul] at a1
    have a2 : P.real S * (n : ℝ) ^ 2 ≤ e / n * (n : ℝ) ^ 2 := by gcongr
    have a3 : e / n * (n : ℝ) ^ 2 = e * n := by field_simp
    linarith
  -- the means
  set b := ∫ X, (B X : ℝ) ∂Q with hb
  set a := ∫ X, N X ∂P with ha
  have hb0 : 0 ≤ b := integral_nonneg fun X => Nat.cast_nonneg _
  have hbn : b ≤ n := by
    have := integral_mono ((mB Q).integrable one_le_two) (integrable_const (n : ℝ)) hBr
    simpa using this
  have small {C : ℝ} (hC : C ≤ n ^ 2) : (n + 1) * (n * δ * C) ≤ e := by
    refine le_trans ?_ hδ; gcongr
  have h2 : |b - ∫ X, (B X : ℝ) ∂P| ≤ e :=
    (count_mean hcl hB hBn (fun k : ℕ => (k : ℝ)) (C := n) fun k hk => by
      simpa using hk).trans (small (by nlinarith))
  have h3 : ((∫ X, (B X : ℝ) ∂P) - a) ^ 2 ≤ 2 * e * n := by
    rw [ha, ← integral_sub ((mB P).integrable one_le_two) (mN.integrable one_le_two)]
    have v1 := variance_nonneg (fun X => (B X : ℝ) - N X) P
    rw [variance_eq_sub mD] at v1
    simp only [Pi.pow_apply] at v1
    linarith
  have h4 : (b - a) ^ 2 ≤ 6 * e * n := by
    have c1 : (b - ∫ X, (B X : ℝ) ∂P) ^ 2 ≤ e ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have c2 : e ^ 2 ≤ e * n := by nlinarith
    nlinarith [sq_nonneg ((b - ∫ X, (B X : ℝ) ∂P) - ((∫ X, (B X : ℝ) ∂P) - a))]
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  let U (X : Fin n → ℝ) : ℝ := ((B X : ℝ) - b) / √n
  have mU (R : Measure (Fin n → ℝ)) [IsProbabilityMeasure R] : MemLp U 2 R := by
    refine (((mB R).sub (memLp_const b)).const_mul (√(n : ℝ))⁻¹).ae_eq (ae_of_all _ fun X => ?_)
    simp only [U, Pi.sub_apply]; rw [div_eq_inv_mul]
  have mW : MemLp (centred (greatest g (Icc 0 1)) g n) 2 P := by
    refine ((mN.sub (memLp_const a)).const_mul (√(n : ℝ))⁻¹).ae_eq (ae_of_all _ fun X => ?_)
    simp only [Pi.sub_apply]; rw [centred, div_eq_inv_mul]
  have h5 : ∫ X, (U X - centred (greatest g (Icc 0 1)) g n X) ^ 2 ∂P ≤ η ^ 2 := by
    have e1 (X) : (U X - centred (greatest g (Icc 0 1)) g n X) ^ 2 ≤
        2 / n * ((B X : ℝ) - N X) ^ 2 + 2 / n * (b - a) ^ 2 := by
      have : U X - centred (greatest g (Icc 0 1)) g n X = (((B X : ℝ) - N X) - (b - a)) / √n := by
        simp only [U, centred, N, ha]; rw [← sub_div]; congr 1; ring
      rw [this, div_pow, Real.sq_sqrt hn'.le, div_le_iff₀ hn']
      have e2 : (2 / n * ((B X : ℝ) - N X) ^ 2 + 2 / n * (b - a) ^ 2) * n =
          2 * ((B X : ℝ) - N X) ^ 2 + 2 * (b - a) ^ 2 := by field_simp
      rw [e2]; nlinarith [sq_nonneg (((B X : ℝ) - N X) + (b - a))]
    have i1 := (mD.integrable_sq.const_mul (2 / (n : ℝ))).add
      (integrable_const (μ := P) (2 / n * (b - a) ^ 2))
    refine (integral_mono ((mU P).sub mW).integrable_sq i1 e1).trans ?_
    have e3 : ∫ X, (2 / n * ((B X : ℝ) - N X) ^ 2 + 2 / n * (b - a) ^ 2) ∂P =
        2 / n * ∫ X, ((B X : ℝ) - N X) ^ 2 ∂P + 2 / n * (b - a) ^ 2 := by
      rw [integral_add (mD.integrable_sq.const_mul _) (integrable_const _), integral_const_mul]
      simp
    refine (le_of_eq e3).trans (le_trans ?_ hη2)
    have e4 : 2 / (n : ℝ) * ∫ X, ((B X : ℝ) - N X) ^ 2 ∂P ≤ 2 / n * (2 * e * n) := by gcongr
    have e5 : 2 / (n : ℝ) * (b - a) ^ 2 ≤ 2 / n * (6 * e * n) := by gcongr
    have e6 : 2 / (n : ℝ) * (2 * e * n) + 2 / n * (6 * e * n) = 16 * e := by field_simp; ring
    linarith
  obtain ⟨k1, k2⟩ := sq_close (mU P) mW hη h5 hV
  -- the law of the count under `f`
  have e0 : ∫ X, (T X : ℝ) ∂Q = b := integral_congr_ae (eQ.mono fun X hX => by simp only [hX])
  have eU : (samples f n).map (centred T f n) = Q.map U := by
    refine Measure.map_congr (eQ.mono fun X hX => ?_)
    simp only [U, centred]; rw [hX, e0]
  have mUm : Measurable U := (hBm.sub_const _).div_const _
  rw [eU]
  constructor
  · intro t
    have k3 : ‖charFun (Q.map U) t - charFun (P.map U) t‖ ≤ e := by
      rw [charFun_apply_real, charFun_apply_real, integral_map mUm.aemeasurable (by fun_prop),
        integral_map mUm.aemeasurable (by fun_prop)]
      exact (count_mean hcl hB hBn (fun k : ℕ =>
        Complex.exp (t * (((k : ℝ) - b) / √n : ℝ) * Complex.I)) (C := 1) fun k _ => by
          rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]).trans (small (by nlinarith))
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add k3 (k1 t))
  · have k3 : |(∫ x, x ^ 2 ∂Q.map U) - ∫ x, x ^ 2 ∂P.map U| ≤ e := by
      rw [integral_map mUm.aemeasurable (by fun_prop), integral_map mUm.aemeasurable (by fun_prop)]
      exact (count_mean hcl hB hBn (fun k : ℕ => (((k : ℝ) - b) / √n) ^ 2) (C := n) fun k hk => by
        rw [Real.norm_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt hn'.le, div_le_iff₀ hn', ← sq]
        have : (k : ℝ) ≤ n := by exact_mod_cast hk
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        refine sq_le_sq' ?_ ?_ <;> linarith).trans (small (by nlinarith))
    exact (abs_sub_le _ _ _).trans (add_le_add k3 k2)

/-- **The laws of both counts of `f` are close to the law of the greatest count of `g`**, for every
strictly increasing density `f` close enough to `g`. -/
theorem near_law (hg : Shape g) (hD : IsDomain g (Icc 0 1)) (hc : NoCritical g) (hJ : Flats g J)
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ f, NearTo g δ f →
      Stage ε ((samples f n).map (centred (least f (Icc 0 1)) f n))
        ((samples g n).map (centred (greatest g (Icc 0 1)) g n)) ∧
      Stage ε ((samples f n).map (centred (greatest f (Icc 0 1)) f n))
        ((samples g n).map (centred (greatest g (Icc 0 1)) g n)) := by
  have hd := hg.density
  have hL := (hasNormalLimit hg hD hc K J hJ).2.2 _ (continuous_pow 2) ⟨1, fun z => by simp⟩
  set M := ∫ z, z ^ 2 ∂(limitLaw (limitVar * (slopeMass g).toNNReal) K).map fun z =>
        z.1 + ∑ k, √((law g).real (J k)) * (z.2 k - √(Real.pi / 2))
  have hM : 0 ≤ M := integral_nonneg fun z => sq_nonneg z
  let η : ℝ := min 1 (min (ε ^ 2 / 2) (ε / (2 * (M + 3))))
  have hη : 0 < η := by positivity
  let e : ℝ := min 1 (min (η ^ 2 / 16) (ε / 2))
  have he : 0 < e := by positivity
  filter_upwards [stair_error hg hD hc hJ he, eventually_gt_atTop 0,
    hL.eventually_lt_const (lt_add_one M)] with n ⟨E, e1, e2, e3⟩ hn hV
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨δ, d0, d1, h1⟩ := e3 (e / n) (by positivity)
  let c : ℝ := (n + 1) * (n * n ^ 2)
  have hc0 : 0 < c := by positivity
  refine ⟨min δ (e / c), lt_min d0 (by positivity), (min_le_left _ _).trans d1, fun f hf => ?_⟩
  obtain ⟨S, s1, s2, s3⟩ := h1 f (hf.weaken (min_le_left _ _))
  have hδ : ((n : ℝ) + 1) * (n * min δ (e / c) * n ^ 2) ≤ e := by
    calc _ = c * min δ (e / c) := by simp only [c]; ring
      _ ≤ c * (e / c) := by gcongr; exact min_le_right _ _
      _ = e := by field_simp
  have hη16 : 16 * e ≤ η ^ 2 := by
    have : e ≤ η ^ 2 / 16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hee : e ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have fin {μ ν : Measure ℝ} (h : (∀ t : ℝ, ‖charFun μ t - charFun ν t‖ ≤ e + |t| * η) ∧
      |(∫ x, x ^ 2 ∂μ) - ∫ x, x ^ 2 ∂ν| ≤ e + η * (η + 1 + (M + 1))) : Stage ε μ ν := by
    refine ⟨fun t ht => (h.1 t).trans ?_, h.2.trans ?_⟩
    · have : |t| * η ≤ 1 / ε * (ε ^ 2 / 2) := by
        gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      have : 1 / ε * (ε ^ 2 / 2) = ε / 2 := by field_simp
      linarith
    · have a1 : η ≤ 1 := min_le_left _ _
      have a2 : η ≤ ε / (2 * (M + 3)) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at a2
      nlinarith
  have ex (X : Fin n → ℝ) (hX : ∀ i, X i ∈ Icc (0 : ℝ) 1) :
      least f (Icc 0 1) X ≤ greatest f (Icc 0 1) X := by
    obtain ⟨c, hc⟩ := best_nonempty hf.density hf.domain hX
    exact (least_le hc).trans (le_greatest hc)
  have lo (X : Fin n → ℝ) : least f (Icc 0 1) X ≤ n := by
    rcases (best f (Icc 0 1) X).eq_empty_or_nonempty with h | ⟨c, h⟩
    · simp [least, h]
    · exact (least_le h).trans (best_length h)
  refine ⟨fin (one_count hf hd hD hn (T := least f (Icc 0 1))
    (aemeasurable_least hf.density hf.domain n) lo e1 he (min_le_left _ _) e2 hδ s1 s2
    (fun X hX => ⟨(s3 X hX).2.1, (ex X (s3 X hX).1).trans (s3 X hX).2.2⟩) hη hη16 hV.le),
    fin (one_count hf hd hD hn (T := greatest f (Icc 0 1))
    (aemeasurable_greatest hf.density hf.domain n) (greatest_le _ _) e1 he (min_le_left _ _) e2 hδ
    s1 s2 (fun X hX => ⟨(s3 X hX).2.1.trans ?_, (s3 X hX).2.2⟩) hη hη16 hV.le)⟩
  exact_mod_cast ex X (s3 X hX).1

end CantorBins.Stair
