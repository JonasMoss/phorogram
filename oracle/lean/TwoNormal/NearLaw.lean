module

public import TwoNormal.NearDist
import Mathlib.Tactic

/-!
# The laws of the counts of all densities close to `g`

`nearLaw`: if all nearly full best cores of `g` have about `V` bins, both counts of the densities
close to `g` have nearly the law of `V`, and their gap is small. By `near_sq` the counts are close
to `V` in `L²` for samples from `g`, and samples from close densities have close laws. `one_law` is
`CantorBins.Stair.one_count` with `V` in place of the greatest count.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
namespace Near
open TameBins CantorBins
open CantorBins.Stair (count_mean sq_close)

variable {n : ℕ} {P Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- A measurable version of a count, for two samples. -/
theorem version (hac : P ≪ Q) {T : (Fin n → ℝ) → ℕ} (hT : AEMeasurable T Q) (hTn : ∀ X, T X ≤ n) :
    ∃ B : (Fin n → ℝ) → ℕ, Measurable B ∧ (∀ X, B X ≤ n) ∧ T =ᵐ[Q] B ∧ T =ᵐ[P] B := by
  have h : T =ᵐ[Q] fun X => min (hT.mk _ X) n := hT.ae_eq_mk.mono fun X hX => by
    simp only; rw [← hX, min_eq_left (hTn X)]
  exact ⟨_, hT.measurable_mk.min measurable_const, fun X => min_le_right _ _, h, hac.ae_le h⟩

/-- One count `T` that is close to `V` in `L²`, for one sample size. -/
theorem one_law {η' : ℝ} (hcl : ∀ S, MeasurableSet S → |Q.real S - P.real S| ≤ η')
    (hac : P ≪ Q) (hn : 0 < n) {T : (Fin n → ℝ) → ℕ} (hT : AEMeasurable T Q) (hTn : ∀ X, T X ≤ n)
    {V : (Fin n → ℝ) → ℝ} (mN : MemLp V 2 P) {e : ℝ} (he1 : e ≤ 1)
    (h1 : ∫ X, ((T X : ℝ) - V X) ^ 2 ∂P ≤ 2 * e * n)
    (hδ : (n + 1) * (η' * n ^ 2) ≤ e) {η B' : ℝ} (hη : 0 < η) (hη2 : 16 * e ≤ η ^ 2)
    (hV : ∫ X, ((V X - ∫ Y, V Y ∂P) / √n) ^ 2 ∂P ≤ B') :
    (∀ t : ℝ, ‖charFun (Q.map fun X => ((T X : ℝ) - ∫ Y, (T Y : ℝ) ∂Q) / √n) t -
      charFun (P.map fun X => (V X - ∫ Y, V Y ∂P) / √n) t‖ ≤ e + |t| * η) ∧
    |(∫ x, x ^ 2 ∂Q.map fun X => ((T X : ℝ) - ∫ Y, (T Y : ℝ) ∂Q) / √n) -
      ∫ x, x ^ 2 ∂P.map fun X => (V X - ∫ Y, V Y ∂P) / √n| ≤ e + η * (η + 1 + B') := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have h0' : 0 ≤ η' := (abs_nonneg _).trans (hcl ∅ .empty)
  have he : 0 ≤ e := le_trans (by positivity) hδ
  obtain ⟨B, hB, hBn, eQ, eP⟩ := version hac hT hTn
  have hBr (X) : (B X : ℝ) ≤ n := by exact_mod_cast hBn X
  have hBm : Measurable fun X => (B X : ℝ) := (measurable_of_countable _).comp hB
  have mB (R : Measure (Fin n → ℝ)) [IsProbabilityMeasure R] : MemLp (fun X => (B X : ℝ)) 2 R :=
    count_mem hB.aemeasurable hBn
  have mD : MemLp (fun X => (B X : ℝ) - V X) 2 P := (mB P).sub mN
  have h1 : ∫ X, ((B X : ℝ) - V X) ^ 2 ∂P ≤ 2 * e * n := by
    refine le_of_eq_of_le (integral_congr_ae (eP.mono fun X hX => ?_)) h1
    simp only [hX]
  -- the means
  set b := ∫ X, (B X : ℝ) ∂Q with hb
  set a := ∫ X, V X ∂P with ha
  have hb0 : 0 ≤ b := integral_nonneg fun X => Nat.cast_nonneg _
  have hbn : b ≤ n := by
    have := integral_mono ((mB Q).integrable one_le_two) (integrable_const (n : ℝ)) hBr
    simpa using this
  have small {C : ℝ} (hC : C ≤ n ^ 2) : (n + 1) * (η' * C) ≤ e := by
    refine le_trans ?_ hδ; gcongr
  have h2 : |b - ∫ X, (B X : ℝ) ∂P| ≤ e :=
    (count_mean hcl hB hBn (fun k : ℕ => (k : ℝ)) (C := n) fun k hk => by
      simpa using hk).trans (small (by nlinarith))
  have h3 : ((∫ X, (B X : ℝ) ∂P) - a) ^ 2 ≤ 2 * e * n := by
    rw [ha, ← integral_sub ((mB P).integrable one_le_two) (mN.integrable one_le_two)]
    have v1 := variance_nonneg (fun X => (B X : ℝ) - V X) P
    rw [variance_eq_sub mD] at v1
    simp only [Pi.pow_apply] at v1
    linarith
  have h4 : (b - a) ^ 2 ≤ 6 * e * n := by
    have c1 : (b - ∫ X, (B X : ℝ) ∂P) ^ 2 ≤ e ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have c2 : e ^ 2 ≤ e * n := by nlinarith
    nlinarith [sq_nonneg ((b - ∫ X, (B X : ℝ) ∂P) - ((∫ X, (B X : ℝ) ∂P) - a))]
  let U (X : Fin n → ℝ) : ℝ := ((B X : ℝ) - b) / √n
  let W (X : Fin n → ℝ) : ℝ := (V X - a) / √n
  have mU : MemLp U 2 P := by
    refine (((mB P).sub (memLp_const b)).const_mul (√(n : ℝ))⁻¹).ae_eq (ae_of_all _ fun X => ?_)
    simp only [U, Pi.sub_apply]; rw [div_eq_inv_mul]
  have mW : MemLp W 2 P := by
    refine ((mN.sub (memLp_const a)).const_mul (√(n : ℝ))⁻¹).ae_eq (ae_of_all _ fun X => ?_)
    simp only [W, Pi.sub_apply]; rw [div_eq_inv_mul]
  have h5 : ∫ X, (U X - W X) ^ 2 ∂P ≤ η ^ 2 := by
    have e1 (X) : (U X - W X) ^ 2 ≤ 2 / n * ((B X : ℝ) - V X) ^ 2 + 2 / n * (b - a) ^ 2 := by
      have : U X - W X = (((B X : ℝ) - V X) - (b - a)) / √n := by
        simp only [U, W]; rw [← sub_div]; congr 1; ring
      rw [this, div_pow, Real.sq_sqrt hn'.le, div_le_iff₀ hn']
      have e2 : (2 / n * ((B X : ℝ) - V X) ^ 2 + 2 / n * (b - a) ^ 2) * n =
          2 * ((B X : ℝ) - V X) ^ 2 + 2 * (b - a) ^ 2 := by field_simp
      rw [e2]; nlinarith [sq_nonneg (((B X : ℝ) - V X) + (b - a))]
    have i1 := (mD.integrable_sq.const_mul (2 / (n : ℝ))).add
      (integrable_const (μ := P) (2 / n * (b - a) ^ 2))
    refine (integral_mono (mU.sub mW).integrable_sq i1 e1).trans ?_
    have e3 : ∫ X, (2 / n * ((B X : ℝ) - V X) ^ 2 + 2 / n * (b - a) ^ 2) ∂P =
        2 / n * ∫ X, ((B X : ℝ) - V X) ^ 2 ∂P + 2 / n * (b - a) ^ 2 := by
      rw [integral_add (mD.integrable_sq.const_mul _) (integrable_const _), integral_const_mul]
      simp
    refine (le_of_eq e3).trans (le_trans ?_ hη2)
    have e4 : 2 / (n : ℝ) * ∫ X, ((B X : ℝ) - V X) ^ 2 ∂P ≤ 2 / n * (2 * e * n) := by gcongr
    have e5 : 2 / (n : ℝ) * (b - a) ^ 2 ≤ 2 / n * (6 * e * n) := by gcongr
    have e6 : 2 / (n : ℝ) * (2 * e * n) + 2 / n * (6 * e * n) = 16 * e := by field_simp; ring
    linarith
  obtain ⟨k1, k2⟩ := sq_close mU mW hη h5 hV
  -- the law of the count under `Q`
  have e0 : ∫ X, (T X : ℝ) ∂Q = b := integral_congr_ae (eQ.mono fun X hX => by simp only [hX])
  have eU : (Q.map fun X => ((T X : ℝ) - ∫ Y, (T Y : ℝ) ∂Q) / √n) = Q.map U := by
    refine Measure.map_congr (eQ.mono fun X hX => ?_)
    simp only [U]; rw [hX, e0]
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

/-- The mean square of the gap of two counts that are both close to `V`. -/
theorem one_gap {η' : ℝ} (hcl : ∀ S, MeasurableSet S → |Q.real S - P.real S| ≤ η')
    (hac : P ≪ Q) {T T' : (Fin n → ℝ) → ℕ} (hT : AEMeasurable T Q) (hT' : AEMeasurable T' Q)
    (h : ∀ X, T X ≤ T' X) (hTn : ∀ X, T' X ≤ n) {V : (Fin n → ℝ) → ℝ} (mN : MemLp V 2 P) {e : ℝ}
    (h1 : ∫ X, ((T X : ℝ) - V X) ^ 2 ∂P ≤ 2 * e * n)
    (h2 : ∫ X, ((T' X : ℝ) - V X) ^ 2 ∂P ≤ 2 * e * n) (hδ : (n + 1) * (η' * n ^ 2) ≤ e) :
    ∫ X, ((T' X : ℝ) - T X) ^ 2 ∂Q ≤ 8 * e * n + e := by
  obtain ⟨B, hB, hBn, eQ, eP⟩ := version hac (hT'.sub hT) (T := fun X => T' X - T X)
    fun X => (Nat.sub_le _ _).trans (hTn X)
  have e1 (X) : ((T' X - T X : ℕ) : ℝ) = (T' X : ℝ) - T X := Nat.cast_sub (h X)
  have k1 : ∫ X, ((T' X : ℝ) - T X) ^ 2 ∂Q = ∫ X, (B X : ℝ) ^ 2 ∂Q :=
    integral_congr_ae (eQ.mono fun X hX => by simp only at hX ⊢; rw [← hX, e1])
  have k2 : ∫ X, ((T' X : ℝ) - T X) ^ 2 ∂P = ∫ X, (B X : ℝ) ^ 2 ∂P :=
    integral_congr_ae (eP.mono fun X hX => by simp only at hX ⊢; rw [← hX, e1])
  have k3 := (count_mean hcl hB hBn (fun k : ℕ => (k : ℝ) ^ 2) (C := (n : ℝ) ^ 2) fun k hk => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk) 2).trans hδ
  have m1 : MemLp (fun X => (T X : ℝ) - V X) 2 P :=
    (count_mem (hT.mono_ac hac) fun X => (h X).trans (hTn X)).sub mN
  have m2 : MemLp (fun X => (T' X : ℝ) - V X) 2 P := (count_mem (hT'.mono_ac hac) hTn).sub mN
  have k4 : ∫ X, ((T' X : ℝ) - T X) ^ 2 ∂P ≤ ∫ X, (2 * ((T' X : ℝ) - V X) ^ 2 +
      2 * ((T X : ℝ) - V X) ^ 2) ∂P := by
    refine integral_mono (((count_mem (hT'.mono_ac hac) hTn).sub (count_mem (hT.mono_ac hac)
      fun X => (h X).trans (hTn X))).integrable_sq)
      ((m2.integrable_sq.const_mul 2).add (m1.integrable_sq.const_mul 2)) fun X => ?_
    simp only
    nlinarith [sq_nonneg (((T' X : ℝ) - V X) + ((T X : ℝ) - V X))]
  rw [integral_add (m2.integrable_sq.const_mul 2) (m1.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul] at k4
  rw [Real.norm_eq_abs] at k3
  linarith [(abs_le.1 k3).2]

end Near

open Near TameBins CantorBins in
/-- **From one density to its neighbours.** -/
theorem nearLaw : NearLaw := by
  intro ε B hε hB
  let η : ℝ := min 1 (min (ε ^ 2 / 2) (ε / (2 * (B + 2))))
  have hη : 0 < η := by positivity
  let e : ℝ := min 1 (min (η ^ 2 / 16) (ε / 9))
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have hη16 : 16 * e ≤ η ^ 2 := by
    have : e ≤ η ^ 2 / 16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hee : e ≤ ε / 9 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, he, fun g C n V hg hD hb hP hen hV hVB hF => ?_⟩
  have hd := hg.density
  have hn' : (0 : ℝ) < n := (one_div_pos.2 he).trans_le hen
  have hn : 0 < n := by exact_mod_cast hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ρ, r0, r1, h1⟩ := near_sq hd hD hP (fun x hx => (hb x hx).1) hn hV he hF
  let c : ℝ := (n + 1) * (n * n ^ 2)
  have hc0 : 0 < c := by positivity
  refine ⟨min ρ (e / c), lt_min r0 (by positivity), fun f hf => ?_⟩
  have hδ : ((n : ℝ) + 1) * (n * min ρ (e / c) * n ^ 2) ≤ e := by
    calc _ = c * min ρ (e / c) := by simp only [c]; ring
      _ ≤ c * (e / c) := by gcongr; exact min_le_right _ _
      _ = e := by field_simp
  have hf1 := weaken hf (min_le_left _ _)
  obtain ⟨s1, s2⟩ := h1 f hf1
  have hac := ac (weaken hf1 r1) hd hD (fun x hx => (hb x hx).1) n
  have hprob := hd.prob_samples n
  have hprob' := hf.density.prob_samples n
  have hcl := close_laws n f g _ hf.density hd hf.domain hD hf.close
  have gn := Stair.greatest_le (n := n) f (Icc 0 1)
  have ln (X : Fin n → ℝ) := (least_le_greatest f X).trans (gn X)
  have ml := aemeasurable_least hf.density hf.domain n
  have mg := aemeasurable_greatest hf.density hf.domain n
  have hVB' : ∫ X, ((V X - ∫ Y, V Y ∂samples g n) / √n) ^ 2 ∂samples g n ≤ B := by
    simp only [div_pow, Real.sq_sqrt hn'.le]
    rwa [integral_div, div_le_iff₀ hn']
  have fin {μ ν : Measure ℝ} (h : (∀ t : ℝ, ‖charFun μ t - charFun ν t‖ ≤ e + |t| * η) ∧
      |(∫ x, x ^ 2 ∂μ) - ∫ x, x ^ 2 ∂ν| ≤ e + η * (η + 1 + B)) : Stair.Stage ε μ ν := by
    refine ⟨fun t ht => (h.1 t).trans ?_, h.2.trans ?_⟩
    · have : |t| * η ≤ 1 / ε * (ε ^ 2 / 2) := by
        gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      have : 1 / ε * (ε ^ 2 / 2) = ε / 2 := by field_simp
      linarith
    · have a1 : η ≤ 1 := min_le_left _ _
      have a2 : η ≤ ε / (2 * (B + 2)) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at a2
      nlinarith
  refine ⟨fin (one_law hcl hac hn ml ln hV he1 s1 hδ hη hη16 hVB'),
    fin (one_law hcl hac hn mg gn hV he1 s2 hδ hη hη16 hVB'), ?_⟩
  refine (one_gap hcl hac ml mg (least_le_greatest f) gn hV s1 s2 hδ).trans ?_
  nlinarith

end TwoNormal
