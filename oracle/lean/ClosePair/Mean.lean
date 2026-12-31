import ClosePair.Bins
import Mathlib.Tactic

/-! The mean of the common bound for three bins. -/
open MeasureTheory Set Filter Finset
noncomputable section
namespace OracleCount.ClosePair
open GeneralPilot FactorFour Penalised
variable {n : ℕ} {f : ℝ → ℝ} {w c : ℝ}

theorem sum_int {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {g : ι → Ω → ℝ} {b : ℝ} (h : ∀ i ∈ s, Integrable (g i) μ ∧ ∫ x, g i x ∂μ ≤ b) :
    Integrable (fun x => ∑ i ∈ s, g i x) μ ∧ ∫ x, ∑ i ∈ s, g i x ∂μ ≤ #s * b := by
  refine ⟨integrable_finsetSum _ fun i hi => (h i hi).1, ?_⟩
  rw [integral_finsetSum _ fun i hi => (h i hi).1, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2

theorem sum_int' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset (Fin n))
    {g : Fin n → Ω → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Integrable (g i) μ ∧ ∫ x, g i x ∂μ ≤ b) :
    Integrable (fun x => ∑ i ∈ s, g i x) μ ∧ ∫ x, ∑ i ∈ s, g i x ∂μ ≤ n * b := by
  refine ⟨(sum_int s h).1, (sum_int s h).2.trans ?_⟩
  gcongr
  simpa using card_le_univ s

section
variable [IsProbabilityMeasure (densLaw f)] {K : ℝ → ℝ} {b : ℝ}

theorem one_term (hK : Measurable K) (h0 : ∀ x, 0 ≤ K x) (hb : 0 ≤ b)
    (h1 : ∀ x, ∫⁻ y, ENNReal.ofReal (K (x-y)) ∂densLaw f ≤ ENNReal.ofReal b)
    {φ : (Fin n → ℝ) → ℝ} (hφ : Measurable φ)
    {m : Fin n} (hv : ∀ X y, φ (Function.update X m y) = φ X) :
    Integrable (fun X => K (φ X - X m)) (sampleLaw f n) ∧
      ∫ X, K (φ X - X m) ∂sampleLaw f n ≤ b := by
  have := more hK h0 hb zero_le_one h1 (G := fun _ => 1) measurable_const
    (fun _ => zero_le_one) hφ hv (fun _ _ => rfl) (integrable_const _) (by simp)
  simpa using this

theorem two_terms (hK : Measurable K) (h0 : ∀ x, 0 ≤ K x) (hb : 0 ≤ b)
    (h1 : ∀ x, ∫⁻ y, ENNReal.ofReal (K (x-y)) ∂densLaw f ≤ ENNReal.ofReal b)
    {φ : (Fin n → ℝ) → ℝ} (hφ : Measurable φ) {j m : Fin n} (hjm : j ≠ m)
    (hj : ∀ X y, φ (Function.update X j y) = φ X) (hm : ∀ X y, φ (Function.update X m y) = φ X) :
    Integrable (fun X => K (φ X - X j) * K (φ X - X m)) (sampleLaw f n) ∧
      ∫ X, K (φ X - X j) * K (φ X - X m) ∂sampleLaw f n ≤ b*b := by
  have := one_term hK h0 hb h1 hφ hj
  exact more hK h0 hb hb h1 (G := fun X => K (φ X - X j)) (by fun_prop) (fun _ => h0 _) hφ hm
    (fun X y => by simp only [hm, Function.update_of_ne hjm]) this.1 this.2
end

theorem bound_mean (hf : Density f) (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ 3/2) [NeZero n]
    (hn : 200 ≤ n) (hw : 0 < w) :
    Integrable (bound (n := n) f w) (sampleLaw f n) ∧
      ∫ X, bound (n := n) f w X ∂sampleLaw f n ≤ 1/(n^2*w) + 101 + 6/7*√(1/(n^2*w)) := by
  have := hf.prob
  have hn0 : 0 < n := by omega
  have hn' : (200:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hs := Real.sqrt_pos.mpr hp
  have hs2 : √(n:ℝ)*√n = n := Real.mul_self_sqrt hp.le
  let b : ℝ := 3/2*(4/√n)
  have hb : 0 ≤ b := by positivity
  have hbb : b*b = 36/n := by
    rw [show b*b = 36/(√n*√n) by unfold b; field_simp; ring, hs2]
  have h1 := h_law (f := f) hn0 (by norm_num) hM
  have hN := near_law (f := f) (r := 4*w) (by norm_num) hM
  have E1 (c : ℝ) : Integrable (edge (n := n) c) (sampleLaw f n) ∧
      ∫ X, edge (n := n) c X ∂sampleLaw f n ≤ n*b :=
    sum_int' _ hb fun i _ => one_term (φ := fun _ => c) h_meas h_nonneg hb h1 measurable_const
      fun _ _ => rfl
  have E2 (c : ℝ) : Integrable (edges (n := n) c) (sampleLaw f n) ∧
      ∫ X, edges (n := n) c X ∂sampleLaw f n ≤ n*(n*(b*b)) :=
    sum_int' _ (by positivity) fun i _ => sum_int' _ (by positivity) fun j hj =>
      two_terms (φ := fun _ => c) h_meas h_nonneg hb h1 measurable_const (ne_of_mem_erase hj).symm
      (fun _ _ => rfl) fun _ _ => rfl
  have E3 : Integrable (triples (n := n)) (sampleLaw f n) ∧
      ∫ X, triples (n := n) X ∂sampleLaw f n ≤ n*(n*(n*(b*b))) :=
    sum_int' _ (by positivity) fun i _ => sum_int' _ (by positivity) fun j hj =>
      sum_int' _ (by positivity) fun m hm =>
      two_terms (φ := fun X => X i) h_meas h_nonneg hb h1 (measurable_pi_apply i)
        (ne_of_mem_erase hm).symm
        (fun _ _ => Function.update_of_ne (ne_of_mem_erase hj).symm _ _)
        fun _ _ => Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hm)).symm _ _
  have E4 : Integrable (pairs (n := n) w) (sampleLaw f n) ∧
      ∫ X, pairs (n := n) w X ∂sampleLaw f n ≤ n*(n*(3/2*(2*(4*w)))) :=
    sum_int' _ (by positivity) fun i _ => sum_int' _ (by positivity) fun j hj =>
      one_term (φ := fun X => X i) (near_meas _) (near_nonneg _) (by positivity) hN
        (measurable_pi_apply i) fun _ _ => Function.update_of_ne (ne_of_mem_erase hj).symm _ _
  have E5 := disc_int hf n
  have E6 : ∫ X, discrepancy (densLaw f) X^2 ∂sampleLaw f n ≤ 1/(n:ℝ) :=
    discrepancy_second (n := n) (densLaw f)
  let A : ℝ := 1/(n^2*w)
  have hA : 0 < A := by positivity
  have i4 := E4.1.const_mul (3/2*A)
  have i3 := E3.1.const_mul (3/2*(1/(n:ℝ)^2))
  have ie (c) := ((E2 c).1.add ((E1 c).1.const_mul (1/√w))).const_mul (1/(n:ℝ)^2)
  have i5 := (E5.const_mul (n:ℝ)).const_mul 24
  have j1 := (integrable_const (μ := sampleLaw f n) A).add i4
  have j2 := j1.add i3
  have j3 := j2.add (ie 0)
  have j4 := j3.add (ie 1)
  have j5 := j4.add (integrable_const (μ := sampleLaw f n) (9/2:ℝ))
  refine ⟨j5.add i5, ?_⟩
  have e : ∫ X, bound (n := n) f w X ∂sampleLaw f n =
      A + 3/2*A*(∫ X, pairs (n := n) w X ∂sampleLaw f n) +
      3/2*(1/(n:ℝ)^2)*(∫ X, triples (n := n) X ∂sampleLaw f n) +
      1/(n:ℝ)^2*((∫ X, edges (n := n) 0 X ∂sampleLaw f n) + 1/√w*∫ X, edge (n := n) 0 X ∂sampleLaw f n) +
      1/(n:ℝ)^2*((∫ X, edges (n := n) 1 X ∂sampleLaw f n) + 1/√w*∫ X, edge (n := n) 1 X ∂sampleLaw f n) +
      9/2 + 24*(n*∫ X, discrepancy (densLaw f) X^2 ∂sampleLaw f n) := by
    have k (c) : ∫ X, 1/(n:ℝ)^2*(edges (n := n) c X + 1/√w*edge c X) ∂sampleLaw f n =
        1/(n:ℝ)^2*((∫ X, edges (n := n) c X ∂sampleLaw f n) +
          1/√w*∫ X, edge (n := n) c X ∂sampleLaw f n) := by
      rw [integral_const_mul, integral_add (E2 c).1 ((E1 c).1.const_mul _), integral_const_mul]
    refine (integral_add j5 i5).trans ?_
    rw [integral_const_mul, integral_const_mul]
    congr 1
    refine (integral_add j4 (integrable_const _)).trans ?_
    congr 1
    · refine (integral_add j3 (ie 1)).trans ?_
      congr 1
      · refine (integral_add j2 (ie 0)).trans ?_
        congr 1
        · refine (integral_add j1 i3).trans ?_
          rw [integral_const_mul]
          congr 1
          refine (integral_add (integrable_const _) i4).trans ?_
          rw [integral_const_mul]; simp
        · exact k 0
      · exact k 1
    · simp
  rw [e]
  have m1 (c) : 1/√w*(∫ X, edge (n := n) c X ∂sampleLaw f n) ≤ 1/√w*(n*b) := by
    gcongr; exact (E1 c).2
  have m2 (c) : 1/(n:ℝ)^2*((∫ X, edges (n := n) c X ∂sampleLaw f n) +
      1/√w*∫ X, edge (n := n) c X ∂sampleLaw f n) ≤ 1/(n:ℝ)^2*(n*(n*(b*b)) + 1/√w*(n*b)) := by
    gcongr
    exacts [(E2 c).2, (E1 c).2]
  have v1 : 1/(n:ℝ)^2*(n*(n*(b*b)) + 1/√w*(n*b)) = 36/n + √A*(6/√n) := by
    have : √A = 1/(n*√w) := by
      unfold A; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hp.le]
    rw [this, hbb]
    have hw' := Real.sqrt_pos.mpr hw
    unfold b; field_simp; ring
  have v2 : 3/2*(1/(n:ℝ)^2)*(∫ X, triples (n := n) X ∂sampleLaw f n) ≤ 54 := by
    refine (mul_le_mul_of_nonneg_left E3.2 (by positivity)).trans_eq ?_
    rw [hbb]; field_simp; norm_num
  have v3 : 3/2*A*(∫ X, pairs (n := n) w X ∂sampleLaw f n) ≤ 18 := by
    refine (mul_le_mul_of_nonneg_left E4.2 (by positivity)).trans_eq ?_
    unfold A; field_simp; norm_num
  have v4 : (n:ℝ)*∫ X, discrepancy (densLaw f) X^2 ∂sampleLaw f n ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left E6 hp.le).trans_eq (by field_simp)
  have v5 : 36/(n:ℝ) ≤ 36/200 := by gcongr
  have v6 : 6/√(n:ℝ) ≤ 3/7 := by
    have : (14:ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hs]; linarith
  have v7 := mul_le_mul_of_nonneg_left v6 (Real.sqrt_nonneg A)
  have a0 := m2 0
  have a1 := m2 1
  rw [v1] at a0 a1
  change _ ≤ A + 101 + 6/7*√A
  linarith

end OracleCount.ClosePair
