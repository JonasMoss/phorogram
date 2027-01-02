module

public import Count.Process

/-! The centered second and fourth moments come from shifting a single
summation index in the Poisson mass function. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount

private def Expect (r : ℝ≥0) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Integrable f (poissonMeasure r) ∧ (∫ n, f n ∂poissonMeasure r) = a

variable {r : ℝ≥0} {f g : ℕ → ℝ} {a b : ℝ}

private theorem Expect.sub (hf : Expect r f a) (hg : Expect r g b) :
    Expect r (fun n => f n - g n) (a-b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private theorem Expect.add (hf : Expect r f a) (hg : Expect r g b) :
    Expect r (fun n => f n + g n) (a+b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem Expect.mul (hf : Expect r f a) (c : ℝ) :
    Expect r (fun n => c * f n) (c*a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

private theorem Expect.const (r : ℝ≥0) (c : ℝ) : Expect r (fun _ => c) c :=
  ⟨integrable_const _, by simp⟩

private theorem Expect.eq (hf : Expect r f a) (hfg : ∀ n, f n = g n) (hab : a = b) :
    Expect r g b := by rwa [← funext hfg, ← hab]

private theorem Expect.shift (hf : Expect r (fun n => f (n+1)) a) :
    Expect r (fun n => (n:ℝ) * f n) (r*a) := by
  let p := fun n : ℕ => exp (-(r:ℝ)) * r ^ n / (n.factorial:ℝ)
  have he (n : ℕ) : p (n+1) * ((n+1:ℕ) : ℝ) = (r:ℝ) * p n := by
    unfold p
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hint : Integrable (fun n : ℕ => (n:ℝ)*f n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff, ← summable_nat_add_iff 1]
    convert ((integrable_poissonMeasure_iff.mp hf.1).mul_left (r:ℝ)) using 1
    funext n
    change p (n+1) * ‖((n+1:ℕ) : ℝ) * f (n+1)‖ = ↑r * (p n * ‖f (n+1)‖)
    rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), ← mul_assoc, he, mul_assoc]
  refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure' hint, (hasSum_integral_poissonMeasure hint).summable.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, smul_eq_mul]
  rw [← hf.2, integral_poissonMeasure' hf.1, ← tsum_mul_left]
  simp only [smul_eq_mul]
  apply tsum_congr
  intro n
  change p (n+1) * (((n+1:ℕ) : ℝ) * f (n+1)) = ↑r * (p n * f (n+1))
  rw [← mul_assoc, he, mul_assoc]

private theorem Expect.next (hf : Expect r f a) (h : Expect r (fun n => f (n+1)) b) :
    Expect r (fun n => ((n:ℝ)-r) * f n) ((r:ℝ)*b-(r:ℝ)*a) :=
  ((Expect.shift (f := f) h).sub (hf.mul r)).eq (by intro n; ring) rfl

private theorem centered_one (r : ℝ≥0) :
    Expect r (fun k : ℕ => (k:ℝ)-r) 0 :=
  ((Expect.const r 1).next (Expect.const r 1)).eq (by intro; ring) (by ring)

private theorem centered_two (r : ℝ≥0) :
    Expect r (fun k : ℕ => ((k:ℝ)-r)^2) r := by
  have h := centered_one r
  have h' := h.add (Expect.const r 1)
  exact (h.next (b := 1) (h'.eq (by intro; push_cast; ring) (by norm_num))).eq
    (by intro; ring) (by ring)

theorem poisson_centered (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k:ℝ)-r) (poissonMeasure r) ∧
    Integrable (fun k : ℕ => ((k:ℝ)-r)^2) (poissonMeasure r) ∧
    (∫ k, (k:ℝ)-r ∂poissonMeasure r) = 0 ∧ (∫ k, ((k:ℝ)-r)^2 ∂poissonMeasure r) = r :=
  ⟨(centered_one r).1, (centered_two r).1, (centered_one r).2, (centered_two r).2⟩

private theorem centered_three (r : ℝ≥0) :
    Expect r (fun k : ℕ => ((k:ℝ)-r)^3) r := by
  have h := centered_two r
  have h' := (h.add ((centered_one r).mul 2)).add (Expect.const r 1)
  exact (h.next (b := (r:ℝ)+1) (h'.eq (by intro; push_cast; ring) (by ring))).eq
    (by intro; ring) (by ring)

private theorem centered_four (r : ℝ≥0) :
    Expect r (fun k : ℕ => ((k:ℝ)-r)^4) (3 * (r:ℝ)^2 + r) := by
  have h := centered_three r
  have h' := ((h.add ((centered_two r).mul 3)).add ((centered_one r).mul 3)).add (Expect.const r 1)
  exact (h.next (b := 4*(r:ℝ)+1) (h'.eq (by intro; push_cast; ring) (by ring))).eq
    (by intro; ring) (by ring)

theorem poisson_centered_four (r : ℝ≥0) :
    Integrable (fun k : ℕ => ((k:ℝ)-r)^4) (poissonMeasure r) ∧
    (∫ k, ((k:ℝ)-r)^4 ∂poissonMeasure r) = 3*(r:ℝ)^2 + r :=
  centered_four r

/-- The fourth raw moment controls the total count in a terminal cell. -/
theorem poisson_four (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k:ℝ)^4) (poissonMeasure r) ∧
    (∫ k, (k:ℝ)^4 ∂poissonMeasure r) = (r:ℝ)^4 + 6*(r:ℝ)^3 + 7*(r:ℝ)^2 + r := by
  have h := (centered_four r).add ((centered_three r).mul (4*r))
  have h' := (h.add ((centered_two r).mul (6*(r:ℝ)^2))).add ((centered_one r).mul (4*(r:ℝ)^3))
  change Expect r (fun k : ℕ => (k:ℝ)^4) _
  exact (h'.add (Expect.const r ((r:ℝ)^4))).eq (by intro; ring) (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : ℝ} {τ : Ω → Finset ℝ}

private theorem Expect.transfer {X : Ω → ℕ} {Y : Ω → ℝ}
    (hf : Expect r f a) (hx : Measurable X) (hlaw : P.map X = poissonMeasure r)
    (hy : Y =ᵐ[P] f ∘ X) :
    Integrable Y P ∧ (∫ w, Y w ∂P) = a := by
  have hm : AEStronglyMeasurable f (P.map X) := (measurable_of_countable _).aestronglyMeasurable
  rw [integrable_congr hy, integral_congr_ae hy, ← integrable_map_measure hm hx.aemeasurable]
  change Integrable f (P.map X) ∧ (∫ w, f (X w) ∂P) = a
  rw [← integral_map hx.aemeasurable hm, hlaw]
  exact hf

/-- Unit-time left limit of the centered scaled Poisson process. -/
theorem MeshLaws.end_moments [IsProbabilityMeasure P] (h : MeshLaws P ε τ) :
    let Z := fun w => preState ε (τ w) 1
    Integrable Z P ∧ Integrable (fun w => Z w ^ 2) P ∧ Integrable (fun w => Z w ^ 4) P ∧
    (∫ w, Z w ∂P) = 0 ∧ (∫ w, Z w^2 ∂P) = 1 ∧ (∫ w, Z w^4 ∂P) ≤ 4 := by
  intro Z
  let r := cellRate ε 1 0
  let X := cellData τ 1 0
  have he := h.positive
  have hr : (r:ℝ) = 1 / ε^2 := by
    unfold r cellRate
    simp only [Nat.cast_one, one_mul]
    exact Real.coe_toNNReal _ (by positivity)
  have hae : Z =ᵐ[P] fun w => ε * ((X w:ℝ)-r) := by
    filter_upwards [h.interior, h.times] with w ht ht'
    have hs := cellData_sum Nat.zero_lt_one ht' 1
    simp only [Finset.sum_range_one, Nat.cast_one, div_one] at hs
    have hu : (X w:ℝ) = ∑ s ∈ τ w, if s < 1 then (1:ℝ) else 0 := by
      refine hs.trans (Finset.sum_congr rfl fun t hmem => ?_)
      simp only [ite_eq_left (ht' t hmem).2, ite_eq_left (ht t hmem).2]
    unfold Z preState
    rw [← hu, hr]
    field_simp
  have hm := h.measurable 1 0 Nat.zero_lt_one
  have hl := h.law 1 0 Nat.zero_lt_one
  have h1 := ((centered_one r).mul ε).transfer hm hl (Y := Z) hae
  have h2 := ((centered_two r).mul (ε^2)).transfer hm hl (Y := fun w => Z w ^ 2) (by
    filter_upwards [hae] with w hw
    simp only [hw, mul_pow, Function.comp_apply, X])
  have h4 := ((centered_four r).mul (ε^4)).transfer hm hl (Y := fun w => Z w ^ 4) (by
    filter_upwards [hae] with w hw
    simp only [hw, mul_pow, Function.comp_apply, X])
  refine ⟨h1.1, h2.1, h4.1, h1.2.trans (mul_zero _), ?_, ?_⟩
  · rw [h2.2, hr]
    field_simp
  · have heq : ε^4 * (3 * (1 / ε^2)^2 + 1 / ε^2) = 3 + ε^2 := by
      field_simp
    rw [h4.2, hr, heq]
    nlinarith [h.small]


end OracleCount
