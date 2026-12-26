module

public import RegularSecond.Sharp.Chaos

/-! # Bilinear sums and decoupling -/

open MeasureTheory Set Real
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {E ι κ : Type*} [MeasurableSpace E] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {μ : Measure E} [IsProbabilityMeasure μ] {σ : E → E}

omit [DecidableEq ι] [MeasurableSpace E] in
theorem hitCount_le_sq {g : E → ℝ} {A : Set E} (h : ∀ x ∈ A, 1 ≤ |g x|) (ω : ι → E) :
    hitCount A ω ≤ ∑ i, g (ω i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : ω i ∈ A
  · rw [indicator_of_mem hi, ← sq_abs]
    exact one_le_pow₀ (h _ hi)
  · rw [indicator_of_notMem hi]; positivity

theorem level_one (hσ : MeasurePreserving σ μ μ) {g : E → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ x, |g x| ≤ B) (hodd : ∀ x, g (σ x) = -g x) {q : ℝ}
    (hq : q ≤ μ.real {x | 1 ≤ |g x|}) (h1 : 1 ≤ Fintype.card ι * q) :
    √(Fintype.card ι * q) ≤ 4 * ∫ ω : ι → E, |∑ i, g (ω i)| ∂Measure.pi (fun _ => μ) := by
  have hA : MeasurableSet {x | 1 ≤ |g x|} := measurableSet_le measurable_const hg.abs
  have h2 := root_count (ι := ι) hA hq h1
  have h3 := root_le_integral_abs (ι := ι) hσ hg hB hodd
  have h4 : ∫ ω : ι → E, √(hitCount {x | 1 ≤ |g x|} ω) ∂Measure.pi (fun _ => μ) ≤
      ∫ ω : ι → E, √(∑ i, g (ω i) ^ 2) ∂Measure.pi (fun _ => μ) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sqrt_nonneg _)
      (integrable_of_bdd (by fun_prop) (B := √(∑ _i : ι, B ^ 2)) fun ω => ?_)
      (Filter.Eventually.of_forall fun ω => sqrt_le_sqrt (hitCount_le_sq (fun _ h => h) ω))
    rw [abs_of_nonneg (sqrt_nonneg _)]
    refine sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
  linarith

omit [MeasurableSpace E] [DecidableEq κ] in
/-- Cauchy–Schwarz against the indicator of the hits. -/
theorem hitCount_root_le {A : Set E} (ρ : κ → E) (u : κ → ℝ) :
    ∑ b, A.indicator (fun _ => (1:ℝ)) (ρ b) * |u b| ≤ √(hitCount A ρ) * √(∑ b, u b ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun b => A.indicator (fun _ => (1:ℝ)) (ρ b)) fun b => |u b|
  refine h.trans_eq ?_
  simp only [sq_abs, hitCount]
  congr 3 with b
  by_cases hb : ρ b ∈ A <;> simp [hb]

/-- The first level, for a fixed second half of the sample. -/
theorem root_slice (hσ : MeasurePreserving σ μ μ) {K : E → E → ℝ}
    (hK : Measurable fun p : E × E => K p.1 p.2) {B : ℝ} (hB : ∀ x y, |K x y| ≤ B)
    (h1 : ∀ x y, K (σ x) y = -K x y) {A : Set E}
    {q : ℝ} (hq : ∀ y ∈ A, q ≤ μ.real {x | 1 ≤ |K x y|}) (hq1 : 1 ≤ Fintype.card ι * q)
    (ρ : κ → E) : √(hitCount A ρ) * √(Fintype.card ι * q) ≤
      4 * ∫ ω : ι → E, √(∑ b, (∑ a, K (ω a) (ρ b)) ^ 2) ∂Measure.pi (fun _ => μ) := by
  set P := Measure.pi fun _ : ι => μ
  have mK1 (y : E) : Measurable fun x => K x y := hK.comp (measurable_id.prodMk measurable_const)
  have hB0 (ω : ι → E) (y : E) : |∑ a, K (ω a) y| ≤ Fintype.card ι * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hB _ _).trans_eq (by simp))
  have mS (b : κ) : Measurable fun ω : ι → E => ∑ a, K (ω a) (ρ b) :=
    Finset.measurable_sum _ fun a _ => (mK1 (ρ b)).comp (measurable_pi_apply a)
  rcases (hitCount_nonneg A ρ).eq_or_lt with h0 | h0
  · rw [← h0, sqrt_zero, zero_mul]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sqrt_nonneg _)
  have hh : 0 < √(hitCount A ρ) := sqrt_pos.mpr h0
  have i1 (b : κ) : Integrable (fun ω : ι → E => |∑ a, K (ω a) (ρ b)|) P :=
    integrable_of_bdd (mS b).abs fun ω => by
        rw [abs_abs]; exact hB0 ω (ρ b)
  have iT' : Integrable (fun ω : ι → E => √(∑ b, (∑ a, K (ω a) (ρ b)) ^ 2)) P := by
    refine integrable_of_bdd (Finset.measurable_sum _ fun b _ => (mS b).pow_const 2).sqrt
      (B := √(∑ _b : κ, (Fintype.card ι * B) ^ 2)) fun p => ?_
    rw [abs_of_nonneg (sqrt_nonneg _)]
    refine sqrt_le_sqrt (Finset.sum_le_sum fun b _ => ?_)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB0 _ _) 2
  have h3 : ∫ ω, ∑ b, A.indicator (fun _ => (1:ℝ)) (ρ b) * |∑ a, K (ω a) (ρ b)| ∂P ≤
      ∫ ω, √(hitCount A ρ) * √(∑ b, (∑ a, K (ω a) (ρ b)) ^ 2) ∂P :=
    integral_mono (integrable_finsetSum _ fun b _ => (i1 b).const_mul _)
      (iT'.const_mul _) fun ω => hitCount_root_le ρ fun b => ∑ a, K (ω a) (ρ b)
  rw [integral_finsetSum _ fun b _ => (i1 b).const_mul _, integral_const_mul] at h3
  simp only [integral_const_mul] at h3
  have h4 : hitCount A ρ * √(Fintype.card ι * q) ≤
      4 * ∑ b, A.indicator (fun _ => (1:ℝ)) (ρ b) * ∫ ω, |∑ a, K (ω a) (ρ b)| ∂P := by
    rw [hitCount, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : ρ b ∈ A
    · simp only [indicator_of_mem hb, one_mul]
      exact level_one hσ (mK1 (ρ b)) (fun x => hB x _) (fun x => h1 x _) (hq _ hb) hq1
    · simp [indicator_of_notMem hb]
  have h5 : √(hitCount A ρ) * (√(hitCount A ρ) * √(Fintype.card ι * q)) ≤
      √(hitCount A ρ) * (4 * ∫ ω, √(∑ b, (∑ a, K (ω a) (ρ b)) ^ 2) ∂P) := by
    rw [← mul_assoc, mul_self_sqrt h0.le]; linarith
  exact le_of_mul_le_mul_left h5 hh

/-- **Two levels.** An odd kernel of size one on a rectangle-like set. -/
theorem two_level (hσ : MeasurePreserving σ μ μ) {K : E → E → ℝ}
    (hK : Measurable fun p : E × E => K p.1 p.2) {B : ℝ} (hB : ∀ x y, |K x y| ≤ B)
    (h1 : ∀ x y, K (σ x) y = -K x y) (h2 : ∀ x y, K x (σ y) = -K x y) {A : Set E}
    (hA : MeasurableSet A) {q r : ℝ} (hq : ∀ y ∈ A, q ≤ μ.real {x | 1 ≤ |K x y|})
    (hr : r ≤ μ.real A) (hq1 : 1 ≤ Fintype.card ι * q) (hr1 : 1 ≤ Fintype.card κ * r) :
    √(Fintype.card ι * q) * √(Fintype.card κ * r) ≤
      16 * ∫ ω : ι → E, ∫ ρ : κ → E, |∑ a, ∑ b, K (ω a) (ρ b)|
        ∂Measure.pi (fun _ => μ) ∂Measure.pi (fun _ => μ) := by
  set P := Measure.pi fun _ : ι => μ
  set R := Measure.pi fun _ : κ => μ
  have mK (a : ι) (b : κ) : Measurable fun p : (ι → E) × (κ → E) => K (p.1 a) (p.2 b) :=
    hK.comp (g := fun p : E × E => K p.1 p.2) (f := fun p : (ι → E) × (κ → E) => (p.1 a, p.2 b))
      (((measurable_pi_apply a).comp measurable_fst).prodMk
        ((measurable_pi_apply b).comp measurable_snd))
  have mK2 (x : E) : Measurable fun y => K x y := hK.comp (measurable_const.prodMk measurable_id)
  have hB0 (ω : ι → E) (y : E) : |∑ a, K (ω a) y| ≤ Fintype.card ι * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hB _ _).trans_eq (by simp))
  -- the root of the sum of squares
  have mT : Measurable fun p : (ι → E) × (κ → E) => √(∑ b, (∑ a, K (p.1 a) (p.2 b)) ^ 2) :=
    (Finset.measurable_sum _ fun b _ =>
      (Finset.measurable_sum _ fun a _ => mK a b).pow_const 2).sqrt
  have iT : Integrable (fun p : (ι → E) × (κ → E) => √(∑ b, (∑ a, K (p.1 a) (p.2 b)) ^ 2))
      (P.prod R) := by
    refine integrable_of_bdd mT (B := √(∑ _b : κ, (Fintype.card ι * B) ^ 2)) fun p => ?_
    rw [abs_of_nonneg (sqrt_nonneg _)]
    refine sqrt_le_sqrt (Finset.sum_le_sum fun b _ => ?_)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB0 _ _) 2
  have iS : Integrable (fun p : (ι → E) × (κ → E) => |∑ a, ∑ b, K (p.1 a) (p.2 b)|)
      (P.prod R) := by
    refine integrable_of_bdd (Finset.measurable_sum _ fun a _ =>
      Finset.measurable_sum _ fun b _ => mK a b).abs
      (B := ∑ _a : ι, ∑ _b : κ, B) fun p => ?_
    rw [abs_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hB _ _))
  have s1 : ∫ ω, ∫ ρ, √(∑ b, (∑ a, K (ω a) (ρ b)) ^ 2) ∂R ∂P ≤
      2 * ∫ ω, ∫ ρ, |∑ a, ∑ b, K (ω a) (ρ b)| ∂R ∂P := by
    rw [← integral_const_mul]
    refine integral_mono iT.integral_prod_left (iS.integral_prod_left.const_mul 2) fun ω => ?_
    have := root_le_integral_abs (ι := κ) hσ (g := fun y => ∑ a, K (ω a) y)
      (Finset.measurable_sum _ fun a _ => mK2 (ω a)) (hB0 ω)
      fun x => by simp only [h2, Finset.sum_neg_distrib]
    refine this.trans_eq ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ρ => ?_)
    simp only
    rw [Finset.sum_comm]
  have s2 (ρ : κ → E) := root_slice (ι := ι) hσ hK hB h1 hq hq1 ρ
  have s3 : (∫ ρ, √(hitCount A ρ) ∂R) * √(Fintype.card ι * q) ≤
      4 * ∫ ω, ∫ ρ, √(∑ b, (∑ a, K (ω a) (ρ b)) ^ 2) ∂R ∂P := by
    rw [integral_integral_swap iT, ← integral_mul_const, ← integral_const_mul]
    refine integral_mono ((integrable_of_bdd (measurable_hitCount hA).sqrt (B := √(Fintype.card κ))
      fun ω => ?_).mul_const _) (iT.integral_prod_right.const_mul 4) s2
    rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_sqrt (hitCount_le A ω)
  have s4 := mul_le_mul_of_nonneg_right (root_count (ι := κ) hA hr hr1)
    (sqrt_nonneg (Fintype.card ι * q))
  rw [mul_comm]
  linarith

end OracleCount.RegularSecond
