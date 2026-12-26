module

public import JumpRisk.Tree.Line
public import JumpRisk.Tree.Basic

/-! # Selection by a score with a price

The candidates g j have values in [0,B j]. The score is ∫g² minus twice the sample mean of g, plus
a price c j. `select_risk`: the mean squared error of the best score is at most three times the
error of any candidate, plus twice its price, plus a sum over all candidates. A term of this sum
is small if the price is large compared with D j/m, where D j is at least B j, the bound of the
reference and the bound of the density. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M B B₀ D c c₀ : ℝ} {P : Measure ℝ} {f g g₀ : ℝ → ℝ} {κ : Type*} [Fintype κ]

/-- A candidate: measurable, with values in [0,B], and zero outside of (0,1]. -/
structure Cand (B : ℝ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  le : ∀ x, g x ≤ B
  out : ∀ x, x ∉ Ioc (0:ℝ) 1 → g x = 0

theorem Box.cand (h : Box M P f) : Cand M f := ⟨h.meas, h.nonneg, h.le, h.out⟩

theorem Cand.abs_le (h : Cand B g) (x : ℝ) : |g x| ≤ B := by
  rw [abs_of_nonneg (h.nonneg x)]; exact h.le x

theorem Cand.integrable [IsProbabilityMeasure P] (h : Cand B g) : Integrable g P :=
  integrable_bdd h.meas h.abs_le

theorem Cand.mul (h : Cand B g) (h₀ : Cand B₀ g₀) :
    IntervalIntegrable (fun x => g x * g₀ x) volume 0 1 := by
  refine (intervalIntegrable_const (c := B * B₀)).mono_fun
    (h.meas.mul h₀.meas).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hB := (h.nonneg x).trans (h.le x)
  have hB₀ := (h₀.nonneg x).trans (h₀.le x)
  have := mul_le_mul (h.le x) (h₀.le x) (h₀.nonneg x) hB
  simpa [abs_of_nonneg, h.nonneg, h₀.nonneg, hB, hB₀] using this

theorem Cand.sq (h : Cand B g) : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 := by
  simpa only [pow_two] using h.mul h

theorem Cand.sq_sub (h : Cand B g) (h₀ : Cand B₀ g₀) :
    IntervalIntegrable (fun x => (g x - g₀ x) ^ 2) volume 0 1 := by
  have e : (fun x => (g x - g₀ x) ^ 2) = fun x => g x ^ 2 - 2 * (g x * g₀ x) + g₀ x ^ 2 := by
    ext x; ring
  rw [e]
  exact (h.sq.sub ((h.mul h₀).const_mul 2)).add h₀.sq

theorem Box.law_unit (h : Box M P f) {φ : ℝ → ℝ} (hφ : ∀ x, x ∉ Ioc (0:ℝ) 1 → φ x = 0) :
    ∫ x, φ x ∂P = ∫ x in (0:ℝ)..1, f x * φ x := by
  rw [h.law_integral hφ, intervalIntegral.integral_of_le zero_le_one]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [h.out x hx, zero_mul]).symm

theorem sqDist_expand (h : Box M P f) (hg : Cand B g) : sqDist g f =
    (∫ x in (0:ℝ)..1, g x ^ 2) - 2 * (∫ x, g x ∂P) + ∫ x in (0:ℝ)..1, f x ^ 2 := by
  have e : ∀ x, (g x - f x) ^ 2 = g x ^ 2 - 2 * (f x * g x) + f x ^ 2 := fun x => by ring
  rw [h.law_unit hg.out, sqDist]
  simp only [e]
  rw [intervalIntegral.integral_add (hg.sq.sub ((h.cand.mul hg).const_mul 2)) h.cand.sq,
    intervalIntegral.integral_sub hg.sq ((h.cand.mul hg).const_mul 2),
    intervalIntegral.integral_const_mul]

/-- The score of a candidate g with price c. -/
def score (g : ℝ → ℝ) (c : ℝ) (W : κ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, g x ^ 2) - 2 * emp W g + c

/-- The random part of the comparison of g with g₀, minus what the bound can pay for. -/
def dev (P : Measure ℝ) (f g g₀ : ℝ → ℝ) (c : ℝ) (W : κ → ℝ) : ℝ :=
  2 * ((emp W g - ∫ x, g x ∂P) - (emp W g₀ - ∫ x, g₀ x ∂P)) - (sqDist g f + sqDist g₀ f) / 2 - c

/-- **Selection, for every sample.** -/
theorem select_bound (h : Box M P f) (hg : Cand B g) (hg₀ : Cand B₀ g₀) (W : κ → ℝ)
    (hs : score g c W ≤ score g₀ c₀ W) :
    sqDist g f ≤ 3 * sqDist g₀ f + 2 * c₀ + 2 * dev P f g g₀ c W := by
  have e1 := sqDist_expand h hg
  have e2 := sqDist_expand h hg₀
  unfold score at hs
  unfold dev
  linarith

variable [Nonempty κ]

/-- **The mean of the random part**, bounded by an exponential moment. -/
theorem dev_mean (h : Box M P f) (hD : 0 < D) (hM : M ≤ D) (hg : Cand B g) (hB : B ≤ D)
    (hg₀ : Cand B₀ g₀) (hB₀ : B₀ ≤ D) (c : ℝ) : ∃ E : (κ → ℝ) → ℝ,
    (∀ W, 0 ≤ E W ∧ 2 * dev P f g g₀ c W ≤ E W) ∧ Integrable E (Measure.pi fun _ => P) ∧
    ∫ W, E W ∂Measure.pi (fun _ => P) ≤
      32 * D / Fintype.card κ * Real.exp (-(Fintype.card κ / (16 * D) * c)) := by
  have := h.prob
  have hc : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (Fintype.card κ : ℝ)
  let φ : ℝ → ℝ := fun x => (g x - g₀ x) / (8 * D)
  have hφ : Measurable φ := (hg.meas.sub hg₀.meas).div_const _
  have hb : ∀ x, |φ x| ≤ 1/2 := fun x => by
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * D), div_le_iff₀ (by positivity)]
    refine (abs_sub _ _).trans ?_
    linarith [hg.abs_le x, hg₀.abs_le x]
  have ho : ∀ x, x ∉ Ioc (0:ℝ) 1 → φ x ^ 2 = 0 := fun x hx => by
    simp [φ, hg.out x hx, hg₀.out x hx]
  set p := ∫ x, φ x ∂P with hp
  let K := Real.exp (-(m / (32 * D) * (sqDist g f + sqDist g₀ f)) - m / (16 * D) * c)
  have e1 : ∀ W : κ → ℝ, Real.exp (m / (16 * D) * dev P f g g₀ c W) =
      K * Real.exp (∑ i, (φ (W i) - p)) := fun W => by
    have e2 : p = ((∫ x, g x ∂P) - ∫ x, g₀ x ∂P) / (8 * D) := by
      rw [hp, integral_div, integral_sub hg.integrable hg₀.integrable]
    rw [← Real.exp_add, Finset.sum_sub_distrib, e2]
    simp only [φ, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    congr 1
    simp only [dev, emp]
    field_simp
    ring
  have hi : Integrable (fun W : κ → ℝ => Real.exp (∑ i, (φ (W i) - p)))
      (Measure.pi fun _ => P) := by
    simp only [Real.exp_sum]
    refine Integrable.fintype_prod (f := fun _ x => Real.exp (φ x - p)) fun _ =>
      integrable_bdd (B := Real.exp (1/2 - p)) (by fun_prop) fun x => ?_
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb x)).2])
  have q : ∫ x, φ x ^ 2 ∂P ≤ (sqDist g f + sqDist g₀ f) / (32 * D) := by
    have hd := hg.sq_sub h.cand
    have hd₀ := hg₀.sq_sub h.cand
    rw [h.law_unit ho, sqDist, sqDist, ← intervalIntegral.integral_add hd hd₀,
      ← intervalIntegral.integral_div]
    have hg1 : IntervalIntegrable (fun x => (g x - g₀ x) ^ 2 / 2 / (32 * D)) volume 0 1 :=
      ((hg.sq_sub hg₀).div_const _).div_const _
    have hle : ∀ x, f x * φ x ^ 2 ≤ (g x - g₀ x) ^ 2 / 2 / (32 * D) := fun x => by
      refine (mul_le_mul_of_nonneg_right ((h.le x).trans hM) (sq_nonneg (φ x))).trans_eq ?_
      simp only [φ, div_pow]; field_simp; ring
    refine intervalIntegral.integral_mono_on zero_le_one (hg1.mono_fun
      (h.meas.mul (hφ.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun x => ?_))
      ((hd.add hd₀).div_const _) fun x _ => (hle x).trans ?_
    · dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg x) (sq_nonneg _)),
        Real.norm_of_nonneg (by positivity)]
      exact hle x
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg ((g x - f x) + (g₀ x - f x))]
  refine ⟨fun W => 32 * D / m * Real.exp (m / (16 * D) * dev P f g g₀ c W), fun W =>
    ⟨by positivity, ?_⟩, ?_, ?_⟩
  · have h4 := Real.add_one_le_exp (m / (16 * D) * dev P f g g₀ c W)
    have h5 := mul_le_mul_of_nonneg_left ((lt_add_one _).le.trans h4)
      (by positivity : 0 ≤ 32 * D / m)
    refine le_trans (le_of_eq ?_) h5
    field_simp
    ring
  · simp only [e1]
    exact (hi.const_mul _).const_mul _
  · simp only [e1]
    rw [integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (exp_moment (ι := κ) hφ hb) (Real.exp_pos _).le).trans ?_) (by positivity)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have q' := mul_le_mul_of_nonneg_left q hc.le
    have e4 : m * ((sqDist g f + sqDist g₀ f) / (32 * D)) =
      m / (32 * D) * (sqDist g f + sqDist g₀ f) := by ring
    linarith

/-- **The risk of a selected candidate.** The sample W is independent of the candidates. -/
theorem select_risk (h : Box M P f) {τ : Type*} {S : Finset τ} {g : τ → ℝ → ℝ} {B D c : τ → ℝ}
    (hg : ∀ j, Cand (B j) (g j)) {i : τ} (hD : ∀ j, 0 < D j ∧ M ≤ D j ∧ B j ≤ D j ∧ B i ≤ D j)
    {s : (κ → ℝ) → τ} (hs : ∀ W, s W ∈ S ∧ score (g (s W)) (c (s W)) W ≤ score (g i) (c i) W) :
    ∫ W, sqDist (g (s W)) f ∂Measure.pi (fun _ => P) ≤ 3 * sqDist (g i) f + 2 * c i +
      ∑ j ∈ S, 32 * D j / Fintype.card κ *
        Real.exp (-(Fintype.card κ / (16 * D j) * c j)) := by
  have := h.prob
  choose E h1 h2 h3 using fun j => dev_mean (κ := κ) h (hD j).1 (hD j).2.1 (hg j) (hD j).2.2.1
    (hg i) (hD j).2.2.2 (c j)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sqDist_nonneg _ _)
    ((integrable_const (3 * sqDist (g i) f + 2 * c i)).add
      (integrable_finsetSum S fun j _ => h2 j)) (ae_of_all _ fun W => ?_)).trans ?_
  · have h4 := select_bound h (hg _) (hg i) W (hs W).2
    have h5 := Finset.single_le_sum (f := fun j => E j W) (fun j _ => (h1 j W).1) (hs W).1
    dsimp only [Pi.add_apply] at h5 ⊢
    linarith [(h1 (s W) W).2]
  · have e := integral_add (integrable_const (μ := Measure.pi fun _ : κ => P)
      (3 * sqDist (g i) f + 2 * c i)) (integrable_finsetSum S fun j _ => h2 j)
    simp only [Pi.add_apply] at e ⊢
    rw [e, integral_finsetSum _ fun j _ => h2 j]
    simp only [integral_const, probReal_univ, one_smul]
    exact add_le_add_right (Finset.sum_le_sum fun j _ => h3 j) _

end OracleCount.JumpRisk
