module

public import JumpRisk.Tree.Line
public import JumpRisk.Tree.Basic

/-! # Selection by a score with a penalty per piece

The candidates g T have values in [0,M]. The score is ∫g² minus twice the sample mean of g, plus
32M/m for each piece. `select_bound`: the squared error of the best score is at most three times
the error of any candidate, plus its penalty, plus a sum of exponentials over all candidates.
`dev_mean`: the mean of each exponential is at most e^{-2 leaves}. So the sum is bounded. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M : ℝ} {f g g₀ : ℝ → ℝ} {κ : Type*} [Fintype κ]

/-- A candidate: measurable, with values in [0,M]. -/
structure Cand (M : ℝ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  le : ∀ x, g x ≤ M

theorem Box.cand (h : Box M f) : Cand M f := ⟨h.meas, h.nonneg, h.le⟩

theorem Cand.abs_le (h : Cand M g) (x : ℝ) : |g x| ≤ M := by
  rw [abs_of_nonneg (h.nonneg x)]; exact h.le x

theorem Cand.mul (h : Cand M g) (h₀ : Cand M g₀) :
    IntervalIntegrable (fun x => g x * g₀ x) volume 0 1 := by
  refine (intervalIntegrable_const (c := M * M)).mono_fun (h.meas.mul h₀.meas).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hM := (h.nonneg x).trans (h.le x)
  have := mul_le_mul (h.le x) (h₀.le x) (h₀.nonneg x) hM
  simpa [abs_of_nonneg, h.nonneg, h₀.nonneg, hM] using this

theorem Cand.sq (h : Cand M g) : IntervalIntegrable (fun x => g x ^ 2) volume 0 1 := by
  simpa only [pow_two] using h.mul h

theorem Box.law_unit (h : Box M f) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂densLaw f = ∫ x in (0:ℝ)..1, f x * φ x := by
  rw [h.law_integral, intervalIntegral.integral_of_le zero_le_one]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [h.out x hx, zero_mul]).symm

theorem sqDist_expand (h : Box M f) (hg : Cand M g) : sqDist g f =
    (∫ x in (0:ℝ)..1, g x ^ 2) - 2 * (∫ x, g x ∂densLaw f) + ∫ x in (0:ℝ)..1, f x ^ 2 := by
  have e : ∀ x, (g x - f x) ^ 2 = g x ^ 2 - 2 * (f x * g x) + f x ^ 2 := fun x => by ring
  rw [h.law_unit, sqDist]
  simp only [e]
  rw [intervalIntegral.integral_add (hg.sq.sub ((h.cand.mul hg).const_mul 2)) h.cand.sq,
    intervalIntegral.integral_sub hg.sq ((h.cand.mul hg).const_mul 2),
    intervalIntegral.integral_const_mul]

/-- The score of a candidate with L pieces. -/
def score (M : ℝ) (g : ℝ → ℝ) (L : ℕ) (Y : κ → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, g x ^ 2) - 2 * emp Y g + 32 * M / Fintype.card κ * L

/-- The random part of the comparison of g with g₀, minus what the bound can pay for. -/
def dev (M : ℝ) (f g g₀ : ℝ → ℝ) (L : ℕ) (Y : κ → ℝ) : ℝ :=
  2 * ((emp Y g - ∫ x, g x ∂densLaw f) - (emp Y g₀ - ∫ x, g₀ x ∂densLaw f)) -
    (sqDist g f + sqDist g₀ f) / 2 - 32 * M / Fintype.card κ * L

/-- The exponential of the scaled random part. -/
def edev (M : ℝ) (f g g₀ : ℝ → ℝ) (L : ℕ) (Y : κ → ℝ) : ℝ :=
  Real.exp (Fintype.card κ / (16 * M) * dev M f g g₀ L Y)

variable [Nonempty κ]

/-- **Selection, for every sample.** -/
theorem select_bound (h : Box M f) (hM : 0 < M) {g : Tree → ℝ → ℝ} (hg : ∀ T, Cand M (g T))
    {S : Finset Tree} {T T₀ : Tree} (hT : T ∈ S) (Y : κ → ℝ)
    (hs : score M (g T) T.leaves Y ≤ score M (g T₀) T₀.leaves Y) :
    sqDist (g T) f ≤ 3 * sqDist (g T₀) f + 64 * M / Fintype.card κ * T₀.leaves +
      32 * M / Fintype.card κ * ∑ T ∈ S, edev M f (g T) (g T₀) T.leaves Y := by
  have hc : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 := Finset.single_le_sum (f := fun T => edev M f (g T) (g T₀) T.leaves Y)
    (fun _ _ => (Real.exp_pos _).le) hT
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * M / Fintype.card κ)
  have h3 : 2 * dev M f (g T) (g T₀) T.leaves Y ≤
      32 * M / Fintype.card κ * edev M f (g T) (g T₀) T.leaves Y := by
    have h4 := Real.add_one_le_exp
      (Fintype.card κ / (16 * M) * dev M f (g T) (g T₀) T.leaves Y)
    have h5 := mul_le_mul_of_nonneg_left ((lt_add_one _).le.trans h4)
      (by positivity : 0 ≤ 32 * M / Fintype.card κ)
    refine le_trans (le_of_eq ?_) h5
    field_simp
    ring
  have e1 := sqDist_expand h (hg T)
  have e2 := sqDist_expand h (hg T₀)
  have e3 : 64 * M / Fintype.card κ * T₀.leaves = 2 * (32 * M / Fintype.card κ * T₀.leaves) := by
    ring
  unfold score at hs
  unfold dev at h3
  linarith

/-- **The mean of each exponential** is at most e^{-2 leaves}. -/
theorem dev_mean (h : Box M f) (hM : 0 < M) (hg : Cand M g) (hg₀ : Cand M g₀) (L : ℕ) :
    ∫ Y : κ → ℝ, edev M f g g₀ L Y ∂Measure.pi (fun _ => densLaw f) ≤ Real.exp (-2) ^ L := by
  have := h.prob
  have hc : (0:ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set m : ℝ := (Fintype.card κ : ℝ)
  let φ : ℝ → ℝ := fun x => (g x - g₀ x) / (8 * M)
  have hφ : Measurable φ := (hg.meas.sub hg₀.meas).div_const _
  have hb : ∀ x, |φ x| ≤ 1/2 := fun x => by
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * M), div_le_iff₀ (by positivity)]
    refine (abs_sub _ _).trans ?_
    linarith [hg.abs_le x, hg₀.abs_le x]
  have ig : ∀ {u : ℝ → ℝ}, Cand M u → Integrable u (densLaw f) := fun hu =>
    integrable_bdd hu.meas hu.abs_le
  have e1 : ∀ Y : κ → ℝ, edev M f g g₀ L Y =
      Real.exp (-(m / (32 * M) * (sqDist g f + sqDist g₀ f)) + L * (-2)) *
        Real.exp (∑ i, (φ (Y i) - ∫ x, φ x ∂densLaw f)) := fun Y => by
    have e2 : ∫ x, φ x ∂densLaw f =
        ((∫ x, g x ∂densLaw f) - ∫ x, g₀ x ∂densLaw f) / (8 * M) := by
      rw [integral_div, integral_sub (ig hg) (ig hg₀)]
    rw [edev, ← Real.exp_add, Finset.sum_sub_distrib, e2]
    simp only [φ, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    congr 1
    simp only [dev, emp]
    field_simp
    ring
  simp only [e1]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (exp_moment (ι := κ) hφ hb) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have q : ∫ x, φ x ^ 2 ∂densLaw f ≤ (sqDist g f + sqDist g₀ f) / (32 * M) := by
    have hd : ∀ {u : ℝ → ℝ}, Cand M u →
        IntervalIntegrable (fun x => (u x - f x) ^ 2) volume 0 1 := fun {u} hu => by
      have e : (fun x => (u x - f x) ^ 2) = fun x => u x ^ 2 - 2 * (u x * f x) + f x ^ 2 := by
        ext x; ring
      rw [e]
      exact (hu.sq.sub ((hu.mul h.cand).const_mul 2)).add h.cand.sq
    rw [h.law_unit, sqDist, sqDist, ← intervalIntegral.integral_add (hd hg) (hd hg₀),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on zero_le_one ?_
      (((hd hg).add (hd hg₀)).div_const _) fun x _ => ?_
    · refine (intervalIntegrable_const (c := M)).mono_fun
        (h.meas.mul (hφ.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      have h1 : φ x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
        linarith
      have h2 := mul_le_mul (h.le x) h1 (sq_nonneg _) hM.le
      simpa [abs_of_nonneg, h.nonneg, hM.le] using h2
    · have h1 : φ x ^ 2 = (g x - g₀ x) ^ 2 / (64 * M ^ 2) := by
        simp only [φ, div_pow]; ring
      have h2 : (g x - g₀ x) ^ 2 ≤ 2 * ((g x - f x) ^ 2 + (g₀ x - f x) ^ 2) := by
        nlinarith [sq_nonneg ((g x - f x) + (g₀ x - f x))]
      have h3 := mul_le_mul_of_nonneg_right (h.le x) (sq_nonneg (φ x))
      refine h3.trans ?_
      have h4 : M * φ x ^ 2 = (g x - g₀ x) ^ 2 / 2 / (32 * M) := by rw [h1]; field_simp; ring
      rw [h4]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have q' := mul_le_mul_of_nonneg_left q hc.le
  have e4 : m * ((sqDist g f + sqDist g₀ f) / (32 * M)) =
    m / (32 * M) * (sqDist g f + sqDist g₀ f) := by ring
  linarith

end OracleCount.JumpRisk
