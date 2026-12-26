module

public import Information.DuoNoise
import Mathlib.Tactic

@[expose] public section

/-! # Covariance of the noise of two bins in the Gaussian model

`win a m` is the squared sum of the m variables from a on, divided by m. Two of them have
covariance 2 |I ∩ I'|² / (|I| |I'|). -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section
namespace OracleCount.Information
open SharpRisk

/-- A finite linear form in the noise. -/
def lin (s : Finset ℕ) (x : ℕ → ℝ) (g : ℕ → ℝ) : ℝ := ∑ l ∈ s, x l * g l

theorem lin_measurable (s : Finset ℕ) (x : ℕ → ℝ) : Measurable (lin s x) :=
  Finset.measurable_sum _ fun l _ => measurable_const.mul (measurable_pi_apply l)

theorem lin_law (s : Finset ℕ) (x : ℕ → ℝ) :
    HasLaw (lin s x) (gaussianReal 0 (∑ l ∈ s, (x l)^2).toNNReal) gaussLaw := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨(lin_measurable _ x).aemeasurable, ?_⟩
    have : lin ∅ x = fun _ => 0 := by ext; simp [lin]
    rw [this]; simp [Measure.map_const]
  | insert i s hi ih =>
    refine ⟨(lin_measurable _ x).aemeasurable, ?_⟩
    have hI : iIndepFun (fun (l : ℕ) (g : ℕ → ℝ) => x l * g l) gaussLaw :=
      (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
        fun _ => measurable_id).comp (fun l y => x l * y) fun l => by fun_prop
    have h := hI.indepFun_finsetSum_of_notMem (fun l => by fun_prop) hi
    have h0 : HasLaw (fun g : ℕ → ℝ => g i) (gaussianReal 0 1) gaussLaw :=
      ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
    have h1 := gaussianReal_const_mul h0 (x i)
    have h2 : (∑ l ∈ s, fun g : ℕ → ℝ => x l * g l) = lin s x := by ext; simp [lin]
    rw [h2] at h
    have h3 := gaussianReal_add_gaussianReal_of_indepFun h ih h1
    convert h3 using 2
    · ext g; simp [lin, Finset.sum_insert hi, add_comm]
    · simp
    · rw [Finset.sum_insert hi, add_comm, Real.toNNReal_add (sum_nonneg fun _ _ => sq_nonneg _)
        (sq_nonneg _)]
      congr 1
      ext; simp [Real.coe_toNNReal _ (sq_nonneg (x i))]

theorem gauss_scale (v : ℝ≥0) : ∫ y, y^4 ∂gaussianReal 0 v = (v:ℝ)^2 * mom4 := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√v)
  have e : gaussianReal (√v * 0) (.mk (√(v:ℝ) ^ 2) (sq_nonneg _) * 1) = gaussianReal 0 v := by
    congr 1
    · simp
    · ext; simp
  rw [e] at h
  rw [← h, integral_map (by fun_prop) (by fun_prop), mom4, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [mul_pow, show √(v:ℝ)^4 = (√(v:ℝ)^2)^2 by ring, Real.sq_sqrt v.coe_nonneg]

/-- The sum of two independent standard normal variables has the law of √2 times one of them.
Comparison of fourth moments gives the value 3. -/
theorem mom4_eq : mom4 = 3 := by
  have h1 := gaussLaw_sum {0,1}
  have h2 := gauss_scale 2
  rw [show (({0,1} : Finset ℕ).card : ℝ≥0) = 2 by simp] at h1
  rw [← h1.map_eq, integral_map h1.aemeasurable (by fun_prop)] at h2
  simp only [sum_pair zero_ne_one] at h2
  have n (a k : ℕ) (c : ℝ) : Integrable (fun g : ℕ → ℝ => c * (g 0 ^ a * g 1 ^ k)) gaussLaw :=
    (((nice_coord 0).pow a).mul ((nice_coord 1).pow k)).int.const_mul c
  have m (a k : ℕ) : ∫ g : ℕ → ℝ, g 0 ^ a * g 1 ^ k ∂gaussLaw =
      (∫ x, x^a ∂gaussianReal 0 1) * ∫ x, x^k ∂gaussianReal 0 1 := by
    have := past_split (F := fun _ y => y^a) (by unfold Function.uncurry; fun_prop) 0 k
    rwa [coord_moment] at this
  have e (g : ℕ → ℝ) : (g 0 + g 1)^4 = 1*(g 0 ^ 4 * g 1 ^ 0) + 4*(g 0 ^ 3 * g 1 ^ 1) +
      6*(g 0 ^ 2 * g 1 ^ 2) + 4*(g 0 ^ 1 * g 1 ^ 3) + 1*(g 0 ^ 0 * g 1 ^ 4) := by ring
  simp only [e] at h2
  rw [integral_add ((((n _ _ _).fun_add (n _ _ _)).fun_add (n _ _ _)).fun_add (n _ _ _)) (n _ _ _),
    integral_add (((n _ _ _).fun_add (n _ _ _)).fun_add (n _ _ _)) (n _ _ _),
    integral_add ((n _ _ _).fun_add (n _ _ _)) (n _ _ _),
    integral_add (n _ _ _) (n _ _ _)] at h2
  simp only [integral_const_mul, m, mom_one, mom_two, mom_three] at h2
  change _ + 1*(_ * mom4) = _ at h2
  have h3 : ∫ x, x^4 ∂gaussianReal 0 1 = mom4 := rfl
  rw [h3] at h2
  simp at h2
  linarith

theorem gauss_fourth (v : ℝ≥0) : ∫ y, y^4 ∂gaussianReal 0 v = 3*(v:ℝ)^2 := by
  rw [gauss_scale, mom4_eq, mul_comm]

theorem lin_four (s : Finset ℕ) (x : ℕ → ℝ) :
    ∫ g, lin s x g ^ 4 ∂gaussLaw = 3*(∑ l ∈ s, (x l)^2)^2 := by
  have h := gauss_fourth (∑ l ∈ s, (x l)^2).toNNReal
  rw [← (lin_law s x).map_eq, integral_map (lin_law s x).aemeasurable (by fun_prop)] at h
  rw [h, Real.coe_toNNReal _ (sum_nonneg fun _ _ => sq_nonneg _)]

theorem nice_lin (s : Finset ℕ) (x : ℕ → ℝ) : Nice (lin s x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : lin ∅ x = fun _ => 0 := by ext; simp [lin]
    rw [this]; exact Nice.const 0
  | insert i s hi ih =>
    have := ((Nice.const (x i)).mul (nice_coord i)).add ih
    unfold lin at this ⊢
    simpa only [Finset.sum_insert hi] using this

/-- Isserlis' formula for two linear forms. -/
theorem lin_two_two (s : Finset ℕ) (x y : ℕ → ℝ) :
    ∫ g, lin s x g ^ 2 * lin s y g ^ 2 ∂gaussLaw =
      (∑ l ∈ s, (x l)^2) * (∑ l ∈ s, (y l)^2) + 2*(∑ l ∈ s, x l * y l)^2 := by
  have e (g : ℕ → ℝ) : lin s x g ^ 2 * lin s y g ^ 2 =
      (lin s (fun l => x l + y l) g ^ 4 + lin s (fun l => x l - y l) g ^ 4)/12 -
        (lin s x g ^ 4 + lin s y g ^ 4)/6 := by
    have h1 : lin s (fun l => x l + y l) g = lin s x g + lin s y g := by
      simp only [lin, add_mul, sum_add_distrib]
    have h2 : lin s (fun l => x l - y l) g = lin s x g - lin s y g := by
      simp only [lin, sub_mul, sum_sub_distrib]
    rw [h1, h2]; ring
  have n (x : ℕ → ℝ) := ((nice_lin s x).pow 4).int
  simp only [e]
  rw [integral_sub (((n _).fun_add (n _)).div_const _) (((n _).fun_add (n _)).div_const _),
    integral_div, integral_div, integral_add (n _) (n _), integral_add (n _) (n _)]
  simp only [lin_four]
  have h1 : ∑ l ∈ s, (x l + y l)^2 = (∑ l ∈ s, (x l)^2) + (∑ l ∈ s, (y l)^2) +
      2*∑ l ∈ s, x l * y l := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
  have h2 : ∑ l ∈ s, (x l - y l)^2 = (∑ l ∈ s, (x l)^2) + (∑ l ∈ s, (y l)^2) -
      2*∑ l ∈ s, x l * y l := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
  rw [h1, h2]; ring

/-- Normalized squared noise of m cells from a on. -/
def win (a m : ℕ) (g : ℕ → ℝ) : ℝ := (∑ l ∈ Ico a (a+m), g l)^2 / m

theorem nice_win (a m : ℕ) : Nice (win a m) := by
  have h : Nice (fun g => ∑ l ∈ Ico a (a+m), g l) := by
    have := nice_lin (Ico a (a+m)) fun _ => 1
    unfold lin at this
    simpa only [one_mul] using this
  have := (h.pow 2).mul (Nice.const (1/(m:ℝ)))
  unfold win
  simpa only [mul_one_div] using this

theorem win_measurable (a m : ℕ) : Measurable (win a m) := by unfold win; fun_prop

theorem win_mean (a : ℕ) {m : ℕ} (hm : 0 < m) : ∫ g, win a m g ∂gaussLaw = 1 := by
  unfold win
  rw [integral_div, gaussLaw_sum_sq]
  simp [hm.ne']

/-- Number of common cells. -/
def ovl (a m b m' : ℕ) : ℕ := (Ico a (a+m) ∩ Ico b (b+m')).card

theorem win_cov (a b : ℕ) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') :
    ∫ g, (win a m g - 1) * (win b m' g - 1) ∂gaussLaw = 2*(ovl a m b m':ℝ)^2/(m*m') := by
  classical
  let s := Ico a (a+m) ∪ Ico b (b+m')
  let x (l : ℕ) : ℝ := if l ∈ Ico a (a+m) then 1 else 0
  let y (l : ℕ) : ℝ := if l ∈ Ico b (b+m') then 1 else 0
  have h0 : (m:ℝ) ≠ 0 := by positivity
  have h0' : (m':ℝ) ≠ 0 := by positivity
  have hx (g : ℕ → ℝ) : ∑ l ∈ Ico a (a+m), g l = lin s x g := by
    simp only [lin, x, ite_mul, one_mul, zero_mul, sum_ite_mem, s]
    rw [union_inter_cancel_left]
  have hy (g : ℕ → ℝ) : ∑ l ∈ Ico b (b+m'), g l = lin s y g := by
    simp only [lin, y, ite_mul, one_mul, zero_mul, sum_ite_mem, s]
    rw [union_inter_cancel_right]
  have h1 : ∑ l ∈ s, (x l)^2 = m := by
    simp only [x, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_ite_mem, s]
    rw [union_inter_cancel_left]; simp
  have h2 : ∑ l ∈ s, (y l)^2 = m' := by
    simp only [y, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_ite_mem, s]
    rw [union_inter_cancel_right]; simp
  have h3 : ∑ l ∈ s, x l * y l = ovl a m b m' := by
    have e (l : ℕ) : x l * y l = if l ∈ Ico a (a+m) ∩ Ico b (b+m') then 1 else 0 := by
      simp only [x, y, mem_inter]; split_ifs <;> simp_all
    simp only [e, sum_ite_mem, ovl]
    rw [inter_eq_right.mpr (inter_subset_left.trans subset_union_left)]; simp
  have h4 := lin_two_two s x y
  rw [h1, h2, h3] at h4
  have i1 := (nice_win a m).int
  have i2 := (nice_win b m').int
  have i3 := ((nice_win a m).mul (nice_win b m')).int
  have e (g : ℕ → ℝ) : (win a m g - 1) * (win b m' g - 1) =
      win a m g * win b m' g - win a m g - win b m' g + 1 := by ring
  simp only [e]
  have i4 : Integrable (fun g => win a m g * win b m' g - win a m g) gaussLaw := i3.sub i1
  have i5 : Integrable (fun g => win a m g * win b m' g - win a m g - win b m' g) gaussLaw :=
    i4.sub i2
  rw [integral_add i5 (integrable_const _), integral_sub i4 i2,
    integral_sub i3 i1, win_mean a hm, win_mean b hm']
  have h5 : ∫ g, win a m g * win b m' g ∂gaussLaw = ((m:ℝ)*m' + 2*(ovl a m b m':ℝ)^2)/(m*m') := by
    rw [← h4, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [win, hx, hy]; field_simp
  rw [h5]; simp; field_simp; ring

theorem ovl_self (a m : ℕ) : ovl a m a m = m := by simp [ovl]

theorem ovl_disjoint {a m b m' : ℕ} (h : a+m ≤ b ∨ b+m' ≤ a) : ovl a m b m' = 0 := by
  rw [ovl, card_eq_zero, Ico_inter_Ico, Ico_eq_empty_iff]
  rcases h with h | h <;> simp <;> omega

theorem win_dev (a : ℕ) {m : ℕ} (hm : 0 < m) : ∫ g, |win a m g - 1| ∂gaussLaw ≤ 2 := by
  have h := win_cov a a hm hm
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [ovl_self, show 2*(m:ℝ)^2/(m*m) = 2 by field_simp] at h
  have i := ((nice_win a m).add (Nice.const (-1)))
  have i2 : Integrable (fun g => (win a m g - 1) * (win a m g - 1)) gaussLaw := by
    simpa only [sub_eq_add_neg] using (i.mul i).int
  have := integral_mono (f := fun g => |win a m g - 1|)
    (g := fun g => (1 + (win a m g - 1) * (win a m g - 1))/2)
    (by simpa only [sub_eq_add_neg] using i.int.abs)
    (((integrable_const 1).add i2).div_const 2) fun g => by
      simp only; nlinarith [sq_nonneg (|win a m g - 1| - 1), sq_abs (win a m g - 1)]
  rw [integral_div, integral_add (integrable_const 1) i2, h] at this
  simp at this
  linarith

end OracleCount.Information
