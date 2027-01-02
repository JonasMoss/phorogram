import SplineRule.Noise

/-! # The noise in an interval

`rest X f v` is the noise ∫ v dξ with ξ = F_n - f dx. The observations are independent with density `f`.

* `rest_moments`: for |v| ≤ 1 the noise has mean square (E v² - (E v)²)/n and fourth moment at most
  3(E v²)²/n² + 4 E v²/n³.
* `walk D a L`: a number that bounds the noise of all intervals [a,x) with x in [a,a+L], see `le_walk`. It comes
  from cutting the interval in halves `D` times.
* `walk_four`: its fourth moment is at most C (L/n)², if 1 ≤ n L/2^D ≤ 2 and `f` is bounded there. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Finset
noncomputable section
namespace SplineRule
variable {n : ℕ} {X : Fin n → ℝ} {f u v : Fun} {F : ℝ}

/-! ## Moments of a sum -/

theorem rest_moments (hd : Density f) (hf : Square f) (hn : 0 < n) (hv : Measurable v) (hb : ∀ x, |v x| ≤ 1) :
    Integrable (fun X => rest X f v ^ 2) (sampling f n) ∧ Integrable (fun X => rest X f v ^ 4) (sampling f n) ∧
    ∫ X, rest X f v ^ 2 ∂sampling f n = (∫ x, v x ^ 2 ∂law f - pair f v ^ 2) / n ∧
    ∫ X, rest X f v ^ 4 ∂sampling f n ≤
      3 * (∫ x, v x ^ 2 ∂law f) ^ 2 / n ^ 2 + 4 * (∫ x, v x ^ 2 ∂law f) / n ^ 3 := by
  have := law_prob hd hf
  have hp := sampling_prob hd hf n
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set c := pair f v
  have hvi : Integrable v (law f) := Integrable.of_bound hv.aestronglyMeasurable 1 (.of_forall hb)
  have hv2 : Integrable (fun x => v x ^ 2) (law f) :=
    Integrable.of_bound (hv.pow_const 2).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb x))
  have hc : ∫ x, v x ∂law f = c := law_integral hd hf v
  have hc1 : |c| ≤ 1 := by
    rw [← hc]
    simpa using norm_integral_le_of_norm_le_const (μ := law f) (f := v) (C := 1) (.of_forall hb)
  set p := ∫ x, v x ^ 2 ∂law f
  let y : ℝ → ℝ := fun x => v x - c
  have hym : Measurable y := hv.sub_const c
  have hyb (x) : |y x| ≤ 2 := (abs_sub _ _).trans (by linarith [hb x])
  have hyi (k : ℕ) : Integrable (fun x => y x ^ k) (law f) :=
    Integrable.of_bound (hym.pow_const k).aestronglyMeasurable (2 ^ k) (.of_forall fun x => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hyb x) k)
  have hy0 : ∫ x, y x ∂law f = 0 := by
    simp only [y]; rw [integral_sub hvi (integrable_const _), hc]; simp
  set q := ∫ x, y x ^ 2 ∂law f
  have hq : q = p - c ^ 2 := by
    have e : ∀ x, y x ^ 2 = v x ^ 2 - 2 * c * v x + c ^ 2 := fun x => by simp only [y]; ring
    simp only [q, e]
    have j : Integrable (fun x => v x ^ 2 - 2 * c * v x) (law f) := hv2.sub (hvi.const_mul _)
    rw [integral_add j (integrable_const _), integral_sub hv2 (hvi.const_mul _),
      integral_const_mul, hc]
    simp; ring
  have hq0 : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have hq4 : ∫ x, y x ^ 4 ∂law f ≤ 4 * q := by
    rw [← integral_const_mul]
    refine integral_mono (hyi 4) ((hyi 2).const_mul 4) fun x => ?_
    have h1 : y x ^ 2 ≤ 4 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hyb x) 2).trans (by norm_num)
    beta_reduce
    nlinarith [sq_nonneg (y x)]
  have hev (i : Fin n) (k : ℕ) : ∫ X, y (X i) ^ k ∂sampling f n = ∫ x, y x ^ k ∂law f :=
    integral_comp_eval (μ := fun _ : Fin n => law f) (i := i) (f := fun x => y x ^ k)
      (hym.pow_const k).aestronglyMeasurable
  have hind : iIndepFun (fun (i : Fin n) (X : Fin n → ℝ) => y (X i)) (sampling f n) :=
    iIndepFun_pi (X := fun _ => y) fun _ => hym.aemeasurable
  have key (s : Finset (Fin n)) : (∫ X, (∑ i ∈ s, y (X i)) ∂sampling f n = 0) ∧
      (∫ X, (∑ i ∈ s, y (X i)) ^ 2 ∂sampling f n = #s * q) ∧
      ∫ X, (∑ i ∈ s, y (X i)) ^ 4 ∂sampling f n ≤ 3 * (#s * q) ^ 2 + 4 * (#s * q) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨i1, i2, i4⟩ := ih
      set S : (Fin n → ℝ) → ℝ := fun X => ∑ i ∈ s, y (X i)
      have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hym.comp (measurable_pi_apply i)
      have hYm : Measurable fun X : Fin n → ℝ => y (X a) := hym.comp (measurable_pi_apply a)
      have hSb (X) : |S X| ≤ 2 * #s := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => hyb _).trans ?_)
        rw [nsmul_eq_mul]; linarith
      have hI (j k : ℕ) : Integrable (fun X => S X ^ j * y (X a) ^ k) (sampling f n) :=
        Integrable.of_bound ((hSm.pow_const j).mul (hYm.pow_const k)).aestronglyMeasurable
          ((2 * #s) ^ j * 2 ^ k) (.of_forall fun X => by
            rw [norm_mul, norm_pow, norm_pow]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hSb X) j)
              (pow_le_pow_left₀ (norm_nonneg _) (hyb _) k) (by positivity) (by positivity))
      have hindep : IndepFun S (fun X : Fin n → ℝ => y (X a)) (sampling f n) := by
        have := hind.indepFun_finsetSum_of_notMem (fun i => hym.comp (measurable_pi_apply i)) ha
        simpa [Finset.sum_fn, S] using this
      have hprod (j k : ℕ) : ∫ X, S X ^ j * y (X a) ^ k ∂sampling f n =
          (∫ X, S X ^ j ∂sampling f n) * ∫ x, y x ^ k ∂law f := by
        rw [← hev a k]
        exact (hindep.comp (measurable_id.pow_const j) (measurable_id.pow_const k)).integral_fun_mul_eq_mul_integral
          (hSm.pow_const j).aestronglyMeasurable (hYm.pow_const k).aestronglyMeasurable
      have e (X : Fin n → ℝ) : ∑ i ∈ insert a s, y (X i) = S X + y (X a) := by
        rw [Finset.sum_insert ha, add_comm]
      have hy1 : ∫ x, y x ^ 1 ∂law f = 0 := by simpa using hy0
      have hS1 : ∫ X, S X ^ 1 ∂sampling f n = 0 := by simpa using i1
      have hcard : ((#(insert a s) : ℕ) : ℝ) = #s + 1 := by rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      have k10 := hprod 1 0; have k01 := hprod 0 1; have k20 := hprod 2 0; have k11 := hprod 1 1
      have k02 := hprod 0 2; have k40 := hprod 4 0; have k31 := hprod 3 1; have k22 := hprod 2 2
      have k13 := hprod 1 3; have k04 := hprod 0 4
      simp only [hy1, hS1, zero_mul, mul_zero] at k10 k01 k11 k31 k13
      have one0 : ∫ x, y x ^ 0 ∂law f = 1 := by simp
      have one1 : ∫ X, S X ^ 0 ∂sampling f n = 1 := by simp
      rw [one0, mul_one] at k20 k40
      rw [one1, one_mul] at k02 k04
      simp only [e, hcard]
      refine ⟨?_, ?_, ?_⟩
      · have : ∀ X, S X + y (X a) = S X ^ 1 * y (X a) ^ 0 + S X ^ 0 * y (X a) ^ 1 := fun X => by ring
        simp only [this]; rw [integral_add (hI _ _) (hI _ _), k10, k01, add_zero]
      · have : ∀ X, (S X + y (X a)) ^ 2 = S X ^ 2 * y (X a) ^ 0 + 2 * (S X ^ 1 * y (X a) ^ 1) +
            S X ^ 0 * y (X a) ^ 2 := fun X => by ring
        simp only [this]
        have j : Integrable (fun X => S X ^ 2 * y (X a) ^ 0 + 2 * (S X ^ 1 * y (X a) ^ 1)) (sampling f n) :=
          (hI _ _).add ((hI _ _).const_mul _)
        rw [integral_add j (hI _ _),
          integral_add (hI _ _) ((hI _ _).const_mul _), integral_const_mul, k20, k11, k02, i2]
        ring
      · have : ∀ X, (S X + y (X a)) ^ 4 = S X ^ 4 * y (X a) ^ 0 + 4 * (S X ^ 3 * y (X a) ^ 1) +
            6 * (S X ^ 2 * y (X a) ^ 2) + 4 * (S X ^ 1 * y (X a) ^ 3) + S X ^ 0 * y (X a) ^ 4 :=
          fun X => by ring
        simp only [this]
        have j1 : Integrable (fun X => S X ^ 4 * y (X a) ^ 0 + 4 * (S X ^ 3 * y (X a) ^ 1)) (sampling f n) :=
          (hI 4 0).add ((hI 3 1).const_mul 4)
        have j2 : Integrable (fun X => S X ^ 4 * y (X a) ^ 0 + 4 * (S X ^ 3 * y (X a) ^ 1) +
            6 * (S X ^ 2 * y (X a) ^ 2)) (sampling f n) := j1.add ((hI 2 2).const_mul 6)
        have j3 : Integrable (fun X => S X ^ 4 * y (X a) ^ 0 + 4 * (S X ^ 3 * y (X a) ^ 1) +
            6 * (S X ^ 2 * y (X a) ^ 2) + 4 * (S X ^ 1 * y (X a) ^ 3)) (sampling f n) := j2.add ((hI 1 3).const_mul 4)
        rw [integral_add j3 (hI 0 4), integral_add j2 ((hI 1 3).const_mul 4),
          integral_add j1 ((hI 2 2).const_mul 6), integral_add (hI 4 0) ((hI 3 1).const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul, k40, k31, k22, k13, k04, i2]
        nlinarith [sq_nonneg q]
  have hr (X : Fin n → ℝ) : rest X f v = (∑ i, y (X i)) / n := by
    simp only [rest, mean, y, Finset.sum_sub_distrib]; simp; field_simp; rfl
  have hint (k : ℕ) : Integrable (fun X => rest X f v ^ k) (sampling f n) := by
    refine Integrable.of_bound (C := (2:ℝ) ^ k) ?_ (.of_forall fun X => ?_)
    · simp only [hr]
      exact ((Finset.measurable_sum _ fun i _ => hym.comp (measurable_pi_apply i)).div_const _ |>.pow_const
        k).aestronglyMeasurable
    · rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
      rw [hr, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn0, div_le_iff₀ hn0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => hyb _).trans ?_)
      simp; linarith
  obtain ⟨-, m2, m4⟩ := key Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at m2 m4
  refine ⟨hint 2, hint 4, ?_, ?_⟩
  · simp only [hr, div_pow]
    rw [integral_div, m2, hq]; field_simp
  · simp only [hr, div_pow]
    rw [integral_div]
    have hqp : q ≤ p := by rw [hq]; linarith [sq_nonneg c]
    calc _ ≤ (3 * (n * q) ^ 2 + 4 * (n * q)) / n ^ 4 := by gcongr
      _ ≤ (3 * (n * p) ^ 2 + 4 * (n * p)) / n ^ 4 := by gcongr
      _ = _ := by field_simp

/-! ## Intervals -/

/-- The indicator of [a,b). -/
def ind (a b : ℝ) : Fun := (Ico a b).indicator fun _ => 1

theorem ind_measurable (a b : ℝ) : Measurable (ind a b) := measurable_const.indicator measurableSet_Ico

theorem ind_nonneg (a b x : ℝ) : 0 ≤ ind a b x := indicator_nonneg (fun _ _ => zero_le_one) _

theorem ind_abs (a b x : ℝ) : |ind a b x| ≤ 1 := by
  by_cases h : x ∈ Ico a b <;> simp [ind, h]

theorem ind_square (a b : ℝ) : Square (ind a b) :=
  MemLp.of_bound (ind_measurable a b).aestronglyMeasurable 1 (.of_forall (ind_abs a b))

/-- The integral against an indicator. -/
theorem pair_ind (u : Fun) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    pair u (ind a b) = ∫ x in a..b, u x := by
  have e : (fun x => u x * ind a b x) = (Ico a b).indicator u := by
    funext x; by_cases h : x ∈ Ico a b <;> simp [ind, h]
  rw [pair, e, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.mpr (Ico_subset_Ico ha hb), intervalIntegral.integral_of_le hab, integral_Ico_eq_integral_Ioc]

theorem rest_add (X : Fin n → ℝ) {h : Fun} (hh : Square h) (hu : Square u) (hv : Square v) :
    rest X h (u + v) = rest X h u + rest X h v := by
  rw [rest, rest, rest, mean_add, pair_comm, pair_add_left hu hv hh, pair_comm u, pair_comm v]; ring

theorem ind_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : ind a c = ind a b + ind b c := by
  funext x
  simp only [ind, Pi.add_apply, indicator, mem_Ico]
  split_ifs <;> first | (exfalso; grind) | simp

/-- The mass of an interval. -/
theorem mass_le (hd : Density f) (hf : Square f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hF : ∀ x ∈ Icc a b, f x ≤ F) : 0 ≤ pair f (ind a b) ∧ pair f (ind a b) ≤ F * (b - a) := by
  rw [pair_ind f ha hab hb]
  have hs : uIcc a b ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb
  refine ⟨intervalIntegral.integral_nonneg hab fun x hx => hd.nonneg x ⟨ha.trans hx.1, hx.2.trans hb⟩, ?_⟩
  refine (intervalIntegral.integral_mono_on hab (hf.int.mono_set hs) intervalIntegrable_const hF).trans ?_
  simp; linarith

/-- The fourth moment of the noise, for a function that lives in an interval. -/
theorem rest_four (hd : Density f) (hf : Square f) (hn : 0 < n) (hv : Measurable v) (hF0 : 0 ≤ F) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hF : ∀ x ∈ Icc a b, f x ≤ F) (hvb : ∀ x, |v x| ≤ ind a b x)
    (hnL : 1 ≤ n * (b - a)) : ∫ X, rest X f v ^ 4 ∂sampling f n ≤ (3 * F ^ 2 + 4 * F) * ((b - a) / n) ^ 2 := by
  have := law_prob hd hf
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab
  have hb1 (x) : |v x| ≤ 1 := (hvb x).trans ((le_abs_self _).trans (ind_abs a b x))
  refine (rest_moments hd hf hn hv hb1).2.2.2.trans ?_
  have hp : ∫ x, v x ^ 2 ∂law f ≤ F * (b - a) := by
    refine le_trans ?_ (mass_le hd hf ha hab hb hF).2
    rw [← law_integral hd hf]
    refine integral_mono (Integrable.of_bound (hv.pow_const 2).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb1 x))) (Integrable.of_bound
        (ind_measurable a b).aestronglyMeasurable 1 (.of_forall (ind_abs a b))) fun x => ?_
    have h1 := hvb x; have h2 := hb1 x
    beta_reduce
    rw [← sq_abs]
    nlinarith [abs_nonneg (v x)]
  have hp0 : 0 ≤ ∫ x, v x ^ 2 ∂law f := integral_nonneg fun _ => sq_nonneg _
  calc _ ≤ 3 * (F * (b - a)) ^ 2 / n ^ 2 + 4 * (F * (b - a)) / n ^ 3 := by gcongr
    _ ≤ 3 * (F * (b - a)) ^ 2 / n ^ 2 + 4 * (F * (b - a)) * (n * (b - a)) / n ^ 3 := by
        have h3 : 4 * (F * (b - a)) ≤ 4 * (F * (b - a)) * (n * (b - a)) :=
          le_mul_of_one_le_right (by positivity) hnL
        gcongr
    _ = _ := by field_simp

/-! ## The largest noise -/

/-- A bound for the noise of all [a,x) with x in [a,a+L], from `D` halvings. -/
def walk (f : Fun) (F : ℝ) : ℕ → ℝ → ℝ → (Fin n → ℝ) → ℝ
  | 0, a, L, X => |rest X f (ind a (a + L))| + F * L
  | D + 1, a, L, X => max (walk f F D a (L / 2) X)
      (|rest X f (ind a (a + L / 2))| + walk f F D (a + L / 2) (L / 2) X)

theorem rest_measurable (hv : Measurable v) : Measurable fun X : Fin n → ℝ => rest X f v := by
  simp only [rest, mean]
  exact ((Finset.measurable_sum _ fun i _ => hv.comp (measurable_pi_apply i)).div_const _).sub_const _

theorem walk_measurable (D : ℕ) : ∀ a L : ℝ, Measurable (walk (n := n) f F D a L) := by
  induction D with
  | zero => exact fun a L => (rest_measurable (ind_measurable _ _)).abs.add_const _
  | succ D ih => exact fun a L => (ih _ _).max ((rest_measurable (ind_measurable _ _)).abs.add (ih _ _))

theorem walk_nonneg (hF0 : 0 ≤ F) (D : ℕ) : ∀ {a L : ℝ}, 0 ≤ L → ∀ X : Fin n → ℝ, 0 ≤ walk f F D a L X := by
  induction D with
  | zero => intro a L hL X; rw [walk]; positivity
  | succ D ih => intro a L hL X; exact le_max_of_le_left (ih (by positivity) X)

theorem le_walk (hd : Density f) (hf : Square f) (D : ℕ) : ∀ {a L : ℝ}, 0 ≤ a → 0 ≤ L → a + L ≤ 1 →
    (∀ x ∈ Icc a (a + L), f x ≤ F) → ∀ (X : Fin n → ℝ), ∀ x ∈ Icc a (a + L),
      |rest X f (ind a x)| ≤ walk f F D a L X := by
  induction D with
  | zero =>
    intro a L ha hL hb hF X x hx
    have h1 := mass_le hd hf ha (by linarith) hb hF
    have h2 := mass_le hd hf ha hx.1 (hx.2.trans hb) fun y hy => hF y ⟨hy.1, hy.2.trans hx.2⟩
    have hF0 : 0 ≤ F := (hd.nonneg a ⟨ha, by linarith⟩).trans (hF a ⟨le_rfl, by linarith⟩)
    have h3 : mean X (ind a x) ≤ mean X (ind a (a + L)) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) n.cast_nonneg
      exact indicator_le_indicator_of_subset (Ico_subset_Ico le_rfl hx.2) (fun _ => zero_le_one) _
    have h4 : 0 ≤ mean X (ind a x) := div_nonneg (Finset.sum_nonneg fun i _ => ind_nonneg _ _ _) n.cast_nonneg
    have h5 : F * (x - a) ≤ F * L := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hF0
    have h6 := le_abs_self (rest X f (ind a (a + L)))
    rw [add_sub_cancel_left] at h1
    rw [walk, abs_le]
    simp only [rest] at h6 ⊢
    constructor <;> linarith [abs_nonneg (mean X (ind a (a + L)) - pair f (ind a (a + L)))]
  | succ D ih =>
    intro a L ha hL hb hF X x hx
    rw [walk]
    rcases le_total x (a + L / 2) with h | h
    · exact le_max_of_le_left (ih ha (by linarith) (by linarith) (fun y hy => hF y ⟨hy.1, by linarith [hy.2]⟩)
        X x ⟨hx.1, h⟩)
    · refine le_max_of_le_right ?_
      rw [ind_add (by linarith : a ≤ a + L / 2) h, rest_add X hf (ind_square _ _) (ind_square _ _)]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      exact ih (by linarith) (by linarith) (by linarith)
        (fun y hy => hF y ⟨by linarith [hy.1], by linarith [hy.2]⟩) X x ⟨h, by linarith [hx.2]⟩

theorem add_four {x y : ℝ} : (x + y) ^ 4 ≤ 125 * x ^ 4 + 125 / 64 * y ^ 4 := by
  have h := (Even.convexOn_pow (𝕜 := ℝ) (show Even 4 by decide)).2 (mem_univ (5 * x)) (mem_univ (5 / 4 * y))
    (show (0:ℝ) ≤ 1 / 5 by norm_num) (show (0:ℝ) ≤ 4 / 5 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  calc _ = (1 / 5 * (5 * x) + 4 / 5 * (5 / 4 * y)) ^ 4 := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- The constant in `walk_four`. -/
def walkConst (F : ℝ) : ℝ := 125 * (3 * F ^ 2 + 4 * F) + 32 * F ^ 4

/-- **The fourth moment of the largest noise.** -/
theorem walk_four (hd : Density f) (hf : Square f) (hn : 0 < n) (hF0 : 0 ≤ F) (D : ℕ) : ∀ {a L : ℝ}, 0 ≤ a →
    0 ≤ L → a + L ≤ 1 → (∀ x ∈ Icc a (a + L), f x ≤ F) → 1 ≤ n * (L / 2 ^ D) → n * (L / 2 ^ D) ≤ 2 →
    Integrable (fun X => walk f F D a L X ^ 4) (sampling f n) ∧
      ∫ X, walk f F D a L X ^ 4 ∂sampling f n ≤ walkConst F * (L / n) ^ 2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have := sampling_prob hd hf n
  have hr (a b : ℝ) : Integrable (fun X => |rest X f (ind a b)| ^ 4) (sampling f n) :=
    (rest_moments hd hf hn (ind_measurable a b) (ind_abs a b)).2.1.congr
      (.of_forall fun X => by beta_reduce; rw [pow_abs, abs_of_nonneg (by positivity)])
  have hr4 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hF : ∀ x ∈ Icc a b, f x ≤ F)
      (hnL : 1 ≤ n * (b - a)) :
      ∫ X, |rest X f (ind a b)| ^ 4 ∂sampling f n ≤ (3 * F ^ 2 + 4 * F) * ((b - a) / n) ^ 2 := by
    refine le_trans (le_of_eq ?_) (rest_four hd hf hn (ind_measurable a b) hF0 ha hab hb hF
      (fun x => by rw [abs_of_nonneg (ind_nonneg _ _ _)]) hnL)
    exact integral_congr_ae (.of_forall fun X => by beta_reduce; rw [pow_abs, abs_of_nonneg (by positivity)])
  induction D with
  | zero =>
    intro a L ha hL hb hF h1 h2
    simp only [pow_zero, div_one] at h1 h2
    have hi : Integrable (fun X : Fin n → ℝ => 8 * |rest X f (ind a (a + L))| ^ 4 + 8 * (F * L) ^ 4) (sampling f n) :=
      ((hr _ _).const_mul 8).add (integrable_const _)
    have hle (X : Fin n → ℝ) : walk f F 0 a L X ^ 4 ≤ 8 * |rest X f (ind a (a + L))| ^ 4 + 8 * (F * L) ^ 4 := by
      rw [walk]
      have := add_pow_le (abs_nonneg (rest X f (ind a (a + L)))) (mul_nonneg hF0 hL) 4
      norm_num at this; linarith
    refine ⟨hi.mono' ((walk_measurable 0 a L).pow_const 4).aestronglyMeasurable (.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle X), ?_⟩
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) hi (.of_forall hle)).trans ?_
    rw [integral_add ((hr _ _).const_mul 8) (integrable_const _), integral_const_mul]
    have h3 := hr4 ha (by linarith) hb hF (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at h3
    have h4 : (F * L) ^ 4 ≤ 4 * F ^ 4 * (L / n) ^ 2 := by
      have h5 : L ^ 2 ≤ 4 / (n:ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg hn0.le hL]
      calc _ = F ^ 4 * L ^ 2 * L ^ 2 := by ring
        _ ≤ F ^ 4 * L ^ 2 * (4 / (n:ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    simp only [integral_const, probReal_univ, one_smul]
    have h6 : 0 ≤ (3 * F ^ 2 + 4 * F) * (L / n) ^ 2 := by positivity
    rw [walkConst]; nlinarith
  | succ D ih =>
    intro a L ha hL hb hF h1 h2
    have e : L / 2 / 2 ^ D = L / 2 ^ (D + 1) := by rw [pow_succ]; field_simp
    have hnL : 1 ≤ n * (L / 2) := by
      refine h1.trans ?_
      rw [← e]
      have : L / 2 / 2 ^ D ≤ L / 2 := div_le_self (by positivity) (one_le_pow₀ one_le_two)
      gcongr
    rw [← e] at h1 h2
    obtain ⟨i1, b1⟩ := ih ha (by linarith) (by linarith) (fun y hy => hF y ⟨hy.1, by linarith [hy.2]⟩) h1 h2
    obtain ⟨i2, b2⟩ := ih (a := a + L / 2) (by linarith) (by linarith) (by linarith)
      (fun y hy => hF y ⟨by linarith [hy.1], by linarith [hy.2]⟩) h1 h2
    have b3 := hr4 (b := a + L / 2) ha (by linarith) (by linarith)
      (fun y hy => hF y ⟨hy.1, by linarith [hy.2]⟩) (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at b3
    have hi := i1.add (((hr a (a + L / 2)).const_mul 125).add (i2.const_mul (125 / 64)))
    have hle (X : Fin n → ℝ) : walk f F (D + 1) a L X ^ 4 ≤ walk f F D a (L / 2) X ^ 4 +
        (125 * |rest X f (ind a (a + L / 2))| ^ 4 + 125 / 64 * walk f F D (a + L / 2) (L / 2) X ^ 4) := by
      rw [walk]
      have h3 := add_four (x := |rest X f (ind a (a + L / 2))|) (y := walk f F D (a + L / 2) (L / 2) X)
      rcases max_choice (walk f F D a (L / 2) X)
        (|rest X f (ind a (a + L / 2))| + walk f F D (a + L / 2) (L / 2) X) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact h3.trans (le_add_of_nonneg_left (by positivity))
    refine ⟨hi.mono' ((walk_measurable _ a L).pow_const 4).aestronglyMeasurable (.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle X), ?_⟩
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) hi (.of_forall hle)).trans ?_
    simp only [Pi.add_apply]
    have j : Integrable (fun X => 125 * |rest X f (ind a (a + L / 2))| ^ 4 +
        125 / 64 * walk f F D (a + L / 2) (L / 2) X ^ 4) (sampling f n) :=
      ((hr a (a + L / 2)).const_mul 125).add (i2.const_mul (125 / 64))
    rw [integral_add i1 j,
      integral_add ((hr a (a + L / 2)).const_mul 125) (i2.const_mul (125 / 64)), integral_const_mul,
      integral_const_mul]
    have e2 : (L / 2 / n) ^ 2 = (L / n) ^ 2 / 4 := by ring
    rw [e2] at b1 b2 b3
    have h6 : 0 ≤ (3 * F ^ 2 + 4 * F) * (L / n) ^ 2 := by positivity
    have h7 : 0 ≤ F ^ 4 * (L / n) ^ 2 := by positivity
    rw [walkConst] at b1 b2 ⊢
    nlinarith

end SplineRule
