module

public import GridH1.LocalOccupation

/-! A dyadic upgrade from a first moment to an exponential moment.
A parent can use either its own envelope or the sum of its children. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

def combineMark (K q l r : ℝ) := min (q/(K*exp 24)) ((l+r)*(3/4))

private theorem combineMark_exp {K q l r : ℝ} (hk : 0 < K) (hq : 0 ≤ q)
    (hl : 0 ≤ l) (hr : 0 ≤ r) :
    exp (combineMark K q l r) ≤ 1 + q/K + (1/9)*(exp l * exp r) := by
  let x := combineMark K q l r
  have hx : 0 ≤ x := by unfold x combineMark; positivity
  have h1 : x ≤ q/(K*exp 24) := min_le_left _ _
  have h2 : x ≤ (l+r)*(3/4) := min_le_right _ _
  change exp x ≤ _
  rcases le_total x 24 with h|h
  · have h3 := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h3
    rw [← div_div] at h1
    have h4 := (le_div_iff₀ (exp_pos _)).mp h1
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    linarith only [h3,h4,mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hx]
  · have h3 : 9 ≤ exp (l+r-x) := by linarith [add_one_le_exp (l+r-x)]
    rw [exp_sub,exp_add] at h3
    refine le_add_of_nonneg_of_le (by positivity) ?_
    linarith only [(le_div_iff₀ (exp_pos _)).mp h3]

private theorem combineMark_moment {K : ℝ} {n : ℕ} {A B : Set ℝ} {Q L R : Batch → ℝ}
    (hk : 0 < K) (ha : MeasurableSet A) (hb : MeasurableSet B) (dis : Disjoint A B)
    (hq : ∀ w, 0 ≤ Q w) (hl : ∀ w, 0 ≤ L w) (hr : ∀ w, 0 ≤ R w)
    (ml : Measurable[regionField A] L) (mr : Measurable[regionField B] R)
    (iq : Integrable Q (poissonSample uniformTime n))
    (eq : (∫ w, Q w ∂poissonSample uniformTime n) ≤ K)
    (el : ∫⁻ w, ENNReal.ofReal (exp (L w)) ∂poissonSample uniformTime n ≤ 3)
    (er : ∫⁻ w, ENNReal.ofReal (exp (R w)) ∂poissonSample uniformTime n ≤ 3) :
    ∫⁻ w, ENNReal.ofReal (exp (combineMark K (Q w) (L w) (R w)))
      ∂poissonSample uniformTime n ≤ 3 := by
  let P := poissonSample uniformTime n
  let U (w : Batch) := ENNReal.ofReal (exp (L w))
  let V (w : Batch) := ENNReal.ofReal (exp (R w))
  have big : ∫⁻ w, ENNReal.ofReal (1/9) * (U w * V w) ∂P ≤ 1 := by
    have mu : Measurable[regionField A] U := ml.exp.ennreal_ofReal
    have mv : Measurable[regionField B] V := mr.exp.ennreal_ofReal
    erw [lintegral_const_mul _ ((mu.mono (region_le ha) le_rfl).mul
      (mv.mono (region_le hb) le_rfl)),region_lintegral_mul n ha hb dis mu mv]
    refine (mul_le_mul_right (mul_le_mul' el er) _).trans ?_
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have small : ∫⁻ w, ENNReal.ofReal (1 + Q w/K) ∂P ≤ 2 := by
    have hi : Integrable (fun w => 1 + Q w/K) P := (integrable_const _).add (iq.div_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun w => by
      have := hq w; dsimp; positivity)),integral_add (integrable_const _) (iq.div_const _),
      integral_const,probReal_univ,one_smul,integral_div]
    exact (ENNReal.ofReal_le_ofReal (show 1 + (∫ w, Q w ∂P)/K ≤ 2 by
      linarith [(div_le_one hk).mpr eq])).trans (by norm_num)
  have mm : Measurable (fun w => ENNReal.ofReal (1/9) * (U w * V w)) :=
    measurable_const.mul (((ml.mono (region_le ha) le_rfl).exp.ennreal_ofReal).mul
      ((mr.mono (region_le hb) le_rfl).exp.ennreal_ofReal))
  have sum := add_le_add small big
  erw [← lintegral_add_right (fun w => ENNReal.ofReal (1 + Q w/K)) mm] at sum
  refine (lintegral_mono ?_).trans (sum.trans (by norm_num))
  intro w
  have := hq w
  refine (ENNReal.ofReal_le_ofReal (combineMark_exp hk this (hl w) (hr w))).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (exp_pos _).le]

def OccupationBound (n : ℕ) (a b H C : ℝ) : Prop :=
  ∃ Y : Batch → ℝ, Measurable[regionField (Ioc a (a+b))] Y ∧ (∀ w, 0 ≤ Y w) ∧
    (∫⁻ w, ENNReal.ofReal (exp (Y w)) ∂poissonSample uniformTime n) ≤ 3 ∧
    ∀ᵐ w ∂poissonSample uniformTime n, Function.Injective w.2 → w.1 = n →
      ∀ v, HasEnergyOn v a (a+b) 1 → tubeTime n w v H a b ≤ Y w * (C * tubeScale n H b)

theorem local_occupation_exp :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ a b H : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 →
      1 ≤ H → OccupationBound n a b H C := by
  obtain ⟨K,hk,base⟩ := local_occupation_mean
  have kp : 0 < K := by linarith
  let C := K*exp 24
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le hk (one_le_exp_iff.mpr (by norm_num))
  refine ⟨C,hc,?_⟩
  intro n hn a b H ha hb hab hh
  have hp : 0 < H := by linarith
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((n:ℝ)*b) (by norm_num : (1:ℝ) < 2)
  induction j using Nat.strong_induction_on generalizing a b with
  | ind j ih =>
    rcases le_or_gt √((n:ℝ)*b) H with small|big
    · refine ⟨fun _ => 1,measurable_const,fun _ => zero_le_one,?_,?_⟩
      · rw [lintegral_const,measure_univ,mul_one]
        exact (ENNReal.ofReal_le_ofReal exp_one_lt_three.le).trans (by norm_num)
      refine ae_of_all _ fun w _ _ v _ => (tubeTime_le hb.le).trans ?_
      rw [one_mul]
      refine le_trans ?_ (le_mul_of_one_le_left (by unfold tubeScale; positivity) hc)
      rw [sqrt_mul (by positivity),mul_comm] at small
      exact (mul_self_sqrt hb.le).symm.le.trans
        (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < √(n:ℝ))).mpr small)
          (sqrt_nonneg b))
    obtain ⟨Q,mq,nq,iq,eq,aq⟩ := base n hn a b H ha hb hab hh big
    cases j with
    | zero =>
      rw [pow_zero] at hj
      nlinarith [sq_sqrt (show 0 ≤ (n:ℝ)*b by positivity)]
    | succ j =>
      rw [pow_succ] at hj
      have half : (n:ℝ)*(b/2) < 2^j := by linarith
      obtain ⟨L,ml,nl,el,al⟩ := ih j (by omega) a (b/2) ha (by positivity) (by linarith) half
      obtain ⟨R,mr,nr,er,ar⟩ := ih j (by omega) (a+b/2) (b/2) (by linarith)
        (by positivity) (by linarith) half
      refine ⟨fun w => combineMark K (Q w) (L w) (R w),?_,?_,?_,?_⟩
      · have sub : Ioc a (a+b/2) ⊆ Ioc a (a+b) := Ioc_subset_Ioc le_rfl (by linarith)
        have sub' : Ioc (a+b/2) (a+b/2+b/2) ⊆ Ioc a (a+b) :=
          Ioc_subset_Ioc (by linarith) (by linarith)
        have u := ml.mono (region_mono measurableSet_Ioc measurableSet_Ioc sub) le_rfl
        have t := mr.mono (region_mono measurableSet_Ioc measurableSet_Ioc sub') le_rfl
        exact (mq.div_const _).min ((u.add t).mul_const _)
      · intro w
        have := nq w
        have := nl w
        have := nr w
        unfold combineMark
        positivity
      · exact combineMark_moment kp measurableSet_Ioc measurableSet_Ioc
          (disjoint_left.mpr fun _ x y => (not_lt.mpr x.2) y.1) nq nl nr ml mr iq eq el er
      filter_upwards [aq,al,ar] with w q l r inj sz v hv
      have cp : 0 < C := by linarith
      have sp : 0 ≤ C*tubeScale n H b := by unfold tubeScale; positivity
      rw [combineMark,min_mul_of_nonneg _ _ sp]
      refine le_min ((q inj sz v hv).trans_eq ?_) ?_
      · change Q w * _ = Q w / C * (C * _)
        rw [← mul_assoc,div_mul_cancel₀ _ cp.ne']
      refine tubeTime_split.trans ((add_le_add
        (l inj sz v (hv.mono le_rfl (by linarith) le_rfl))
        (r inj sz v (hv.mono (by linarith) (by linarith) le_rfl))).trans ?_)
      have hs : √(b/2) ≤ 3/4 * √b := by
        rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt hb.le]
        linarith
      rw [← add_mul,mul_assoc (L w + R w)]
      refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (nl w) (nr w))
      unfold tubeScale
      calc
        _ ≤ C * (H/√(n:ℝ)*(3/4 * √b)) := by gcongr
        _ = _ := by ring

end OracleCount.GridH1
