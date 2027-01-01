module
public import RegularSecond.AIC.LogMenu

/-! # The simultaneous local expansion of the two log scores
See oracle/notes/regular-ranking.md sections 13.2 and 15.4. -/
open MeasureTheory Real Finset Filter
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c : ℝ}

def base (f : ℝ → ℝ) (m : ℕ) := -empirical m (pr f m) (pr f m)

def linear (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  -empirical m (masses (data m X)) (pr f m)

def quadratic (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  ∑ j ∈ range m, pearson (pr f m j) (masses (data m X) j)

theorem summed {u p : ℕ → ℝ} {δ : ℝ} (hm : 0 < m) (hd' : δ ≤ 1/2)
    (hp : ∀ j ∈ range m, 0 < p j) (hs : ∑ j ∈ range m, p j = 1)
    (hu : ∑ j ∈ range m, u j = 1)
    (h : ∀ j ∈ range m, |u j - p j| ≤ δ * p j) :
    let q := ∑ j ∈ range m, pearson (p j) (u j)
    (∀ j ∈ range m, 0 < u j) ∧
    |-empirical m p u + empirical m p p - q| ≤ 2*δ^3 ∧
    |empirical m u u - empirical m u p - q| ≤ 4*δ^3 := by
  have a (j) (hj : j ∈ range m) : |u j - p j| ≤ p j/2 :=
    (h j hj).trans (by nlinarith [hp j hj])
  have pos (j) (hj : j ∈ range m) : 0 < u j := by
    linarith [hp j hj,(abs_le.mp (a j hj)).1]
  have b (j) (hj : j ∈ range m) := cell_bounds (Nat.cast_pos.mpr hm) (hp j hj) (a j hj)
  have t (j) (hj : j ∈ range m) : cubic (p j) (u j) ≤ δ^3*p j := by
    have := hp j hj
    rw [cubic,div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (h j hj) 3).trans_eq (by ring)
  have total (v : ℕ → ℝ) {d : ℝ} (hD : 0 ≤ d)
      (hv : ∀ j ∈ range m, |v j - pearson (p j) (u j)| ≤ d*cubic (p j) (u j)) :
      |(∑ j ∈ range m, v j) - ∑ j ∈ range m, pearson (p j) (u j)| ≤ d*δ^3 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj =>
      (hv j hj).trans (mul_le_mul_of_nonneg_left (t j hj) hD)).trans_eq ?_)
    rw [← mul_sum,← mul_sum,hs,mul_one]
  have e (j) (hj : j ∈ range m) :
      log (p j/u j) = log (m*p j) - log (m*u j) := by
    rw [log_div (hp j hj).ne' (pos j hj).ne',
      log_mul (by positivity) (hp j hj).ne',log_mul (by positivity) (pos j hj).ne']
    ring
  refine ⟨pos,?_,?_⟩
  · have eq : (∑ j ∈ range m, forward (p j) (u j)) =
        -empirical m p u + empirical m p p := by
      unfold forward empirical
      rw [sum_sub_distrib,sum_add_distrib,hs,hu,sum_congr rfl (fun j hj =>
        congrArg (fun z => p j*z) (e j hj))]
      simp only [mul_sub,sum_sub_distrib]
      ring
    rw [← eq]
    exact total _ (by norm_num) fun j hj => (b j hj).1
  · have eq : (∑ j ∈ range m, reverse (p j) (u j)) =
        empirical m u u - empirical m u p := by
      have g (j) (hj : j ∈ range m) :
          log (u j/p j) = log (m*u j) - log (m*p j) := by
        rw [← inv_div,log_inv,e j hj]; ring
      unfold reverse empirical
      rw [sum_sub_distrib,sum_add_distrib,hs,hu,sum_congr rfl (fun j hj =>
        congrArg (fun z => u j*z) (g j hj))]
      simp only [mul_sub,sum_sub_distrib]
      ring
    rw [← eq]
    exact total _ (by norm_num) fun j hj => (b j hj).2.1

theorem local_scores (hf : UnitH1 f f') (hc : 0 < c) (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x)
    (hm : 0 < m) (hn : 0 < n) (hr : relative n ≤ 1/2) {X : Fin n → ℝ}
    (hx : Inside X) (h : close f m X) :
    |test f m X - base f m - quadratic f m X| ≤ 2*(n:ℝ)^(-(7/8):ℝ) ∧
    ∀ b : Bool, |linear f m X - train b m X - quadratic f m X| ≤ 4*(n:ℝ)^(-(7/8):ℝ) := by
  have hp (j) (hj : j ∈ range m) := lt_of_lt_of_le (by positivity : 0 < c/m)
    (pr_lower hf hb hm hj)
  obtain ⟨p,a,b⟩ := summed hm hr hp (hf.sum_pr hm)
    (normalized hm hn hx) h
  have e : evaluated n m (masses (data m X)) = masses (data m X) := by
    have z : ¬ ∃ j ∈ range m, masses (data m X) j = 0 := by
      rintro ⟨j,hj,w⟩
      exact (p j hj).ne' w
    funext j; simp only [evaluated,ite_eq_right z]
  have t : relative n ^ 3 = (n:ℝ)^(-(7/8):ℝ) := by
    rw [relative,← rpow_natCast,← rpow_mul (by positivity)]
    norm_num
  rw [← t]
  constructor
  · rw [test,e,base,sub_neg_eq_add]
    exact a
  · intro d
    simp only [linear,train,e,ite_self,sub_neg_eq_add,neg_add_eq_sub]
    exact b

theorem quadratic_mean (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n)
    (hp : ∀ j ∈ range m, 0 < pr f m j) :
    (∫ X, quadratic f m X ∂sampleLaw f n) = (m-1:ℝ)/(2*n) := by
  have a (j) (hj : j ∈ range m) (X : Fin n → ℝ) :
      pearson (pr f m j) (masses (data m X) j) =
      xi f m X j ^ 2 / ((n:ℝ)^2*(2*pr f m j)) := by
    have := hp j hj
    simp only [pearson,masses,data,dite_eq_left (mem_range.mp hj),xi]
    field_simp
  have b (j) (hj : j ∈ range m) :
      (∫ X, pearson (pr f m j) (masses (data m X) j) ∂sampleLaw f n) =
        (1-pr f m j)/(2*n) := by
    have := hp j hj
    simp_rw [a j hj]
    rw [integral_div,integral_xi_sq hf hm]
    field_simp
  have i (j) (_hj : j ∈ range m) : Integrable
      (fun X => pearson (pr f m j) (masses (data m X) j)) (sampleLaw f n) :=
    statistic hf (fun u => pearson (pr f m j) (u j))
  unfold quadratic
  rw [integral_finsetSum _ i,sum_congr rfl b,← sum_div,sum_sub_distrib,
    hf.sum_pr hm,sum_const,card_range,nsmul_eq_mul,mul_one]

end OracleCount.RegularSecond.AIC.LogScore
