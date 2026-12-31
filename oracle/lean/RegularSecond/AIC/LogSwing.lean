module
public import RegularSecond.AIC.LogAway
public import Information.Concentration

/-! # The training contrast exceeds its mean minus a small amount
See oracle/notes/regular-ranking.md section 15.15. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise OracleCount.RegularSecond.Upper
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c C F A : ℝ} {X : Fin n → ℝ}

/-- One cell's contribution to the training contrast. -/
def term (n m k : ℕ) := -((k:ℝ)/n * log (m*((k:ℝ)/n)))

theorem train_term : train false m X = ∑ j ∈ range m, term n m (count (1/m) 0 X (j:ℤ)) := by
  simp only [train,Bool.false_eq_true,ite_false,empirical]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  simp only [masses,data,dite_eq_left (mem_range.mp hj),term]

theorem term_step (hm : 0 < m) (hm' : m ≤ n^2) (hl : 1 ≤ log (n:ℝ)) {k : ℕ} (hk : k < n) :
    |term n m (k+1) - term n m k| ≤ 3*log n/n := by
  have n0 : 0 < n := by omega
  have np : (0:ℝ) < n := by exact_mod_cast n0
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have lm0 : 0 ≤ log (m:ℝ) := log_natCast_nonneg m
  have lm : log (m:ℝ) ≤ 2*log n := by
    have : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hm'
    calc _ ≤ log ((n:ℝ)^2) := log_le_log mp this
      _ = _ := by rw [log_pow]; norm_num
  have k1 : (0:ℝ) < k+1 := by positivity
  have lk0 : 0 ≤ log ((k:ℝ)+1) := log_nonneg (by linarith [show (0:ℝ) ≤ k by positivity])
  have lk : log ((k:ℝ)+1) ≤ log n := log_le_log k1 (by exact_mod_cast hk)
  have e1 : term n m (k+1) = -(((k:ℝ)+1)*(log m - log n + log ((k:ℝ)+1)))/n := by
    unfold term; push_cast
    rw [log_mul mp.ne' (by positivity),log_div k1.ne' np.ne']; ring
  rcases Nat.eq_zero_or_pos k with rfl|kp
  · rw [e1]
    unfold term
    simp only [Nat.cast_zero,zero_div,zero_mul,neg_zero,sub_zero,zero_add,log_one,add_zero,
      one_mul]
    rw [abs_div,abs_of_pos np]
    apply div_le_div_of_nonneg_right _ np.le
    rw [abs_le]
    constructor <;> linarith
  · have kp' : (0:ℝ) < k := by exact_mod_cast kp
    have e2 : term n m k = -((k:ℝ)*(log m - log n + log k))/n := by
      unfold term
      rw [log_mul mp.ne' (by positivity),log_div kp'.ne' np.ne']; ring
    have g0 : log (k:ℝ) ≤ log ((k:ℝ)+1) := log_le_log kp' (by linarith)
    have g1 : k*(log ((k:ℝ)+1) - log k) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos k1 kp')) kp'.le
      rw [log_div k1.ne' kp'.ne'] at this
      refine this.trans (le_of_eq ?_)
      field_simp; ring
    have g2 : 0 ≤ k*(log ((k:ℝ)+1) - log k) := mul_nonneg kp'.le (by linarith)
    have e3 : term n m (k+1) - term n m k =
        -(log m - log n + log ((k:ℝ)+1) + k*(log ((k:ℝ)+1) - log k))/n := by
      rw [e1,e2]; ring
    rw [e3,abs_div,abs_of_pos np]
    apply div_le_div_of_nonneg_right _ np.le
    rw [abs_le]
    constructor <;> linarith

theorem train_change (hm : 0 < m) (hm' : m ≤ n^2) (hl : 1 ≤ log (n:ℝ)) (i : Fin n)
    (x y : Fin n → ℝ) (h : ∀ j, j ≠ i → x j = y j) :
    |train false m x - train false m y| ≤ 6*log n/n := by
  classical
  let R := fun j : ℕ => ((univ.erase i).filter fun k => bin (1/(m:ℝ)) 0 (x k) = (j:ℤ)).card
  have Rn (j) : R j < n := by
    refine (card_filter_le _ _).trans_lt ?_
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    have := i.isLt
    omega
  have cnt (z : Fin n → ℝ) (hz : ∀ j, j ≠ i → x j = z j) (j : ℕ) :
      count (1/m) 0 z (j:ℤ) = R j + if bin (1/(m:ℝ)) 0 (z i) = (j:ℤ) then 1 else 0 := by
    have e : (count (1/m) 0 z (j:ℤ) : ℝ) =
        (R j + if bin (1/(m:ℝ)) 0 (z i) = (j:ℤ) then 1 else 0 : ℕ) := by
      rw [count_eq_sum,← add_sum_erase _ _ (mem_univ i)]
      push_cast
      rw [add_comm]
      congr 1
      simp only [R,card_filter]
      push_cast
      refine sum_congr rfl fun k hk => ?_
      rw [hz k (ne_of_mem_erase hk)]
    exact_mod_cast e
  have step (z : Fin n → ℝ) (hz : ∀ j, j ≠ i → x j = z j) :
      |train false m z - ∑ j ∈ range m, term n m (R j)| ≤ 3*log n/n := by
    have b0 : 0 ≤ 3*log (n:ℝ)/n := by positivity
    rw [train_term,← sum_sub_distrib]
    by_cases ex : ∃ j ∈ range m, bin (1/(m:ℝ)) 0 (z i) = (j:ℤ)
    · obtain ⟨j,hj,e⟩ := ex
      rw [sum_eq_single_of_mem j hj]
      · rw [cnt z hz,ite_eq_left e]
        exact term_step hm hm' hl (Rn j)
      · intro k _ ne
        have : ¬ bin (1/(m:ℝ)) 0 (z i) = (k:ℤ) := by rw [e]; exact_mod_cast ne.symm
        rw [cnt z hz,ite_eq_right this,add_zero,sub_self]
    · rw [sum_eq_zero]
      · rwa [abs_zero]
      · intro k hk
        have : ¬ bin (1/(m:ℝ)) 0 (z i) = (k:ℤ) := fun e => ex ⟨k,hk,e⟩
        rw [cnt z hz,ite_eq_right this,add_zero,sub_self]
  have a := step x (fun _ _ => rfl)
  have b := step y h
  have e : 6*log (n:ℝ)/n = 3*log n/n + 3*log n/n := by ring
  rw [e]
  rw [abs_sub_comm] at b
  exact (abs_sub_le _ _ _).trans (add_le_add a b)

theorem train_bounded (m n : ℕ) : ∃ B : ℝ, ∀ X : Fin n → ℝ, |train false m X| ≤ B := by
  let a := fun v : Fin m → Fin (n+1) => -empirical m (masses v) (masses v)
  exact ⟨∑ v, |a v|,fun X => single_le_sum (f := fun v => |a v|)
    (fun _ _ => abs_nonneg _) (mem_univ (data m X))⟩

theorem measurable_train : Measurable (@train n false m) := by
  have h := (measurable_observed (n := n) (f := fun _ => 0) (m := m) (t := 0) none).sub_const
    ((m-1:ℝ)/n)
  convert h using 1
  funext X
  simp [observed,classical]

/-- The training contrast is not much below its mean, at every count through n^2. -/
theorem swing (hf : UnitH1 f f') :
    Strong f fun n X => ∀ m : ℕ, 0 < m → m ≤ n^2 →
      (∫ Y, train false m Y ∂sampleLaw f n) - 20*log n*√(log n/n) ≤ train false m X := by
  refine ⟨2,two_pos,?_⟩
  filter_upwards [log_ge 1,eventually_ge_atTop 2] with n hl hn
  have := hf.isProbability_sample n
  have np : (0:ℝ) < n := by positivity
  have lp : 0 < log (n:ℝ) := by linarith
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (union_twenty hf hn
    (A := fun m => {X | m ≤ n^2 ∧ train false m X ≤
      (∫ Y, train false m Y ∂sampleLaw f n) - 20*log n*√(log n/n)}) fun m hm _ => ?_)
  · intro X fail
    by_contra bad
    apply fail
    intro m hm hm'
    by_contra! h
    exact bad ⟨m,hm,hm'.trans (Nat.pow_le_pow_right (by omega) (by norm_num)),hm',h.le⟩
  · by_cases hm' : m ≤ n^2
    · obtain ⟨B,hB⟩ := train_bounded m n
      have : IsProbabilityMeasure (dlaw f) := hf.isProbability
      have t := OracleCount.Information.lower_tail (P := dlaw f) (measurable_train (n := n) (m := m))
        hB (by positivity : 0 ≤ 6*log (n:ℝ)/n) (train_change hm hm' hl)
        (show 0 ≤ 20*log n*√(log n/n) by positivity)
      refine (measureReal_mono (fun X (h : X ∈ {X | _ ∧ _}) => h.2)
        (measure_ne_top (sampleLaw f n) _)).trans (t.trans ?_)
      have e : -2*(20*log (n:ℝ)*√(log n/n))^2/(n*(6*log n/n)^2) = -(200/9*log n) := by
        rw [mul_pow,sq_sqrt (by positivity)]; field_simp; norm_num
      rw [e]
      have a : exp (-(200/9*log (n:ℝ))) ≤ exp (-(20*log n)) := exp_le_exp.mpr (by linarith)
      have b : (1:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [exp_pos (-(20*log (n:ℝ)))]
    · rw [show {X : Fin n → ℝ | m ≤ n^2 ∧ train false m X ≤ _} = ∅ by
        ext X; simp [hm'],measureReal_empty]
      positivity

end OracleCount.RegularSecond.AIC.LogScore
