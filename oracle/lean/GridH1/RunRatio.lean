module
public import GridH1.TwoRadius

/-! # Choosing the subdivision factor for the run estimate

First take L = 2^j large enough that the logarithmic scan cost fits half
the budget. With L fixed, a small upper bound on T times the parent width
makes the cost of the high-energy parents fit the other half. -/

open Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem width_add_div (N j : ℕ) : width (N+j) = width N / (2:ℝ)^j := by
  unfold width
  rw [pow_add, one_div_pow (2:ℝ) j, mul_one_div]

private theorem scan_ratio {A η : ℝ} (ha : 0 < A) (he : 0 < η) :
    ∃ j : ℕ, 4 ≤ (2:ℝ)^j ∧
      A*(1+log (2*((2:ℝ)^j+6)+3)) ≤ η/2*√((2:ℝ)^j) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max 2 (34*A/η)) (by norm_num : (1:ℝ) < 2)
  let x := (2:ℝ)^k
  have h2 : 2 ≤ x := (le_max_left _ _).trans hk.le
  have hx : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have big : 34*A ≤ x*η := (div_le_iff₀ he).mp ((le_max_right _ _).trans hk.le)
  have x4 : 4 ≤ x^4 := by
    calc (4:ℝ) ≤ 2^4 := by norm_num
      _ ≤ _ := by gcongr
  have lg : 1+log (2*(x^4+6)+3) ≤ 17*x := by
    calc _ ≤ 1+log (17*x^4) := by gcongr; linarith
      _ = 1+log 17 + 4*log x := by
        rw [log_mul (by norm_num) (by positivity),log_pow]; push_cast; ring
      _ ≤ _ := by linarith [log_le_sub_one_of_pos xp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17)]
  refine ⟨k*4,?_⟩
  rw [pow_mul]
  refine ⟨x4,(mul_le_mul_of_nonneg_left lg ha.le).trans ?_⟩
  have root : √(x^4) = x^2 := by rw [show x^4 = (x^2)^2 by ring,sqrt_sq (sq_nonneg _)]
  rw [root]
  linarith only [mul_le_mul_of_nonneg_right big xp.le]

/-- Satisfy RunScales.cost uniformly over all parent depths obeying the cap. -/
theorem run_ratio {η C K : ℝ} (he : 0 < η) (hc : 0 < C) (hk : 0 < K) (c : ℕ) :
    ∃ j : ℕ, 4 ≤ (2:ℝ)^j ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (T : ℝ) (N : ℕ), 0 < T → T*width N ≤ c₀ →
      let L := (2:ℝ)^j
      let e := 1/(4*L)
      (2*c+1:ℝ)*(C*(1+log (2*(L+6)+3))*√(T/width N)) +
        (2:ℝ)^j*(K*T/e) ≤ η*√(T/width (N+j)) := by
  obtain ⟨j,hj,budget⟩ := scan_ratio (by positivity : 0 < (2*c+1:ℝ)*C) he
  let L := (2:ℝ)^j
  let e := 1/(4*L)
  have lp : 0 < L := by positivity
  have ep : 0 < e := by positivity
  let d := η/2*√L*e/(L*K)
  have dp : 0 < d := by positivity
  refine ⟨j,hj,d^2,by positivity,?_⟩
  intro T N tp cap
  have wp := width_pos N
  have refineScale : √(T/width (N+j)) = √L*√(T/width N) := by
    rw [width_add_div,div_div_eq_mul_div,mul_comm T,mul_div_assoc,sqrt_mul lp.le]
  have small : T ≤ d*√(T/width N) := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [mul_pow,sq_sqrt (by positivity),← mul_div_assoc,le_div_iff₀ wp]
    linarith only [mul_le_mul_of_nonneg_right cap tp.le]
  have err : L*(K*T/e) ≤ η/2*√L*√(T/width N) := by
    calc _ ≤ L*(K*(d*√(T/width N))/e) := by gcongr
      _ = _ := by unfold d; field_simp
  dsimp only
  rw [refineScale]
  unfold e L at err
  unfold L
  linarith only [mul_le_mul_of_nonneg_right budget (sqrt_nonneg (T/width N)),err]

end OracleCount.GridH1
