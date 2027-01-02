module

public import GridH1.SparseCells

/-! Uniform sparse-cell estimate in the intermediate range. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

variable {f g : ℝ → ℝ} {lam M : ℝ}

private theorem sparse_discard {n G : ℕ} {x K H δ : ℝ}
    (hk : 0 < K) (hd : 0 < δ) (hx : 1 ≤ x)
    (sz : (n:ℝ) = x^12) (gl : x^9 ≤ G) (hh : 2 ≤ H) (hp : (n:ℝ)^2 ≤ H^5*G)
    (lg : 1 + log n ≤ 13*x) (big : 4*(K+832^3) ≤ δ*x) :
    K*x^4 + countDiscard n H ≤ δ/2*(H*G/x^4) := by
  have xp : 0 < x := by linarith
  have gp : (0:ℝ) < G := lt_of_lt_of_le (by positivity) gl
  have h : 0 < H := by linarith
  have low : x^4*x ≤ H*G/x^4 := by
    rw [le_div_iff₀ (by positivity)]
    exact (show x^4*x*x^4 = x^9 by ring).trans_le
      (gl.trans (le_mul_of_one_le_left gp.le (by linarith)))
  have a : K*x^4 ≤ δ/4*(H*G/x^4) := by
    linarith only [mul_le_mul_of_nonneg_right (show 4*K ≤ δ*x by linarith) (show 0 ≤ x^4 by positivity),
      mul_le_mul_of_nonneg_left low hd.le]
  have b : countDiscard n H ≤ δ/4*(H*G/x^4) := by
    unfold countDiscard
    split
    · positivity
    next small =>
      have c : H^3 ≤ δ/4*x^8 := by
        calc
          _ ≤ (832*x)^3 := by gcongr; linarith
          _ = 832^3*x^3 := by ring
          _ ≤ (δ*x/4)*x^3 := by gcongr; linarith
          _ = δ/4*x^4 := by ring
          _ ≤ _ := by gcongr; norm_num
      rw [sz] at hp ⊢
      field_simp
      apply le_of_mul_le_mul_right _ (show 0 < H^3 by positivity)
      linarith only [mul_le_mul_of_nonneg_left hp hd.le,
        mul_le_mul_of_nonneg_right c (show 0 ≤ 4*x^16 by positivity)]
  linarith

set_option maxHeartbeats 800000 in
theorem grid_sparse_limit (hf : PosDens f g lam) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ (G N : ℕ) (T H : ℝ),
      (n:ℝ) = T^3 → (n:ℝ)^(3/4:ℝ) ≤ G → G ≤ n^2 →
      2 ≤ H → (n:ℝ)^2 ≤ H^5*G → 16*M*((n:ℝ)/G) ≤ H →
      lam/G ≤ width N → H^2 ≤ n*width N → T*width N ≤ 2 →
      (iidLaw (densLaw f) n).real
        {X | ¬ SparseCells f X G N H (η*√(T/width N)) (δ*(H*G/T))} ≤ ε := by
  obtain ⟨η,K,j,ep,kp,est⟩ := grid_sparse_cells hf bound hd he
  refine ⟨η,ep,?_⟩
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop 2, grow.eventually_ge_atTop (2*2^j),
    grow.eventually_ge_atTop (6/ε),grow.eventually_ge_atTop (26/η),
    grow.eventually_ge_atTop (4*(K+832^3)/δ)] with n xo xj xe xl xb G N T H hn gl up hh hp sz sp rad cap
  let x := (n:ℝ)^(1/12:ℝ)
  change 2 ≤ x at xo
  have hx : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have eq : (n:ℝ) = x^12 := by
    unfold x
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have tx : T = x^4 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    change T^3 = (x^4)^3
    rw [← hn,eq]; ring
  have xt : x ≤ T := (le_self_pow₀ hx (by decide : 4 ≠ 0)).trans_eq tx.symm
  have t2 : 2 ≤ T := xo.trans xt
  have tp : 0 < T := by linarith
  have g9 : x^9 ≤ G := by
    unfold x
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    exact gl
  have tg : T ≤ G := by rw [tx]; exact (pow_le_pow_right₀ hx (by decide : 4 ≤ 9)).trans g9
  have hw := width_pos N
  have tu : T ≤ 2*√(T/width N) := by
    rw [← div_le_iff₀' (by norm_num : (0:ℝ)<2)]
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ hw]
    nlinarith only [mul_le_mul_of_nonneg_left cap tp.le,tp]
  have logx : 1+log n ≤ 13*x := by
    have l := log_le_rpow_div (Nat.cast_nonneg n) (by norm_num : (0:ℝ)<1/12)
    unfold x at xo ⊢
    linarith
  refine est n G N T H t2 hn tg up hh sz sp rad ?_ tu ?_ ?_ ?_
  · apply (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le.mp
    have w := width_mul N
    push_cast at w
    apply le_of_mul_le_mul_right _ hw
    change 2*2^j ≤ x at xj
    nlinarith only [mul_le_mul_of_nonneg_right (xj.trans xt) hw.le,cap,w]
  · have xn : x ≤ n := by rw [eq]; exact le_self_pow₀ hx (by decide : 12 ≠ 0)
    have ne := (div_le_iff₀ he).mp (show 6/ε ≤ x from xe)
    rw [div_le_div_iff₀ (xp.trans_le xn) (by norm_num)]
    nlinarith
  · have v := (div_le_iff₀ ep).mp (show 26/η ≤ x from xl)
    have xx : x*x ≤ T := by rw [tx,←sq]; gcongr; norm_num
    nlinarith only [logx, mul_le_mul_of_nonneg_right v xp.le,
      mul_le_mul_of_nonneg_left (xx.trans tu) ep.le]
  · rw [tx]
    exact sparse_discard kp hd hx eq g9 hh hp logx
      ((div_le_iff₀ hd).mp xb |>.trans_eq (mul_comm _ _))
end OracleCount.GridH1
