module
public import GridH1.TwoRadiusBand

/-! Dyadic depths and an integer probe length from a physical run width. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

set_option maxHeartbeats 1600000 in
theorem choose_run_scales {n G j c : ℕ} {lam M η C K R₀ T H w L ρ : ℝ}
    (lp : 0 < lam) (lu : lam ≤ 1) (mp : 0 ≤ M) (mc : 4*M ≤ c)
    (ep : 0 < η) (rp : 1 ≤ R₀) (rl : R₀ ≤ H) (tp : 0 < T) (gp : 0 < G)
    (wp : 0 < w) (wu : w ≤ 1) (cap : T*w ≤ 1)
    (lj : L = 2^j) (large : 4 ≤ L) (mesh : 2*L ≤ G*(lam*w))
    (rad : 2*L*H^2 ≤ n*(lam*w)) (lg : 1+log n ≤ √(T/w))
    (few : (2*(c:ℝ)+1)*(2*ρ) ≤ η/2)
    (cost : ∀ N, width N ≤ lam*w →
      (2*c+1:ℝ)*(C*(1+Real.log (2*(L+6)+3))*√(T/width N)) +
        (2:ℝ)^j*(K*T/(1/(4*L))) ≤ η*√(T/width (N+j))) :
    ∃ (N D Q : ℕ) (R : ℝ),
      RunScales n G N j D Q c lam M η C K R₀ T H R w (1/(4*L)) L (ρ*√(T/w)) ∧
      2*(Q:ℝ)/G ≤ w ∧ n*(lam*w) ≤ 2*L*R^2 := by
  have hp : 0 < H := by linarith
  have Lp : 0 < L := by linarith
  have lw : lam*w ≤ w := mul_le_of_le_one_left wp.le lu
  obtain ⟨D,dl,du⟩ := band_depth wp wu
  obtain ⟨N,nl,nu⟩ := band_depth (by positivity : 0 < lam*w/2) (by linarith)
  replace nu : width N ≤ lam*w := by linarith
  have d := width_pos (N+j)
  have eq : L*width (N+j) = width N := by
    rw [lj,show width (N+j) = width j*width N by unfold width; rw [← pow_add,add_comm j N],
      ← mul_assoc,show (2:ℝ)^j*width j = 1 by exact_mod_cast width_mul j,one_mul]
  have dw : width (N+j) ≤ w := (width_anti.antitone (Nat.le_add_right _ _)).trans (nu.trans lw)
  have one : 1 ≤ G*width (N+j) := by
    apply le_of_mul_le_mul_left _ Lp
    linarith only [mesh,mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg G),
      congrArg (fun x => (G:ℝ)*x) eq]
  have h2 : H^2 ≤ n*width (N+j) := by
    apply le_of_mul_le_mul_left _ Lp
    linarith only [rad,mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg n),
      congrArg (fun x => (n:ℝ)*x) eq]
  let Q := ⌈G*width (N+j)⌉₊
  have qp : 0 < Q := Nat.ceil_pos.mpr (by positivity)
  have low : width (N+j) ≤ (Q:ℝ)/G :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le (Nat.le_ceil _))
  have high : (Q:ℝ)/G ≤ 2*width (N+j) := by
    rw [div_le_iff₀ (by positivity)]
    unfold Q
    linarith only [one,Nat.ceil_lt_add_one (show 0 < (G:ℝ)*width (N+j) by positivity).le]
  let R := √((n:ℝ)/G*Q)
  have sq : R^2 = (n:ℝ)/G*Q := sq_sqrt (by positivity)
  have r2 : n*width (N+j) ≤ R^2 := by
    rw [sq,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left low (Nat.cast_nonneg n)
  have hr : H ≤ R := le_of_sq_le_sq (h2.trans r2) (sqrt_nonneg _)
  have r3 : n*width N ≤ L*R^2 := by
    rw [← eq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left r2 Lp.le
  have mesh' : lam/G ≤ width (N+j) := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact lu.trans one
  have fine : 2*(Q:ℝ)/G ≤ 4*width (N+j) := by rw [mul_div_assoc]; linarith
  refine ⟨N,D,Q,R,⟨qp,wp,by positivity,rl.trans hr,hr,sq,by linarith,r3,nu,?_,?_,
    mesh',h2,?_,mesh'.trans (dw.trans dl),h2.trans (by gcongr; exact dw.trans dl),?_,
    ?_,?_,?_,cost N nu⟩,?_,?_⟩
  · field_simp
    linarith only [r3]
  · exact lg.trans (sqrt_le_sqrt (div_le_div_of_nonneg_left tp.le (width_pos N) (nu.trans lw)))
  · linarith [mul_le_mul_of_nonneg_left dw tp.le]
  · linarith [mul_le_mul_of_nonneg_left du tp.le]
  · linarith only [mul_le_mul_of_nonneg_left fine mp,mul_le_mul_of_nonneg_right mc d.le]
  · linarith only [mul_le_mul_of_nonneg_left dl mp,mul_le_mul_of_nonneg_right mc (width_pos D).le,
      mul_nonneg mp wp.le]
  · have comp : √(T/w) ≤ 2*√(T/width D) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by have := width_pos D; positivity),
        ← mul_div_assoc,div_le_div_iff₀ wp (width_pos D)]
      linarith [mul_le_mul_of_nonneg_left du tp.le,mul_pos tp wp]
    linarith only [mul_le_mul_of_nonneg_left comp ep.le,
      mul_le_mul_of_nonneg_right few (sqrt_nonneg (T/w))]
  · exact fine.trans ((mul_le_mul_of_nonneg_right large d.le).trans (eq.trans_le (nu.trans lw)))
  · linarith only [mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg n),r3]

end OracleCount.GridH1
