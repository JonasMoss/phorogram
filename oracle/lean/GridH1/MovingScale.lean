module
public import GridH1.CriticalPowers
/-! Scale comparisons with a growing grid factor. -/
open Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

def drift (n : ℕ) : ℝ := (n:ℝ)^(1/3120:ℝ)

theorem drift_pow (n : ℕ) : drift n ^ 13 = bandRoot n := by
  unfold drift bandRoot
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem drift_atTop : Tendsto drift atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3120)).comp tendsto_natCast_atTop_atTop

theorem drift_budget {J M D : ℝ} (hj : 1 ≤ J) (hm : 0 ≤ M) (hd : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop, let F := (J+1)*drift n
      let W := max (4*F^2) (M+1)
      1 ≤ drift n ∧ 1 ≤ F ∧ 4*D*F ≤ bandRoot n ∧ 256*W^6 ≤ bandRoot n := by
  let A := 4*(J+1)^2+(M+1)
  filter_upwards [drift_atTop.eventually (eventually_ge_atTop 1),
    drift_atTop.eventually (eventually_ge_atTop (4*D*(J+1))),
    drift_atTop.eventually (eventually_ge_atTop (256*A^6))] with n h b big F W
  have jf : 1 ≤ J+1 := by linarith
  have jp : 0 < J+1 := by linarith
  have dp : 0 < D := by linarith
  have dw := one_le_pow₀ (n := 2) h
  have w : W ≤ A*drift n^2 := by
    unfold W A F
    rw [mul_pow,add_mul (4*(J+1)^2)]
    apply max_le
    · nlinarith only [mul_nonneg (show 0 ≤ M+1 by linarith) (sq_nonneg (drift n))]
    · exact (le_mul_of_one_le_right (by linarith : 0 ≤ M+1) dw).trans
        (le_add_of_nonneg_left (by positivity))
  rw [← drift_pow]
  refine ⟨h,one_le_mul_of_one_le_of_one_le jf h,?_,?_⟩
  · unfold F
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ drift n)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ h (by decide))
  calc
    _ ≤ 256*(A*drift n^2)^6 := by
      have : 0 ≤ W := le_trans (by positivity : 0 ≤ 4*F^2) (le_max_left _ _)
      gcongr
    _ = 256*A^6*drift n^12 := by ring
    _ ≤ drift n*drift n^12 := by gcongr
    _ = _ := by ring

theorem moving_comparison {n G Q : ℕ} {H T B : ℝ} (hn : 0 < n) (hg : 0 < G)
    (hq : 0 < Q) (bh : 1 ≤ B) (hp : 1 ≤ H) (tp : 0 < T) (cube : (n:ℝ) = T^3)
    (sq : H^2 = (n:ℝ)/G*Q) (qu : (Q:ℝ) ≤ B*criticalSize n G) :
    16*(H/4)*G/n+2*Q ≤ 6*(Q:ℝ) ∧
    (Q:ℝ)*gridOrder n G ≤ B*(H*G/T) := by
  have bp : 0 < B := by linarith
  have hh : 0 < H := by linarith
  have qp := criticalSize_pos hn hg
  have eq : H^2*G = (n:ℝ)*Q := by rw [sq]; field_simp
  constructor
  · rw [div_add' _ _ _ (by positivity),div_le_iff₀ (by positivity)]
    linarith only [eq,mul_le_mul_of_nonneg_right (show H ≤ H^2 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) G)]
  apply le_of_sq_le_sq _ (by positivity)
  have js := gridOrder_sq hn hg tp cube
  calc
    _ = (Q:ℝ)*Q*(T*G)/criticalSize n G := by rw [← js]; field_simp
    _ ≤ (Q:ℝ)*(B*criticalSize n G)*(T*G)/criticalSize n G := by gcongr
    _ = B*(H*G/T)^2 := by
      rw [div_pow,mul_pow,sq,cube]
      field_simp
    _ ≤ B^2*(H*G/T)^2 := by gcongr; nlinarith
    _ = _ := by ring

end OracleCount.GridH1
