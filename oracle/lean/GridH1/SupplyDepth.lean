module
public import GridH1.DyadicSupply
public import GridH1.BandHoles

/-! Choose the supply depth after the shortest physical width is fixed. -/
open Set Real MeasureTheory Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

theorem supply_depth {n : ℕ} {T H w lam K L : ℝ} (lp : 0 < lam) (ht : 2 ≤ T)
    (hn : (n:ℝ) = T^3) (hh : 1 ≤ H) (hu : H ≤ T)
    (hl : L ≤ H) (hk : 8/lam ≤ K) (rad : K*H^2 ≤ n*w) :
    ∃ N, L ≤ n*width N ∧ H/4 ≤ √(n*width N) ∧ width N ≤ lam*w/4 := by
  have hp : 0 < H := by linarith
  have tp : 0 < T := by linarith
  have np : (0:ℝ) < n := by rw [hn]; positivity
  have ub : H^2/(n:ℝ) ≤ 1 := by
    rw [div_le_one np,hn]
    exact (pow_le_pow_left₀ hp.le hu 2).trans (pow_le_pow_right₀ (by linarith) (by decide))
  obtain ⟨N,lo,hi⟩ := band_depth (by positivity : 0 < H^2/(n:ℝ)) ub
  have lower := (div_le_iff₀' np).mp lo
  refine ⟨N,by nlinarith only [lower,hl,hh],le_sqrt_of_sq_le (by nlinarith only [lower,sq_nonneg H]),?_⟩
  have span := (mul_le_mul_of_nonneg_right hk (sq_nonneg H)).trans rad
  rw [div_mul_eq_mul_div,div_le_iff₀ lp] at span
  refine hi.trans ?_
  field_simp
  linarith only [span]

theorem fine_grid_size {n G : ℕ} {T D : ℝ} (hn : 0 < n)
    (te : (n:ℝ)^(1/3:ℝ) = T) (gl : (n:ℝ)^(3/4:ℝ) ≤ G)
    (dt : D ≤ T) : 0 < G ∧ n^3 ≤ G^4 ∧ D*T ≤ G := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by exact_mod_cast (show (0:ℝ) < G from lt_of_lt_of_le (by positivity) gl),?_,?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) gl 4)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  · refine (mul_le_mul_of_nonneg_right dt (by rw [← te]; positivity)).trans ?_
    rw [← sq,← te,← Real.rpow_mul_natCast (by positivity)]
    exact (rpow_le_rpow_of_exponent_le one (by norm_num)).trans gl

end OracleCount.GridH1
