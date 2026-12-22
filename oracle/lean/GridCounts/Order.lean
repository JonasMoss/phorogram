module

public import GridCounts.Coarse

/-! The order n^{4/15} G^{1/5} and the critical bin size (G^3/n)^{1/5}. -/

open Real
noncomputable section
@[expose] public section
namespace OracleCount

def gridOrder (n G : ℕ) : ℝ := (n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)

def criticalSize (n G : ℕ) : ℝ := ((G:ℝ)^3/n)^(1/5:ℝ)

variable {n G : ℕ} {T : ℝ}

theorem gridOrder_nonneg : 0 ≤ gridOrder n G := by unfold gridOrder; positivity

theorem criticalSize_pos (hn : 0 < n) (hG : 0 < G) : 0 < criticalSize n G := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < G := by exact_mod_cast hG
  unfold criticalSize; positivity

theorem criticalSize_pow : criticalSize n G^5 = (G:ℝ)^3/n := by
  unfold criticalSize
  rw [← rpow_natCast,← rpow_mul (by positivity)]
  norm_num

theorem gridOrder_sq (hn : 0 < n) (hG : 0 < G) (hT : 0 < T) (hc : (n:ℝ) = T^3) :
    gridOrder n G^2*criticalSize n G = T*G := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < G := by exact_mod_cast hG
  have hT3 : T = (n:ℝ)^(1/3:ℝ) := by
    rw [hc,← rpow_natCast,← rpow_mul hT.le]; norm_num
  have hq : criticalSize n G = (G:ℝ)^(3/5:ℝ)*(n:ℝ)^(-(1/5):ℝ) := by
    unfold criticalSize
    rw [div_rpow (by positivity) h1.le,← rpow_natCast,← rpow_mul h2.le,rpow_neg h1.le]
    norm_num
    rfl
  rw [hq,hT3,gridOrder,mul_pow,← rpow_natCast,← rpow_natCast,← rpow_mul h1.le,← rpow_mul h2.le]
  calc _ = ((n:ℝ)^(4/15*((2:ℕ):ℝ))*(n:ℝ)^(-(1/5):ℝ))*((G:ℝ)^(1/5*((2:ℕ):ℝ))*(G:ℝ)^(3/5:ℝ)) := by ring
    _ = _ := by
      rw [← rpow_add h1,← rpow_add h2]
      norm_num

theorem le_gridOrder (hn : 0 < n) (hG : 0 < G) (hT : 0 < T) (hc : (n:ℝ) = T^3) (h : T ≤ G) :
    T ≤ gridOrder n G := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < G := by exact_mod_cast hG
  have hq := criticalSize_pos hn hG
  have hsq := gridOrder_sq hn hG hT hc
  have hq5 := criticalSize_pow (n := n) (G := G)
  have h3 : T*criticalSize n G ≤ G := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) h2.le ?_
    rw [mul_pow,hq5,hc]
    have : T^5*((G:ℝ)^3/T^3) = T^2*(G:ℝ)^3 := by field_simp
    rw [this]
    calc _ ≤ (G:ℝ)^2*(G:ℝ)^3 := by gcongr
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ gridOrder_nonneg
  refine le_of_mul_le_mul_right ?_ hq
  rw [hsq,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hT.le

theorem critical_drift (hn : 0 < n) (hG : 0 < G) :
    √((n:ℝ)/G)/G*(√(criticalSize n G)*criticalSize n G*criticalSize n G) = 1 := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < G := by exact_mod_cast hG
  have hq := criticalSize_pos hn hG
  have hq5 := criticalSize_pow (n := n) (G := G)
  set q := criticalSize n G
  have e : √((n:ℝ)/G)*√q = G/q^2 := by
    rw [← sqrt_mul (by positivity),← sqrt_sq (show 0 ≤ (G:ℝ)/q^2 by positivity)]
    congr 1
    have h3 : q^5*n = (G:ℝ)^3 := by rw [hq5]; field_simp
    field_simp
    rw [← h3]
    ring
  calc _ = (√((n:ℝ)/G)*√q)*q^2/G := by ring
    _ = 1 := by rw [e]; field_simp

theorem critical_tie (hn : 0 < n) (hG : 0 < G) (h : (G:ℝ)^4 ≤ (n:ℝ)^3) :
    criticalSize n G ≤ (n:ℝ)/G := by
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < G := by exact_mod_cast hG
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
  rw [criticalSize_pow,div_pow,div_le_div_iff₀ h1 (by positivity)]
  calc _ = ((G:ℝ)^4)^2 := by ring
    _ ≤ ((n:ℝ)^3)^2 := by gcongr
    _ = _ := by ring

end OracleCount
