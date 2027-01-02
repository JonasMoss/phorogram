module

public import PseudoRegular.Prefix
import Mathlib.Tactic

/-! Pathwise comparison of centered squares before and after moving endpoints. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

theorem centered_change {b d p q x y η : ℝ} (hb : 0 < b) (hd : 0 < d) (hq : 0 ≤ q)
    (he : 0 < η) (he' : η ≤ 1) (hw : |d-b| ≤ η*b) :
    |(x^2-p)/b - (y^2-q)/d| ≤ 3*η*((y^2+q)/d) +
      ((1+1/η)*(x-y)^2 + |p-q|)/b := by
  have ha : |x^2-y^2| ≤ η*y^2 + (1+1/η)*(x-y)^2 := by
    rw [abs_le]
    constructor
    · field_simp
      nlinarith [sq_nonneg (η*y+(x-y)),mul_nonneg he.le (sq_nonneg (x-y))]
    · field_simp
      nlinarith [sq_nonneg (η*y-(x-y))]
  have heq : (x^2-p)/b - (y^2-q)/d =
      ((x^2-y^2)-(p-q))/b + (d-b)/b * ((y^2-q)/d) := by field_simp; ring
  have hw' : d ≤ 2*b := by linarith [(abs_le.mp hw).2,mul_le_of_le_one_left hb.le he']
  have h1 : η*y^2/b ≤ 2*η*((y^2+q)/d) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hw' (sq_nonneg y),mul_nonneg hb.le hq]
  have h2 : |(y^2-q)/d| ≤ (y^2+q)/d := by
    rw [abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> nlinarith) hd.le
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hb,abs_mul,abs_div,abs_of_pos hb]
  have h3 := mul_le_mul ((div_le_iff₀ hb).mpr hw) h2 (abs_nonneg _) he.le
  have h4 := div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add_left ha |p-q|)) hb.le
  rw [add_div,add_div] at h4
  rw [add_div ((1+1/η)*(x-y)^2)]
  linarith only [h1,h3,h4]


def centeredBin (μ : Measure ℝ) (n : ℕ) (w : Batch) (l r : ℝ) :=
  (residual μ n w l r ^ 2 - n * μ.real (Ico l r)) / (n*(r-l))

/-- The left and right endpoints are rounded down. Each moves across at most
v expected observations. The rounded and original intervals overlap. -/
theorem bin_change {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} (w : Batch)
    {l r L R η v b : ℝ} (hl : L ≤ l) (hm : l ≤ R) (hr : R ≤ r)
    (hb : 0 < b) (hb' : b ≤ n*(r-l)) (hd : 0 < n*(R-L))
    (he : 0 < η) (he' : η ≤ 1) (hw : |n*(R-L)-n*(r-l)| ≤ η*b)
    (hvL : n*μ.real (Ico L l) ≤ v) (hvR : n*μ.real (Ico R r) ≤ v) :
    |centeredBin μ n w l r - centeredBin μ n w L R| ≤
      3*η*((residual μ n w L R ^ 2 + n*μ.real (Ico L R))/(n*(R-L))) +
      ((1+1/η)*2*(residual μ n w L l ^ 2 + residual μ n w R r ^ 2) + v)/b := by
  have hres : residual μ n w l r - residual μ n w L R =
      residual μ n w R r - residual μ n w L l := by
    rw [residual_split n w hm hr,residual_split n w hl hm]
    ring
  have hmass : |n*μ.real (Ico l r) - n*μ.real (Ico L R)| ≤ v := by
    rw [mass_split μ hm hr,mass_split μ hl hm,abs_le]
    have hnn (a b : ℝ) := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (measureReal_nonneg (μ := μ) (s := Ico a b))
    constructor <;> linarith [hnn L l,hnn R r]
  unfold centeredBin
  refine (centered_change (hb.trans_le hb') hd (by positivity) he he'
    (hw.trans (mul_le_mul_of_nonneg_left hb' he.le))).trans ?_
  apply add_le_add le_rfl
  refine (div_le_div_of_nonneg_right (add_le_add ?_ hmass) (hb.trans_le hb').le).trans
    (div_le_div_of_nonneg_left (by have := (abs_nonneg _).trans hmass; positivity) hb hb')
  rw [hres,mul_assoc (1+1/η)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (residual μ n w L l +
    residual μ n w R r)]) (by positivity)

end OracleCount.PseudoRegular
