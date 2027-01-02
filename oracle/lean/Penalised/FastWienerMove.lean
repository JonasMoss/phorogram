module
public import Penalised.FastWienerPerturb
import Mathlib.Tactic

/-! A cost estimate in terms of the oscillation on a single window, with no dependence on its position. See oracle/notes/response-tubes.md, From the derivative to the pressure. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerMove
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid WienerFloor WienerPerturb
open scoped Classical

variable {a b l r M δ t : ℝ}

theorem center (W : Path) (a b c : ℝ) :
    xterm W (a,b) = -2*√6*((b-a)*((W a-c)+(W b-c))/2 -
      ((∫ x in a..b, W x)-(b-a)*c)) := by
  simp only [xterm,Local.cross]
  ring

theorem bound (W : Path) (c : ℝ) (ha : a ≤ l) (hb : b ≤ r)
    (ha' : l-a ≤ δ) (hb' : r-b ≤ δ) (hl : b-a ∈ Icc (1/2:ℝ) 2)
    (hr : r-l ∈ Icc (1/2:ℝ) 2) (h : ∀ x ∈ Icc a r, |W x-c| ≤ M)
    (hx : |W a-W l| ≤ δ) (hy : |W b-W r| ≤ δ) (ht : |t| ≤ 1) :
    bill W t (a,b) ≤ bill W t (l,r) + δ * (10000*(1+M^4)) := by
  have hh : |b-a-(r-l)| ≤ δ := abs_le.mpr (by constructor <;> linarith)
  have h₁ := h a ⟨le_rfl,by linarith [hl.1]⟩
  have h₂ := h b ⟨by linarith [hl.1],hb⟩
  have h₃ := h l ⟨ha,by linarith [hr.1]⟩
  have h₄ := h r ⟨by linarith [hr.1],le_rfl⟩
  have hM := (abs_nonneg _).trans h₁
  have hd := (abs_nonneg _).trans hx
  have hc : |cubic (a,b)-cubic (l,r)| ≤ 6*δ := cubic_diff hl hr hh
  have hq : |Local.noise W (a,b)-Local.noise W (l,r)| ≤ 16*δ*M + 16*δ*M^2 := by
    refine square_diff hl hr hh ?_ ?_ ?_
    · exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂])
    · exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h₃,abs_le.mp h₄])
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy])
  have hv : |xterm W (a,b)-xterm W (l,r)| ≤ 6*(2*δ+δ*M+2*δ*M) := by
    have hu : |(W l-c)+(W r-c)| ≤ 2*M :=
      abs_le.mpr (by constructor <;> linarith only [abs_le.mp h₃,abs_le.mp h₄])
    have hw : |(W a-c)+(W b-c)-((W l-c)+(W r-c))| ≤ 2*δ :=
      abs_le.mpr (by constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy])
    have hj := trap_diff hl hh hu hw
    have hk := area_diff W c ha hb ha' hb' h (by linarith [hr.1]) (by linarith [hl.1])
    rw [center W a b c,center W l r c,← mul_sub,abs_mul]
    refine mul_le_mul ?_ (abs_le.mpr (by constructor <;> linarith only [abs_le.mp hj,abs_le.mp hk]))
      (abs_nonneg _) (by norm_num)
    rw [abs_mul,abs_neg,abs_of_nonneg (sqrt_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [show √6 ≤ 3 from sqrt_le_iff.mpr (by norm_num)]
  have h₅ : |t*(xterm W (a,b)-xterm W (l,r))| ≤ 6*(2*δ+δ*M+2*δ*M) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hv
  have h₆ : |t^2*(Local.noise W (a,b)-Local.noise W (l,r))| ≤ 16*δ*M + 16*δ*M^2 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans hq
  have hp : 6 + 6*(2+M+2*M) + (16*M+16*M^2) ≤ 10000*(1+M^4) := by
    linarith only [sq_nonneg (M-1),sq_nonneg (M^2-1),sq_nonneg (M^2)]
  unfold bill
  linarith only [(abs_le.mp hc).2,(abs_le.mp h₅).1,(abs_le.mp h₆).1,mul_le_mul_of_nonneg_left hp hd]

end OracleCount.Penalised.Extreme.Fast.WienerMove
