module
public import Penalised.FastWienerClock
import Mathlib.Tactic

/-! Bounds on one selected interval by a deterministic window. See oracle/notes/response-dilation.md, Model and finite horizons. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerEdge
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock
open scoped Classical

variable {W : Path} {a b c h M t : ℝ} {e : Bin}

def mag (W : Path) (e : Bin) :=
  |cubic e| + 1 + |xterm W e| + |Local.noise W e|

theorem basic (W : Path) (e : Bin) :
    0 ≤ mag W e ∧ |cubic e| ≤ mag W e ∧ 1 ≤ mag W e ∧
      |xterm W e| ≤ mag W e ∧ |Local.noise W e| ≤ mag W e := by
  unfold mag
  have := abs_nonneg (cubic e)
  have := abs_nonneg (xterm W e)
  have := abs_nonneg (Local.noise W e)
  constructor <;> [linarith;skip]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem abs_bill (W : Path) (e : Bin) (ht : |t| ≤ 1) : |bill W t e| ≤ mag W e := by
  have ht' : |t^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
  refine (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add ?_ ?_)) ?_)
  · simpa using abs_add_le (cubic e) 1
  · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht'

theorem integral_bound (W : Path) (c : ℝ) (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, |W x-c| ≤ M) :
    |(∫ x in a..b, W x) - (b-a)*c| ≤ M*(b-a) := by
  have hi : ‖∫ x in a..b, W x-c‖ ≤ M*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hab]
    exact fun x hx => by rw [Real.norm_eq_abs]; exact h x ⟨hx.1.le,hx.2⟩
  rwa [Real.norm_eq_abs,intervalIntegral.integral_sub (W.continuous.intervalIntegrable ..)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,abs_of_nonneg (sub_nonneg.mpr hab)] at hi

theorem local_mag (hw : b-a ∈ Icc (1/2:ℝ) 2) (hm : 0 ≤ M)
    (hh : ∀ x ∈ Icc a b, |W x-c| ≤ M) :
    mag W (a,b) ≤ 50 * (1+M^2) := by
  have hab : a < b := by linarith [hw.1]
  have ha := hh a ⟨le_rfl,hab.le⟩
  have hb := hh b ⟨hab.le,le_rfl⟩
  have hx : |xterm W (a,b)| ≤ 24*M := by
    have hi := abs_le.mp (integral_bound W c hab.le hh)
    have hj := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (sub_nonneg.mpr hab.le)
    have hk := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (sub_nonneg.mpr hab.le)
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 (sub_nonneg.mpr hab.le)
    have hr := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (sub_nonneg.mpr hab.le)
    have hu := mul_le_mul_of_nonneg_right hw.2 hm
    have he : |(b-a)*(W a+W b)/2 - ∫ x in a..b, W x| ≤ 4*M :=
      abs_le.mpr (by constructor <;> linarith)
    simp only [xterm,Local.cross,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (sqrt_nonneg _)]
    have hv : √6 ≤ 3 := sqrt_le_iff.mpr (by norm_num)
    linarith only [mul_le_mul hv he (abs_nonneg _) (by norm_num)]
  have hq : |Local.noise W (a,b)| ≤ 8*M^2 := by
    have he : |W b-W a| ≤ 2*M := abs_le.mpr (by constructor <;> linarith [abs_le.mp ha,abs_le.mp hb])
    have hg := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hg
    simp only [Local.noise,abs_of_nonneg (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hab.le))]
    rw [div_le_iff₀ (sub_pos.mpr hab)]
    linarith only [hg,mul_le_mul_of_nonneg_right hw.1 (sq_nonneg M)]
  have hc : |cubic (a,b)| ≤ 4 := by
    have := sub_pos.mpr hab
    simp only [cubic,abs_of_pos (by positivity : 0 < (b-a)^3/2)]
    linarith only [pow_le_pow_left₀ this.le hw.2 3]
  unfold mag
  linarith [sq_nonneg (M-1),sq_nonneg M]

theorem window (hw : e.2-e.1 ∈ Icc (1/2:ℝ) 2) (hd : 0 < h)
    (ha : a ≤ e.1) (hb : e.2 ≤ a+h) (W : Path) :
    mag W e ≤ 50*(1 + amp a h W ^ 2) :=
  local_mag hw (WienerClock.nonneg W a hd) fun _ hx => point W hd ⟨ha.trans hx.1,hx.2.trans hb⟩

end OracleCount.Penalised.Extreme.Fast.WienerEdge
