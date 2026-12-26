module
public import Penalised.Increment
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def S (θ p : ℝ) (n : ℕ) (q : ℝ) (W : Path) :=
  (1-q)*value (θ/(1-q)) (p/(1-q)) 0 n W
def D (θ p q : ℝ) (n : ℕ) (W : Path) := (S θ p n q W - S θ p n 0 W) / q
def cap (θ p : ℝ) (n : ℕ) (W : Path) :=
  6 * (value θ p (1/2) n W - value θ p (-1/2) n W)

theorem S_int (θ : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : |q| ≤ 1/4) (n : ℕ) :
    Integrable (S θ p n q) wiener :=
  (value_int (θ/(1-q)) (div_nonneg hp (by linarith [(abs_le.mp hq).2] : 0 ≤ 1-q))
    (show |(0:ℝ)| ≤ 1/2 by norm_num) n).const_mul _

theorem D_int (θ : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : |q| ≤ 1/4) (n : ℕ) :
    Integrable (D θ p q n) wiener :=
  ((S_int θ hp hq n).sub (S_int θ hp (q := 0) (by norm_num) n)).div_const _

theorem cap_int (θ : ℝ) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    Integrable (cap θ p n) wiener :=
  ((value_int θ hp (show |(1/2:ℝ)| ≤ 1/2 by norm_num) n).sub
    (value_int θ hp (show |(-1/2:ℝ)| ≤ 1/2 by norm_num) n)).const_mul _

theorem value_mono (θ p : ℝ) (n : ℕ) (W : Path) : Monotone (fun q => value θ p q n W) := by
  intro a b hab
  obtain ⟨l,hl,he⟩ := attained θ p b n W
  have h := risk_secant θ p b a W hl he
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hab) (hl.risk_nonneg W θ)).trans h)

theorem tilt_change (θ p : ℝ) {a b : ℝ} (ha : -1/4 ≤ b) (hb : b ≤ 1/2)
    (n : ℕ) (W : Path) :
    value θ p a n W - value θ p b n W ≤
      |a-b| * (4 * (value θ p (1/2) n W - value θ p (-1/2) n W)) := by
  obtain ⟨l,hl,he⟩ := attained θ p b n W
  have h := risk_secant θ p b (-1/2) W hl he
  have hr := hl.risk_nonneg W θ
  have hm : value θ p b n W ≤ value θ p (1/2) n W := value_mono θ p n W hb
  have hi := risk_secant θ p b a W hl he
  have hj : value θ p a n W - value θ p b n W ≤ (a-b)*total (risk W θ) l := by linarith
  exact hj.trans (mul_le_mul (le_abs_self _) (by nlinarith) hr (abs_nonneg _))

theorem D_bound (θ p : ℝ) {q : ℝ} (hq : |q| ≤ 1/4) (n : ℕ) (W : Path) :
    ‖D θ p q n W‖ ≤ cap θ p n W := by
  have hm : value θ p (-1/2) n W ≤ value θ p (1/2) n W :=
    value_mono θ p n W (by norm_num : (-1/2:ℝ) ≤ 1/2)
  have hc : 0 ≤ cap θ p n W := mul_nonneg (by norm_num) (sub_nonneg.mpr hm)
  by_cases h : q = 0
  · simpa [D,h] using hc
  obtain ⟨hl,hu⟩ := abs_le.mp hq
  have h1 := tilt_change θ p (a := q) (b := 0) (by norm_num) (by norm_num) n W
  have h2 := tilt_change θ p (a := 0) (b := q) (by linarith) (by linarith) n W
  simp only [sub_zero,zero_sub,abs_neg] at h1 h2
  have h3 : value θ p q n W ≤ value θ p (1/2) n W :=
    value_mono θ p n W (show q ≤ 1/2 by linarith)
  obtain ⟨h4,h5⟩ := surrogate_bounds θ p hq n W
  have h6 : 8*q^2 ≤ 2*|q| := by nlinarith [sq_abs q,abs_nonneg q]
  have h7 := mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr hm)
  have h8 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8*q^2 by positivity)
  simp only [D,S,sub_zero,div_one,one_mul,Real.norm_eq_abs,abs_div,cap]
  rw [div_le_iff₀ (abs_pos.mpr h)]
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg (abs_nonneg q) (sub_nonneg.mpr hm)]

end OracleCount.Penalised.Local
