module
public import Penalised.Moment
public import Penalised.Countable
import Mathlib.Tactic

/-! Critical-width scaling. Both constants and the deterministic optimisation
budget may range over bounded sets. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

/-- An actual countably valued near-maximiser for every positive tolerance.
The score uses the sample only, no reference density. -/
theorem exists_fit (n : ℕ) {w δ price : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hp : 0 ≤ price) (hd : 0 < δ) :
    ∃ fit : (Fin n → ℝ) → Bins, Coded fit ∧
      ∀ X, NearMax w δ (lsScore X price) (fit X) := by
  have hu : Valid w {(0,1)} :=
    ⟨(unit_partition (G := 1) (by decide)).free, by simpa using hw'⟩
  exact select_near (fun X => lsScore X price) (measurable_lsScore n price)
    ⟨_,hu⟩ (fun X => ⟨_,fun _ h => lsScore_bound hw hp X h⟩)
    (exists_countable_competitors n price hw) hd

theorem width_window {w : ℕ → ℝ} {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 0 < w n ∧ w n ≤ ε ∧ 1 ≤ n * w n ∧
      (n:ℝ)^(2/3:ℝ) * (w n)^2 ≤ (2*c)^2 ∧
      (n:ℝ)^(2/3:ℝ) / (n*w n) ≤ 2/c := by
  have ht (a : ℝ) (ha : 0 < a) : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hw.eventually_const_lt (show c/2 < c by linarith),
    hw.eventually_lt_const (show c < 2*c by linarith),
    (ht (1/3) (by norm_num)).eventually (eventually_ge_atTop (2*c/ε)),
    (ht (2/3) (by norm_num)).eventually (eventually_ge_atTop (2/c))] with n hn h₁ h₂ h₃ h₄
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let x := (n:ℝ)^(1/3:ℝ)
  let y := (n:ℝ)^(2/3:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have heq : y*x = n := by
    unfold x y
    rw [← Real.rpow_add hn', show (2/3:ℝ)+1/3 = 1 by norm_num, Real.rpow_one]
  have hsq : y = x^2 := by
    unfold x y
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  have hpos : 0 < w n := pos_of_mul_pos_right (lt_trans (by positivity) h₁) hx.le
  have hxw : 1 ≤ x * w n * (2/c) := by
    rw [← mul_div_assoc, le_div_iff₀ hc]
    change c/2 < x * w n at h₁
    linarith
  refine ⟨hn,hpos,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hx
    exact h₂.le.trans ((div_le_iff₀ he).mp h₃)
  · rw [← heq, mul_assoc, mul_comm y]
    exact hxw.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
  · change y * _ ≤ _
    rw [hsq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₂.le _
  · rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)*w n)]
    calc
      y ≤ y * (x * w n * (2/c)) := le_mul_of_one_le_right hy.le hxw
      _ = _ := by rw [← heq]; ring

end OracleCount.Penalised
