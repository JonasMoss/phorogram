module
public import Penalised.ClockDrift
import Mathlib.Tactic

/-! Complete blocks in a fixed interval cover each interior point eventually.
The right-closed convention chooses the earlier block at a grid point. -/
open Filter Topology Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def gridCount (a b w : ℝ) (J : ℕ) := ⌊(b-a)/(w*J)⌋₊

def gridStart (a w : ℝ) (J i : ℕ) := a+i*(w*J)

theorem grid_cover {a b c : ℝ} {J : ℕ} {w : ℕ → ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hJ : 0 < J) (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    let k := fun n => gridCount a b (w n) J
    let x := fun n (i : Fin (k n)) => gridStart a (w n) J i.val
    (∀ᶠ n in atTop, (∀ i, a ≤ x n i) ∧ (∀ i, x n i+w n*J ≤ b) ∧
      (∀ i j, i<j → x n i+w n*J ≤ x n j)) ∧
    (∀ y ∈ Ioo a b, ∀ᶠ n in atTop, ∃ i, y ∈ Ioc (x n i) (x n i+w n*J)) := by
  intro k x
  have hJ' : (0:ℝ) < J := by positivity
  constructor
  · filter_upwards [width_window hc zero_lt_one hw] with n hn
    have hp := hn.2.1
    have hd : 0 < w n * J := by positivity
    have hk : (k n:ℝ) * (w n*J) ≤ b-a :=
      (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hd.le))
    refine ⟨fun i => le_add_of_nonneg_right (by positivity), fun i => ?_, fun i j hij => ?_⟩
    · have hi : (i.val:ℝ)+1 ≤ k n := by exact_mod_cast i.isLt
      unfold x gridStart
      linarith [mul_le_mul_of_nonneg_right hi hd.le]
    · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
      unfold x gridStart
      linarith [mul_le_mul_of_nonneg_right hi hd.le]
  · intro y hy
    filter_upwards [width_window hc (div_pos (sub_pos.mpr hy.2) hJ') hw] with n hn
    let d := w n*J
    have hd : 0 < d := mul_pos hn.2.1 hJ'
    have hb : d ≤ b-y := (le_div_iff₀ hJ').mp hn.2.2.1
    let m := ⌈(y-a)/d⌉₊
    have hm : 0 < m := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hy.1) hd)
    let i := m-1
    have hi : i+1 = m := Nat.sub_add_cancel hm
    have hl : (i:ℝ)*d < y-a := by
      rw [← lt_div_iff₀ hd,← Nat.lt_ceil]
      exact Nat.lt_of_succ_le hi.le
    have hu : y-a ≤ ((i:ℝ)+1)*d := by
      rw [← div_le_iff₀ hd, ← Nat.cast_add_one,hi]
      exact Nat.le_ceil _
    have hki : i < k n := by
      change i+1 ≤ ⌊(b-a)/d⌋₊
      rw [Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr hab) hd.le),le_div_iff₀ hd,
        Nat.cast_add_one]
      linarith
    refine ⟨⟨i,hki⟩,?_⟩
    change y ∈ Ioc (a+i*d) (a+i*d+d)
    constructor <;> linarith

end OracleCount.Penalised.Local
