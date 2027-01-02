module

public import Count.Sample

/-! Pack separated points near either endpoint, allowing one interior point. -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.CrossSlots
variable {l r u v : ℝ}

def slot (l r a b x : ℝ) : ℕ :=
  if x-l < a then ⌊(x-l)/b⌋₊ else
  if r-x < a then ⌈a/b⌉₊ + ⌊(r-x)/b⌋₊ else 2*⌈a/b⌉₊

theorem slot_lt {a b x : ℝ} (hb : 0 < b) (hx : x ∈ Icc l r) :
    slot l r a b x < 2*⌈a/b⌉₊+1 := by
  have aux (y : ℝ) (hy : 0 ≤ y) (h : y < a) : ⌊y/b⌋₊ < ⌈a/b⌉₊ :=
    (Nat.floor_lt (div_nonneg hy hb.le)).mpr
      ((div_lt_div_of_pos_right h hb).trans_le (Nat.le_ceil _))
  unfold slot
  split
  · have := aux _ (sub_nonneg.mpr hx.1) ‹_›
    omega
  split
  · have := aux _ (sub_nonneg.mpr hx.2) ‹_›
    omega
  omega

theorem slot_ne {a b : ℝ} (hb : 0 < b) (hu : l ≤ u) (hv : v ≤ r)
    (sep : b ≤ v-u) (edge : u-l < a ∨ r-v < a) :
    slot l r a b u ≠ slot l r a b v := by
  have aux (y : ℝ) (hy : 0 ≤ y) (h : y < a) : ⌊y/b⌋₊ < ⌈a/b⌉₊ :=
    (Nat.floor_lt (div_nonneg hy hb.le)).mpr
      ((div_lt_div_of_pos_right h hb).trans_le (Nat.le_ceil _))
  have step (x y : ℝ) (hx : 0 ≤ x) (h : x+b ≤ y) : ⌊x/b⌋₊ < ⌊y/b⌋₊ := by
    apply Nat.le_floor
    push_cast
    have t := (le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg hx hb.le))
    rw [le_div_iff₀ hb]
    linarith
  have left := step (u-l) (v-l) (by linarith) (by linarith)
  have right := step (r-v) (r-u) (by linarith) (by linarith)
  have lu := aux (u-l) (by linarith)
  have rv := aux (r-v) (by linarith)
  unfold slot
  split_ifs <;> first | omega | have := lu (by assumption); omega | have := rv (by assumption); omega | exfalso; rcases edge with h|h <;> linarith

end OracleCount.CrossSlots
