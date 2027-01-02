module

public import PseudoRegular.PhaseBoxes
import Mathlib.Tactic

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
variable {m j : ℕ}

/-- Position in a bin measured in cycles from its left endpoint. -/
def ScanRun.cycle (r : ScanRun m j) (k : ℕ) : ℝ := (↑((k-r.i)%r.w):ℝ)/r.w

theorem ScanRun.cycle_bounds (r : ScanRun m j) (k : ℕ) :
    0 ≤ r.cycle k ∧ r.cycle k < 1 := by
  have hw := r.hw
  unfold cycle
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.mod_lt (k-r.i) hw

private theorem cycle_unwrap (r : ScanRun m j) (k : ℕ) (hr : r.i ≤ k) :
    r.cycle k + ↑((k-r.i)/r.w) = ((k:ℝ)-r.i)/r.w := by
  have hw := r.hw
  have he : (r.w:ℝ)*↑((k-r.i)/r.w) + ↑((k-r.i)%r.w) = ↑(k-r.i) := by
    exact_mod_cast Nat.div_add_mod (k-r.i) r.w
  unfold ScanRun.cycle
  rw [Nat.cast_sub hr] at he
  field_simp
  linarith

private theorem cycle_shift (r : ScanRun m j) {δ : ℝ} (hd : 0 < δ)
    (k : ℕ) (hr : r.i ≤ k) :
    r.cycle k + ↑((k-r.i)/r.w) =
      r.phase + ↑((j-r.i)/r.w) + ((k:ℝ)-j)*δ*r.freq δ := by
  have hw := r.hw
  rw [cycle_unwrap r k hr, show r.phase = r.cycle j from rfl,cycle_unwrap r j r.left]
  unfold ScanRun.freq
  field_simp
  ring

private theorem cycles_mod {x y h : ℝ} (a b : ℕ)
    (hxy : |x + a - (y+b)| ≤ h) : |x-y| ≤ h ∨ 1-h ≤ |x-y| := by
  rcases lt_trichotomy a b with h|h|h
  · have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    right
    linarith [(abs_le.mp hxy).1,le_abs_self (x-y)]
  · left
    simpa [h] using hxy
  · have h' : (b:ℝ)+1 ≤ a := by exact_mod_cast h
    right
    linarith [(abs_le.mp hxy).2,neg_le_abs (x-y)]

/-- Matching phase boxes stay close modulo a full cycle across the common
part of the two intervals. -/
theorem phase_align (r s : ScanRun m j) {δ L h : ℝ} (hd : 0 < δ) (hl : 0 < L)
    (hh : 0 < h) (k : ℕ) (hk : |(k:ℝ)-j| * δ ≤ 2*L) (hr : r.i ≤ k) (hs : s.i ≤ k)
    (hp : |r.phase-s.phase| ≤ h) (hf : |r.freq δ-s.freq δ| ≤ h/L) :
    |r.cycle k-s.cycle k| ≤ 3*h ∨ 1-3*h ≤ |r.cycle k-s.cycle k| := by
  have he : |((k:ℝ)-j)*δ*(r.freq δ-s.freq δ)| ≤ 2*h := by
    rw [abs_mul,abs_mul,abs_of_pos hd]
    calc
      _ ≤ 2*L*(h/L) := by gcongr
      _ = _ := by field_simp
  apply cycles_mod ((k-r.i)/r.w + (j-s.i)/s.w) ((k-s.i)/s.w + (j-r.i)/r.w)
  rw [Nat.cast_add,Nat.cast_add,← add_assoc,← add_assoc,cycle_shift r hd k hr,cycle_shift s hd k hs]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hp,abs_le.mp he]

end OracleCount.PseudoRegular
