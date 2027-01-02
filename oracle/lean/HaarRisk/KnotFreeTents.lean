module

public import HaarRisk.KnotFreeBase
import Mathlib.Tactic

/-! # Successful blocks from a Brownian tube

See oracle/notes/knot-stein.md, "Three peaks force a movable cut". -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
open scoped NNReal

def path {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ) :=
  W t.toNNReal ω + t^2/2

def tent (δ A c t : ℝ) := max 0 (A * (1 - 16 * |t-c| / δ))

def peaks (δ A t : ℝ) := max (tent δ A (5*δ) t)
  (max (tent δ A (25*δ/2) t) (tent δ A (20*δ) t))

def target (δ A t : ℝ) := peaks δ A t - t^2/2

variable {δ A p : ℝ}

theorem amplitude (hd : 0 < δ) (hp : 0 ≤ p) :
    ∃ A : ℝ, 2 < A ∧ 1 ≤ 2*(A-2)^2/(3*δ)-24/δ-3*p := by
  let x := 3*δ*(1+24/δ+3*p)
  have hx : 0 < x := by unfold x; positivity
  refine ⟨2+Real.sqrt x,by linarith [Real.sqrt_pos.mpr hx],?_⟩
  rw [add_sub_cancel_left, Real.sq_sqrt hx.le]
  have he : x / (3*δ) = 1+24/δ+3*p := mul_div_cancel_left₀ _ (by positivity)
  rw [mul_div_assoc,he]
  linarith [show 0 < 24/δ by positivity]

theorem target_continuous (δ A : ℝ) : Continuous (target δ A) := by
  unfold target peaks tent
  fun_prop

private theorem off {c t : ℝ} (hd : 0 < δ) (hA : 2 < A) (ht : δ/16 ≤ |t-c|) :
    tent δ A c t = 0 := by
  rw [tent, max_eq_left_iff]
  apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
  rw [sub_nonpos, le_div_iff₀ hd]
  linarith

theorem target_zero (hd : 0 < δ) (hA : 2 < A) : target δ A 0 = 0 := by
  unfold target peaks
  have h (c : ℝ) (hc : 5*δ ≤ c) : tent δ A c 0 = 0 :=
    off hd hA (by linarith [neg_le_abs (0-c)])
  rw [h _ le_rfl,h _ (by linarith),h _ (by linarith)]
  simp

private theorem peak_bound (hd : 0 < δ) (hA : 2 < A) (t : ℝ) :
    0 ≤ peaks δ A t ∧ peaks δ A t ≤ A := by
  have h (c : ℝ) : tent δ A c t ≤ A := by
    unfold tent
    apply max_le (by linarith)
    exact mul_le_of_le_one_right (by linarith) (sub_le_self _ (by positivity))
  exact ⟨le_trans (le_max_left ..) (le_max_left ..), max_le (h _) (max_le (h _) (h _))⟩

private theorem peak_at {c a : ℝ} (A : ℝ) (hc : Center a δ c) :
    A ≤ peaks δ A (c-a) := by
  have h (x : ℝ) : A ≤ tent δ A x x := by simp [tent]
  unfold peaks
  rcases hc with rfl|rfl|rfl <;> rw [add_sub_cancel_left]
  · exact le_max_of_le_left (h _)
  · exact le_max_of_le_right (le_max_of_le_left (h _))
  · exact le_max_of_le_right (le_max_of_le_right (h _))

private theorem peak_off {a c t : ℝ} (hd : 0 < δ) (hA : 2 < A) (hc : Center a δ c)
    (ht : δ/16 ≤ |t-c|) (ht' : |t-c| ≤ 3*δ) : peaks δ A (t-a) = 0 := by
  have h (x : ℝ) (hx : Center a δ (a+x)) : tent δ A x (t-a) = 0 := by
    apply off hd hA
    by_cases he : c = a+x
    · rwa [show t-a-x = t-c by linarith]
    by_contra! h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    obtain ⟨h₃,h₄⟩ := abs_le.mp ht'
    rcases hc with hc|hc|hc <;> rcases hx with hx|hx|hx <;> apply he <;> linarith
  rw [peaks,h _ (Or.inl rfl),h _ (Or.inr (Or.inl rfl)),h _ (Or.inr (Or.inr rfl))]
  simp

theorem tube {a : ℝ} {Y : ℝ → ℝ} (hd : 0 < δ) (hA : 2 < A)
    (h : ∀ t, 0 ≤ t → t ≤ 26*δ →
      |Y (a+t) - Y a - ((a+t)^2-a^2)/2 - target δ A t| ≤ 1) :
    Success Y a δ A := by
  have hclose (t : ℝ) (hl : a ≤ t) (hr : t ≤ a+26*δ) :
      |flat Y a t - peaks δ A (t-a)| ≤ 1 := by
    have h' := h (t-a) (by linarith) (by linarith)
    rw [add_sub_cancel, target] at h'
    convert h' using 2
    unfold flat
    ring
  constructor
  · intro t hl hr
    have ht := abs_le.mp (hclose t hl hr)
    have hh := peak_bound hd hA (t-a)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro c hc
    have h1 : a ≤ c ∧ c ≤ a+26*δ := by
      rcases hc with rfl|rfl|rfl <;> constructor <;> linarith
    linarith [(abs_le.mp (hclose c h1.1 h1.2)).1,peak_at A hc]
  · intro c hc t ht ht'
    have h1 : a ≤ t ∧ t ≤ a+26*δ := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp ht'
      rcases hc with rfl|rfl|rfl <;> constructor <;> linarith
    simpa only [peak_off hd hA hc ht ht',sub_zero] using hclose t h1.1 h1.2

end OracleCount.Knot.Free
