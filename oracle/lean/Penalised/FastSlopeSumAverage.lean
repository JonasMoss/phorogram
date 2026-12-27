module
public import Penalised.FastSlopeBlockRepair
public import Penalised.FastWienerCriterion
import Mathlib.Tactic

/-! Choosing the phase of a deterministic lattice by integration. The function may have arbitrary endpoint values. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumAverage
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}

def line (a t : ℝ) (j : ℕ) := a+j*t
def samples (g : ℝ → ℝ) (t : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range n, g (line x t j)

theorem shift (ht : 0 < t) (hg : IntervalIntegrable g volume a (line a t n)) :
    IntervalIntegrable (samples g t n) volume a (a+t) ∧
    (∫ x in a..a+t, samples g t n x) = ∫ x in a..line a t n, g x := by
  induction n with
  | zero => unfold samples; simp [line,intervalIntegrable_const]
  | succ n ih =>
    have ha : a ≤ line a t n := le_add_of_nonneg_right (by positivity)
    have hb : line a t n ≤ line a t (n+1) := by
      simp only [line,Nat.cast_add,Nat.cast_one]; linarith
    have h₁ : IntervalIntegrable g volume a (line a t n) := hg.mono_set (by
      rw [uIcc_of_le ha,uIcc_of_le (ha.trans hb)]; exact Icc_subset_Icc_right hb)
    have h₂ : IntervalIntegrable g volume (line a t n) (line a t (n+1)) := hg.mono_set (by
      rw [uIcc_of_le hb,uIcc_of_le (ha.trans hb)]; exact Icc_subset_Icc_left ha)
    obtain ⟨hi,he⟩ := ih h₁
    have eq : line a t (n+1) = a+t+n*t := by simp [line]; ring
    have hj := h₂.comp_add_right (n*t)
    rw [eq,line,add_sub_cancel_right,add_sub_cancel_right] at hj
    have es : samples g t (n+1) = fun x => samples g t n x + g (x+n*t) := by
      ext x; simp only [samples,Finset.sum_range_succ,line]
    rw [es]
    refine ⟨hi.add hj,?_⟩
    rw [intervalIntegral.integral_add hi hj,he,intervalIntegral.integral_comp_add_right,
      ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,eq]
    rfl

theorem phase (ht : 0 < t) (hg : IntervalIntegrable g volume a (line a t n)) :
    ∃ x ∈ Ioo a (a+t), (∫ z in a..line a t n, g z) ≤ t * samples g t n x + t := by
  obtain ⟨hi,he⟩ := shift ht hg
  let z := (∫ u in a..line a t n, g u) / t - 1
  by_contra! hbad
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo (show a ≤ a+t by linarith) hi
    (intervalIntegrable_const (c := z)) (by
      intro x hx
      unfold z
      rw [le_sub_iff_add_le,le_div_iff₀ ht]
      linarith only [hbad x hx])
  rw [he,intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,
    show t*z = (∫ u in a..line a t n, g u) - t by
      unfold z; rw [mul_sub,mul_div_cancel₀ _ ht.ne',mul_one]] at hl
  linarith

end OracleCount.Penalised.Extreme.Fast.SlopeSumAverage
