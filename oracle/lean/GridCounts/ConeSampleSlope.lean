module
public import GridCounts.ConeExtend
import Mathlib.Tactic

/-! # The local slope in physical and normalized coordinates

For oracle/notes/ratio-one-general.md, §3, Lemma 1, steps 1 and 2.
Changing physical length by h and cumulative height by k changes density
by kh and slope by kh². Both the density and every admissible target
therefore have the same normalized reference slope.
-/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure PhysicalSlope (A B σ : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc A B)
  diff : DifferentiableOn ℝ f (Ioo A B)
  close : ∀ x ∈ Ioo A B, |deriv f x - σ| ≤ |σ|/10^27

theorem PhysicalSlope.normalize {A B σ h k : ℝ} {f : ℝ → ℝ}
    (d : PhysicalSlope A B σ f) (hh : 0 < h) (hk : 0 < k)
    (hscale : k*h^2*|σ| = 1) (x₀ : ℝ) :
    SlopeOn ((A-x₀)/h) ((B-x₀)/h) (σ/|σ|) (fun z => (k*h) * f (x₀+h*z)) := by
  have mem (z : ℝ) (hz : z ∈ Ioo ((A-x₀)/h) ((B-x₀)/h)) : x₀+h*z ∈ Ioo A B :=
    ⟨by linarith only [(div_lt_iff₀ hh).mp hz.1],by linarith only [(lt_div_iff₀ hh).mp hz.2]⟩
  have hd (z : ℝ) (hz : z ∈ Ioo ((A-x₀)/h) ((B-x₀)/h)) :
      HasDerivAt (fun z => (k*h) * f (x₀+h*z)) (k*h^2 * deriv f (x₀+h*z)) z := by
    have hf := (d.diff.differentiableAt (isOpen_Ioo.mem_nhds (mem z hz))).hasDerivAt
    have he : HasDerivAt (fun z => x₀+h*z) h z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul h).const_add x₀
    rw [show k*h^2 * deriv f (x₀+h*z) = (k*h) * (deriv f (x₀+h*z)*h) by ring]
    exact (hf.comp z he).const_mul _
  refine ⟨(d.cont.comp (f := fun z => x₀+h*z) (by fun_prop) ?_).const_mul _,
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,?_⟩
  · intro z hz
    exact ⟨by linarith only [(div_le_iff₀ hh).mp hz.1],by linarith only [(le_div_iff₀ hh).mp hz.2]⟩
  · intro z hz
    have hs : |σ| ≠ 0 := (mul_ne_zero_iff.mp (hscale.trans_ne one_ne_zero)).2
    have he : σ/|σ| = k*h^2*σ := by
      rw [div_eq_iff hs,mul_right_comm,hscale,one_mul]
    have hp : 0 ≤ k*h^2 := by positivity
    rw [(hd z hz).deriv,he,← mul_sub,abs_mul,abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left (d.close _ (mem z hz)) hp).trans_eq ?_
    rw [← mul_div_assoc,hscale]

/-- The variance normalization also fixes the slope and the factor
relating the original loss and price to their normalized values. -/
theorem sample_scale {N : ℕ} {y h σ : ℝ} (hN : 0 < N) (hy : 0 < y)
    (hh : 0 < h) (hσ : σ ≠ 0) (hvar : (N:ℝ)*h^3*σ^2 = y) :
    let k := (N:ℝ)*√(1/((N:ℝ)*h*y))
    0 < k ∧ k*h^2*|σ| = 1 ∧ k^2*h = (N:ℝ)/y := by
  let k := (N:ℝ)*√(1/((N:ℝ)*h*y))
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hk : 0 < k := by unfold k; positivity
  have hcost : k^2*h = (N:ℝ)/y := by
    unfold k
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨hk,?_,hcost⟩
  have he : (k*h^2*|σ|)^2 = 1 := by
    calc
      _ = (k^2*h)*(h^3*σ^2) := by rw [mul_pow,sq_abs]; ring
      _ = 1 := by rw [hcost,div_mul_eq_mul_div,← mul_assoc,hvar,div_self hy.ne']
  have hp := mul_pos (mul_pos hk (sq_pos_of_pos hh)) (abs_pos.mpr hσ)
  exact (sq_eq_one_iff.mp he).resolve_right (by linarith)

end OracleCount.GridCone
