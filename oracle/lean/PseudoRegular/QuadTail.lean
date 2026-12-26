module

public import PseudoRegular.WindowNear
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Chernoff optimization retaining the leading coefficient two. -/
theorem quad_chernoff {X : Ω → ℝ} {V b u : ℝ} (hv : 0 < V) (hb : 0 ≤ b) (hu : 0 < u)
    (h : ∀ s : ℝ, 0 < s → 2*b*s < 1 →
      Integrable (fun g => exp (s*X g)) μ ∧
      (∫ g, exp (s*X g) ∂μ) ≤ exp (s^2*V/(1-2*b*s))) :
    μ.real {g | 2*√(V*u) + 2*b*u ≤ X g} ≤ exp (-u) := by
  let s := √u/(√V+2*b*√u)
  have hs : 0 < s := by unfold s; positivity
  have ht : 2*b*s < 1 := by
    unfold s
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [sqrt_pos.mpr hv]
  obtain ⟨hi,he⟩ := h s hs ht
  let y := 2*√(V*u) + 2*b*u
  have hy : s^2*V/(1-2*b*s) = s*y + -u := by
    unfold y s
    rw [sqrt_mul hv.le,show 1-2*b*(√u/(√V+2*b*√u)) = √V/(√V+2*b*√u) by
      field_simp; ring]
    field_simp
    ring_nf
    simp only [sq_sqrt hv.le,sq_sqrt hu.le]
    ring
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (exp_pos _).le) hi (exp (s*y))
  simp only [exp_le_exp,mul_le_mul_iff_right₀ hs] at hm
  rw [hy,exp_add] at he
  exact le_of_mul_le_mul_left (hm.trans he) (exp_pos _)

variable {n : ℕ}

def quadValue (A : Matrix (Fin n) (Fin n) ℝ) (g : ℕ → ℝ) :=
  (∑ i : Fin n, g i * (A.mulVec (fun j => g j)) i) - A.trace

theorem quadValue_continuous (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadValue A) := by
  unfold quadValue Matrix.mulVec dotProduct
  fun_prop

end OracleCount.PseudoRegular
