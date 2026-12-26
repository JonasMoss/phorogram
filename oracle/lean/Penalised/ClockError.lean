module
public import Penalised.ClockTime
public import Penalised.ClockModulus
public import Penalised.EmpiricalKMT
import Mathlib.Tactic

/-! Freezing on the actual probability interval of a block. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {J : ℕ} {f : ℝ → ℝ} {w x F G t d : ℝ}

theorem clockIdentity (B : ℝ≥0 → ℝ) (P : Path)
    (hw : 0 < w) (hF : 0 < F) (hG : 0 < G)
    (hp : ∀ u : ℝ, 0 ≤ u → P u =
      (B (prim (ext f) x + w*G*u).toNNReal - B (prim (ext f) x).toNNReal)/√(w*G))
    (ht : 0 ≤ clockTime f x w G t) :
    clockIncrement f (bridgeAt B) x w F t =
      √(G/F) * P (clockTime f x w G t) -
        ((prim (ext f) (x+w*t) - prim (ext f) x)/√(w*F)) * B 1 := by
  have he : prim (ext f) x + w*G*clockTime f x w G t = prim (ext f) (x+w*t) := by
    rw [clockTime, mul_div_cancel₀ _ (by positivity : w*G ≠ 0)]
    ring
  rw [hp _ ht, he, Real.sqrt_div hG.le,Real.sqrt_mul hw.le]
  unfold clockIncrement bridgeAt
  simp only [Real.sqrt_mul hw.le]
  field_simp
  ring

theorem clockAlgebra (P : Path) {u v z b : ℝ}
    (h₀ : P 0 = 0) (hu : u ∈ Icc (0:ℝ) J) (ht : t ∈ Icc (0:ℝ) J)
    (hd : |u-t| ≤ d) (hv : |v-1| ≤ d) (hb : |b| ≤ d) :
    |v * P u - b*z - P t| ^ 2 ≤
      3 * (modulus J d P ^ 2 + d^2 * modulus J J P ^ 2 + d^2 * z^2) := by
  have h1 := modulus_bound P hu ht hd
  have h2 := modulus_bound P hu (show (0:ℝ) ∈ Icc 0 (J:ℝ) from ⟨le_rfl,by positivity⟩)
    (by simpa [abs_of_nonneg hu.1] using hu.2 : |u-0| ≤ (J:ℝ))
  rw [h₀,sub_zero] at h2
  have hd₀ := (abs_nonneg _).trans hd
  have h3 : |(v-1)*P u| ≤ d*modulus J J P := by rw [abs_mul]; gcongr
  have h4 : |b*z| ≤ d*|z| := by rw [abs_mul]; gcongr
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h7 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  simp only [sq_abs,mul_pow] at h5 h6 h7 ⊢
  linarith [sq_nonneg (P u-P t - (v-1)*P u),sq_nonneg (P u-P t + b*z),
    sq_nonneg ((v-1)*P u + b*z)]

end OracleCount.Penalised.Local
