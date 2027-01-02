module

public import MenuSharp.ShiftMean
import Mathlib.Tactic

/-! # The result for the shifts, in real numbers -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst)

/-- From the inequality of `shift_mean_all` to real numbers. κ is the number of shifts, l the length,
v the sum over the windows, q a bound for the mean depth. -/
theorem shift_real {κ : ℕ} (hκ : 0 < κ) {b₀ r e₁ e₂ e₃ l v q Sr : ℝ} {τ : ℕ → ℝ} (hb : 0 ≤ b₀)
    (hτ : ∀ σ ∈ Finset.range κ, b₀ ≤ τ σ) (hr : 0 ≤ r) (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂) (h3 : 0 ≤ e₃)
    (hl : 0 ≤ l) (hv : 0 ≤ v) (hS0 : 0 ≤ Sr) (hS : q*κ ≤ Sr) {b R V E S y : ℝ≥0∞} {t : ℕ → ℝ≥0∞}
    (eb : b = ENNReal.ofReal b₀) (eR : R = ENNReal.ofReal r) (eV : V = ENNReal.ofReal v)
    (eE : E ≤ ENNReal.ofReal (e₁*l)) (eS : S = ENNReal.ofReal Sr) (ey : y ≤ ENNReal.ofReal (e₃*l))
    (et : ∀ σ ∈ Finset.range κ, t σ = ENNReal.ofReal (τ σ))
    (h : (κ:ℝ≥0∞)*b + R*(2*(S*V)) ≤ ∑ σ ∈ Finset.range κ, t σ + κ*E +
      R*(2*(κ*(2*ENNReal.ofReal e₂*V + y)))) :
    b₀ + r*(2*((q - 2*e₂)*v - e₃*l)) - e₁*l ≤ (∑ σ ∈ Finset.range κ, τ σ)/κ := by
  have hκ0 : (0:ℝ) < κ := by exact_mod_cast hκ
  have ek : (κ:ℝ≥0∞) = ENNReal.ofReal κ := (ENNReal.ofReal_natCast κ).symm
  have e2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hτ0 : ∀ σ ∈ Finset.range κ, 0 ≤ τ σ := fun σ hσ => hb.trans (hτ σ hσ)
  have hsum : 0 ≤ ∑ σ ∈ Finset.range κ, τ σ := Finset.sum_nonneg hτ0
  rw [le_div_iff₀ hκ0]
  rcases lt_or_ge (q - 2*e₂) 0 with hq | hq
  · have a1 := Finset.card_nsmul_le_sum _ _ _ hτ
    rw [Finset.card_range, nsmul_eq_mul] at a1
    have a2 : (q-2*e₂)*v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq.le hv
    have a3 : 0 ≤ e₃*l := by positivity
    have a4 : r*(2*((q-2*e₂)*v - e₃*l)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr (by linarith)
    have a5 : 0 ≤ e₁*l := by positivity
    calc _ ≤ b₀*κ := by gcongr; linarith
      _ ≤ _ := by linarith
  · have k1 : (κ:ℝ≥0∞)*b + R*(2*(S*V)) = ENNReal.ofReal (κ*b₀ + r*(2*(Sr*v))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hS0, eb, eR, eV,
        eS, ek, e2]
    have k2 : ∑ σ ∈ Finset.range κ, t σ + κ*E + R*(2*(κ*(2*ENNReal.ofReal e₂*V + y))) ≤
        ENNReal.ofReal (∑ σ ∈ Finset.range κ, τ σ + κ*(e₁*l) + r*(2*(κ*(2*e₂*v + e₃*l)))) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_sum_of_nonneg hτ0,
        ENNReal.ofReal_mul (p := κ) (q := e₁*l) hκ0.le,
        ENNReal.ofReal_mul (p := r) hr, ENNReal.ofReal_mul (p := 2) (q := κ*(2*e₂*v + e₃*l)) (by norm_num),
        ENNReal.ofReal_mul (p := κ) (q := 2*e₂*v + e₃*l) hκ0.le,
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (p := 2*e₂) (q := v) (by positivity),
        ENNReal.ofReal_mul (p := 2) (q := e₂) (by norm_num), eR, eV, ek, e2, Finset.sum_congr rfl et]
      gcongr
    have k3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((k1.symm.le.trans h).trans k2)
    have k4 : q*κ*v ≤ Sr*v := by gcongr
    have k5 : r*(2*(q*κ*v)) ≤ r*(2*(Sr*v)) := by gcongr
    linarith

end OracleCount.MenuSharp
