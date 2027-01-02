module

public import PseudoRegular.MenuMaximum
import Mathlib.Tactic

open Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- The charge on a single scale is bounded by a telescoping difference. -/
theorem window_drop {c t L η : ℝ} (hc : 0 < c) (ht : 1 < t) (hl : 0 < L) (he : 0 < η) :
    L^2*(32*η*(log t)^2*(1+log t/t^2*L)) / (L*(c*(t+log t/t*L))^3) ≤
      (64*η/c^3*log t/t)*(1/(1+log t/t^2*L)-1/(1+log t/t^2*(2*L))) := by
  have ht' : 0 < t := by linarith
  have hlog := log_pos ht
  let u := log t/t^2*L
  have hu : 0 < u := by unfold u; positivity
  have h1 : t+log t/t*L = t*(1+u) := by unfold u; field_simp
  have h2 : log t/t^2*(2*L) = 2*u := by unfold u; ring
  rw [h1,h2]
  calc
    _ = (64*η/c^3*log t/t)*(u/((1+u)*(2*(1+u)))) := by
      change L^2*(32*η*(log t)^2*(1+u)) / _ = _
      field_simp
      unfold u
      field_simp; ring
    _ ≤ (64*η/c^3*log t/t)*(u/((1+u)*(1+2*u))) := by gcongr; linarith
    _ = _ := by
      change _ = _ * (1/(1+u) - 1/(1+2*u))
      field_simp
      ring

end OracleCount.PseudoRegular
