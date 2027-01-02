module

public import PseudoRegular.MenuProducts
public import PseudoRegular.MenuLp
public import PseudoRegular.MenuWeighted
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk Finset
local notation "Ω" => ((ℕ → ℝ) × (ℕ → ℝ))
local notation "P" => (gaussLaw.prod gaussLaw)
variable {n m : ℕ}


theorem grid_energy {w q : Fin n → ℕ} (hq : ∀ i, 0 < q i ∧ 0 < w i ∧ q i*w i = m)
    (p : Fin n → ℝ) (ω : Ω) :
    (∑ i, p i * gridGains w q ω i) =
    (∑ i, p i*(q i:ℝ)) - gridR p (fun i => gridLin (gridMat m (w i) (q i)) ω) := by
  unfold gridR
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [gridGains,gridMat_gain (hq i).2.1 (hq i).2.2,← grid_sq_dot (hq i).2.1 (hq i).2.2,mul_sub]
  rfl

theorem grid_moment_integrals {R B A T : Ω → ℝ} {t : ℝ}
    (ir : Integrable R P) (ib : Integrable B P) (ia : Integrable A P) (it : Integrable T P)
    (h : MenuZero (fun ω => R ω - A ω + 2*t*(R ω - B ω)))
    (k : ∃ f, MenuZero f ∧ ∀ ω, B ω - T ω - 8*t*R ω ≤ f ω) :
    (∫ ω, A ω - R ω ∂P) = 2*t*((∫ ω, R ω ∂P) - ∫ ω, B ω ∂P) ∧
    (∫ ω, B ω ∂P) ≤ (∫ ω, T ω ∂P) + 8*t*(∫ ω, R ω ∂P) := by
  constructor
  · have he := h.2
    simp only [← Pi.sub_apply] at he
    rw [integral_add (ir.sub ia) ((ir.sub ib).const_mul _),integral_const_mul,
      integral_sub' ir ia,integral_sub' ir ib] at he
    rw [integral_sub ia ir]
    linarith
  obtain ⟨f,hf,he⟩ := k
  have hh := integral_mono ((ib.sub it).sub (ir.const_mul (8*t))) hf.1 he
  rw [integral_sub' (ib.sub it) (ir.const_mul _),integral_sub' ib it,
    integral_const_mul,hf.2] at hh
  linarith

end OracleCount.PseudoRegular
