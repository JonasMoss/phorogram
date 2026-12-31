module
public import GridCounts.PriceAccurateMean
import Mathlib.Tactic

/-! # Spread of the two population reference counts

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 2.
For any fixed slope cutoff, take a sufficiently large radius and then
a sufficiently small positive price. The per-window tolerance scales
with the natural width, which cancels in the sum over disjoint tiles.
-/

open Real Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def PriceSpread (f : ℝ → ℝ) (G : ℕ → ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ R₀ > (0:ℝ), ∀ R ≥ R₀, ∃ h > (0:ℝ),
    ∀ᶠ n in atTop, ∀ w : CountWindow (cubeTime n) (G n/cubeTime n) (R+1),
      w.x ∈ Ioo (0:ℝ) 1 → δ ≤ |deriv f w.x| →
      |w.priceReference f (-2*h) - w.priceReference f (2*h)| ≤ ε*(2*R)

theorem price_spread_sum {f : ℝ → ℝ} {T Λ R ε h : ℝ} {ι : Type} [Fintype ι]
    {w : ι → CountWindow T Λ (R+1)} (hR : 0 < R) (hε : 0 < ε)
    (hc : (Fintype.card ι : ℝ) ≤ T/(2*R))
    (hs : ∀ i, |(w i).priceReference f (-2*h) - (w i).priceReference f (2*h)| ≤ ε*(2*R)) :
    |(∑ i, (w i).priceReference f (-2*h)) - (∑ i, (w i).priceReference f (2*h))| ≤ ε*T := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hs i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hc) hε.le

end OracleCount.GridCone
