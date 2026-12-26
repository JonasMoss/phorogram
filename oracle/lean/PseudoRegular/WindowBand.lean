module

public import PseudoRegular.MenuMaximum
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk


theorem window_pay {c t L l W : ℝ} (hc : 0 < c) (ht : 1 < t)
    (hl : 0 < L) (h : L ≤ l) :
    W - c*(t+log t/t*l) ≤ W^4 / (L*(c*(t+log t/t*L))^3)*l := by
  have ht0 := zero_lt_one.trans ht
  have hp := log_pos ht
  let d := c*(t+log t/t*L)
  have hd : 0 < d := by unfold d; positivity
  have hh : d ≤ c*(t+log t/t*l) := by unfold d; gcongr
  calc
    _ ≤ W-d := by linarith
    _ ≤ W^4/d^3 := by
      by_cases hw : W ≤ d
      · exact (sub_nonpos.mpr hw).trans (by positivity)
      have hw' := le_of_not_ge hw
      have : 0 < W := hd.trans_le hw'
      apply le_trans (sub_le_self _ hd.le)
      rw [le_div_iff₀ (by positivity),pow_succ W 3,mul_comm W]
      gcongr
    _ = W^4/(L*d^3)*L := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)


/-- One admissible run through the specified point of the grid. -/
structure ScanRun (m j : ℕ) where
  i : ℕ
  w : ℕ
  q : ℕ
  hw : 0 < w
  hq : 0 < q
  fit : i + q*w ≤ m
  left : i ≤ j
  right : j < i+q*w

variable {m j : ℕ}

def ScanRun.len (r : ScanRun m j) (δ : ℝ) := (↑(r.q*r.w):ℝ)*δ

theorem ScanRun.bounds (r : ScanRun m j) {δ : ℝ} (hd : 0 < δ) :
    δ ≤ r.len δ ∧ r.len δ ≤ m*δ := by
  have h : 1 ≤ (↑(r.q*r.w):ℝ) := by exact_mod_cast Nat.mul_pos r.hq r.hw
  have hu : (↑(r.q*r.w):ℝ) ≤ m := by
    exact_mod_cast (Nat.le_add_left _ _).trans r.fit
  exact ⟨le_mul_of_one_le_left hd.le h, mul_le_mul_of_nonneg_right hu hd.le⟩

def ScanRun.gain (r : ScanRun m j) (δ : ℝ) (B : (ℕ → ℝ) → ℕ → ℝ) (g : ℕ → ℝ) :=
  regularK*r.len δ - stretch (modelCost 1 1 δ g) r.i r.w r.q -
    (B g (r.i+r.q*r.w) - B g r.i)

/-- Price-free local estimate. Only the excess over the sharp envelope
needs a small fourth moment. The same B must work on every length band. -/
def WindowScan : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 0 < m →
    ∃ B : (ℕ → ℝ) → ℕ → ℝ, Integrable (fun g => B g m - B g 0) gaussLaw ∧
      (∫ g, B g m - B g 0 ∂gaussLaw) = 0 ∧
      ∀ j < m, ∀ L : ℝ, 0 < L →
      ∃ W : (ℕ → ℝ) → ℝ, Integrable (fun g => W g ^ 4) gaussLaw ∧
        (∫ g, W g ^ 4 ∂gaussLaw) ≤ L^2*(C+η*(log (1+L))^2) ∧
        ∀ᵐ g ∂gaussLaw, ∀ r : ScanRun m j, L ≤ r.len δ → r.len δ ≤ 2*L →
          r.gain δ B g ≤ √(binRate*r.len δ*log (1+r.len δ)) + W g

end OracleCount.PseudoRegular
