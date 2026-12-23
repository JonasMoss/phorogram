module

public import PhiFinite.SumsDefs
public import PhiFinite.RoundDefs
public import PriceLimit.Walk
import Mathlib.Tactic

/-! # The path -g

9.10 and 9.11 of `oracle/notes/phi-law-finite.md`. The path -g has the same costs and the same
chains as g, its kinks have the other sign, and it has the same law (`lintegral_neg`). So the
negative kinks give the same means as the positive ones. -/

open MeasureTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

variable {δ e ρ σ U Y : ℝ} {g : ℕ → ℝ}

theorem psum_flip (g : ℕ → ℝ) (k : ℕ) : psum (-g) k = -psum g k := by
  simp [psum, Finset.sum_neg_distrib]

theorem slope_neg (g : ℕ → ℝ) (i j : ℕ) :
    MeshExcess.slope (-g) i j = -MeshExcess.slope g i j := by
  rw [MeshExcess.slope, MeshExcess.slope, psum_flip, psum_flip]; ring

theorem kink_neg (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : kink δ (-g) i p j = -kink δ g i p j := by
  rw [kink, kink, slope_neg, slope_neg]; ring

theorem flagF_neg (g : ℕ → ℝ) (k : ℕ) : flagF (-g) k = flagF g k := by
  simp [flagF]

theorem finCost_neg (δ e : ℝ) (b g : ℕ → ℝ) (i j : ℕ) :
    finCost δ e b (-g) i j = finCost δ e b g i j := by
  simp only [finCost, baseCost, flagF_neg, psum_flip]; ring

theorem wall_neg (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) :
    wall δ e S M (-g) = wall δ e S M g := by
  funext k; simp only [wall, finCost_neg]

theorem finCost_wall_neg (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) :
    finCost δ e (wall δ e S M (-g)) (-g) = finCost δ e (wall δ e S M g) g := by
  funext i j; rw [wall_neg, finCost_neg]

theorem chain_neg (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) :
    chain δ e S M (-g) = chain δ e S M g := by
  rw [chain, chain, finCost_wall_neg]

theorem cost_neg (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) :
    cost δ e S M (-g) = cost δ e S M g := by
  rw [cost, cost, finCost_wall_neg]

theorem quiet_neg (δ Y : ℝ) (a : ℕ) (g : ℕ → ℝ) : Quiet δ Y a (-g) ↔ Quiet δ Y a g := by
  simp [Quiet]

theorem goodKnot_neg (i p j : ℕ) :
    GoodKnot δ ρ σ U Y (-g) i p j ↔ GoodKnot δ ρ σ U Y g i p j := by
  simp only [GoodKnot, kink_neg, slope_neg, abs_neg]

theorem kinkSum_neg (δ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop) :
    kinkSum δ (-g) P Q = kinkSum δ g P Q := by
  simp only [kinkSum, slope_neg]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show -MeshExcess.slope g x.2.1 x.2.2 - -MeshExcess.slope g x.1 x.2.1 =
    -(MeshExcess.slope g x.2.1 x.2.2 - MeshExcess.slope g x.1 x.2.1) by ring, abs_neg]

theorem moveMain_neg (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) :
    moveMain δ (-g) i p j = moveMain δ g i p j := by
  simp only [moveMain, kink_neg, abs_neg, Pi.neg_apply, neg_sq]

theorem moveRest_neg (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) :
    moveRest δ (-g) i p j = moveRest δ g i p j := by
  simp only [moveRest, slope_neg, neg_sq]

/-- -g has the same law, for any function. -/
theorem lintegral_neg (f : (ℕ → ℝ) → ℝ≥0∞) : ∫⁻ g, f (-g) ∂gaussLaw = ∫⁻ g, f g ∂gaussLaw := by
  have h : MeasurePreserving (MeasurableEquiv.neg (ℕ → ℝ)) gaussLaw gaussLaw := PriceLimit.neg_law
  exact h.lintegral_comp_emb (MeasurableEquiv.neg (ℕ → ℝ)).measurableEmbedding f

end OracleCount.PhiFinite
