module
public import GridCounts.StableTollRuleProb
import Mathlib.Tactic

/-! # Selecting a number of later knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Recover the Kth successor from the set of later times alone. Truncate
at the right endpoint if fewer than K later knots remain.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}

def tollHorizon (K : ℕ) (_ : ℝ) (U : Finset ℝ) :=
  if h : ∃ b ∈ U, (U.filter (· ≤ b)).card = min K U.card then h.choose else 0

theorem Route.toll_horizon {K : ℕ} (hx : Route S l r x j) (hi : i+2 ≤ j) (hK : 0 < K) :
    tollHorizon K (x (i+1)) ((Finset.Icc (i+2) j).image x) = x (min (i+1+K) j) := by
  let U := (Finset.Icc (i+2) j).image x
  have hc (k : ℕ) (hk : k ≤ j) : ((Finset.Icc (i+2) k).image x).card = k+1-(i+2) := by
    rw [card_image_of_injOn (hx.mono.injOn.mono fun a h =>
      (mem_Icc.mp h).2.trans hk),Nat.card_Icc]
  have hf (k : ℕ) (hk : k ≤ j) : (U.filter (· ≤ x k)).card = k+1-(i+2) := by
    rw [← hc k hk]
    congr 1
    ext b
    simp only [U,mem_filter,mem_image,mem_Icc]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hl⟩
      exact ⟨a,⟨ha.1,le_of_not_gt fun h => hl.not_gt (hx.mono hk ha.2 h)⟩,rfl⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,⟨ha.1,ha.2.trans hk⟩,rfl⟩,hx.mono.monotoneOn (ha.2.trans hk) hk ha.2⟩
  have hu : U.card = j+1-(i+2) := hc j le_rfl
  have he : ∃ b ∈ U, (U.filter (· ≤ b)).card = min K U.card := by
    refine ⟨_,mem_image.mpr ⟨min (i+1+K) j,mem_Icc.mpr (by omega),rfl⟩,?_⟩
    rw [hf _ (min_le_right ..),hu]
    omega
  change tollHorizon K _ U = _
  rw [tollHorizon,dite_eq_left he]
  obtain ⟨hm,hc'⟩ := he.choose_spec
  obtain ⟨k,hk,heq⟩ := mem_image.mp hm
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  rw [← heq,hf k hk₂,hu] at hc'
  rw [← heq,show k = min (i+1+K) j by omega]

end OracleCount.GridCone
