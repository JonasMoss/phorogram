module

public import PseudoRegular.LogSearch
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

/-- Local form of the movable-run estimate. B represents the cumulative
centered common noise. Each point needs its own integrable upper bound
for the residual excess per unit length over all runs containing it. -/
def WindowExcess : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, 0 < m →
    ∃ B : (ℕ → ℝ) → ℕ → ℝ,
      Integrable (fun g => B g m - B g 0) gaussLaw ∧
      (∫ g, B g m - B g 0 ∂gaussLaw) = 0 ∧
      ∀ j < m, ∃ E : (ℕ → ℝ) → ℝ, Integrable E gaussLaw ∧
        (∫ g, E g ∂gaussLaw) ≤ ε*log t/t ∧
        ∀ᵐ g ∂gaussLaw, ∀ i w q : ℕ, 0 < w → 0 < q → i+q*w ≤ m →
          i ≤ j → j < i+q*w →
          (regularK-binRate/2*log t/t)*(↑(q*w)*δ) ≤
            stretch (modelCost 1 1 δ g) i w q + t + (B g (i+q*w)-B g i) + E g*(↑(q*w)*δ)

theorem WindowExcess.moving (h : WindowExcess) : MovingRuns := by
  intro ε he
  filter_upwards [h ε he] with t ht
  intro δ hd m hm
  obtain ⟨B,hi,hb,hj⟩ := ht δ hd m hm
  choose! E hiE hE ha using hj
  let F := fun g (n : ℕ) => ∑ j ∈ Finset.range n, E j g
  have hf : Integrable (fun g => F g m) gaussLaw :=
    integrable_finsetSum _ fun j h' => hiE j (Finset.mem_range.mp h')
  refine ⟨fun g => B g m - B g 0 + F g m * δ,hi.add (hf.mul_const δ),?_,?_⟩
  · rw [integral_add hi (hf.mul_const δ),hb,zero_add,integral_mul_const]
    unfold F
    rw [integral_finsetSum _ (fun j h' => hiE j (Finset.mem_range.mp h'))]
    have hh := Finset.sum_le_card_nsmul (Finset.range m) _ (ε*log t/t)
      (fun j h' => hE j (Finset.mem_range.mp h'))
    rw [Finset.card_range,nsmul_eq_mul] at hh
    exact (mul_le_mul_of_nonneg_right hh hd.le).trans_eq (by ring)
  filter_upwards [(ae_ball_iff (Finset.range m).countable_toSet).mpr (fun j h' => ha j (Finset.mem_range.mp h'))] with g hg
  refine ⟨fun j => B g j + F g j*δ,by simp [F]; linarith,?_⟩
  intro i w q hw hq hj'
  let A := (regularK-binRate/2*log t/t)*(↑(q*w)*δ) -
    (stretch (modelCost 1 1 δ g) i w q + t + (B g (i+q*w)-B g i))
  have hs : ∀ j ∈ Finset.range (q*w), A ≤ E (i+j) g * (↑(q*w)*δ) := by
    intro j hj
    have hj0 := Finset.mem_range.mp hj
    exact sub_le_iff_le_add'.mpr (hg (i+j) (Finset.mem_range.mpr (by omega))
      i w q hw hq hj' (by omega) (by omega))
  have hh := Finset.sum_le_sum hs
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul] at hh
  have hp : (0:ℝ) < ↑(q*w) := by positivity
  have h1 : A ≤ (∑ j ∈ Finset.range (q*w), E (i+j) g)*δ :=
    le_of_mul_le_mul_left (hh.trans_eq (by ring)) hp
  dsimp only
  unfold F
  rw [Finset.sum_range_add]
  unfold A at h1
  linarith

end OracleCount.PseudoRegular
