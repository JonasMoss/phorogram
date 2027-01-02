module
public import GridCounts.StableSite
import Mathlib.Tactic

/-! # Drift from a knot to the far edge of a doubled cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On the slope and noise events, a good prediction at b gives a
bounded error in Brownian units at the right endpoint of the test.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def deepVisit (D : ℝ) (x : ℕ → ℝ) (j i : ℕ) : Prop :=
  ∃ s < j, x s + D ≤ i*D ∧ i*D+2*D+D ≤ x (s+1)

theorem visit_drift {D a b A B P K : ℝ} {W : ℝ → ℝ} (hD : 0 < D)
    (hl : A+D ≤ a) (hr : a+2*D+D ≤ B) (hb : a ≤ b) (hb' : b < a+D)
    (hs : |W B - W A| ≤ P*|B-A|) (hp : P*√D ≤ 1)
    (hc : |splitChord W b A B - W b| ≤ √D)
    (hn : |W (a+2*D) - W b| ≤ K*√D) :
    |splitChord W (a+2*D) A B - W (a+2*D)| ≤ (K+3)*√D := by
  have h₁ : |(W B - W A)/(B-A)| ≤ P := by
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (by linarith : B-A ≠ 0))).mpr hs
  have h₂ : |splitChord W (a+2*D) A B - splitChord W b A B| ≤ 2*√D := by
    rw [show splitChord W (a+2*D) A B - splitChord W b A B =
          (a+2*D-b)*((W B - W A)/(B-A)) by unfold splitChord; ring,abs_mul,
      abs_of_pos (show 0 < a+2*D-b by linarith)]
    refine (mul_le_mul (by linarith : a+2*D-b ≤ 2*D) h₁ (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ = 2*√D*(P*√D) := by rw [show 2*√D*(P*√D) = 2*(√D)^2*P by ring,Real.sq_sqrt hD.le]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hp
  rw [abs_le] at *
  constructor <;> linarith

theorem visit_precision {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ u D : ℝ, 0 < u → u ≤ D →
      C*√(δ*u) ≤ κ*√u ∧ C*√(δ*u) ≤ √D := by
  let d := min κ 1 / C
  have hd : 0 < d := by unfold d; positivity
  have he : C*d = min κ 1 := by unfold d; field_simp
  refine ⟨min 1 (d^2),by positivity,min_le_left _ _,?_⟩
  intro u D hu hD
  rw [Real.sqrt_mul (by positivity),← mul_assoc]
  have h : C*√(min 1 (d^2)) ≤ min κ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) hC.le).trans_eq
      (by rw [Real.sqrt_sq hd.le,he])
  exact ⟨mul_le_mul_of_nonneg_right (le_min_iff.mp h).1 (by positivity),
    (mul_le_of_le_one_left (by positivity) (le_min_iff.mp h).2).trans (Real.sqrt_le_sqrt hD)⟩

end OracleCount.GridCone
