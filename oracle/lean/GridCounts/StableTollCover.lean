module
public import GridCounts.StablePinNext
import Mathlib.Tactic

/-! # Summing tolls with overlapping return intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The toll intervals are disjoint, but their leftward extensions may overlap
arbitrarily. Keep an extra cut t in the induction so that each increment
of the controlling function is paid for at most twice.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {X : Set ℝ} {G T f b : ℝ → ℝ} {r : ℝ} {A : Finset ℝ}

theorem sum_toll_cover (hg : MonotoneOn G X) (ht : MonotoneOn T X)
    (ht₀ : ∀ t ∈ X, 0 ≤ T t) (hr : r ∈ X)
    (hs : ∀ z ∈ A, z ∈ X ∧ b z ∈ X ∧ z ≤ b z ∧ b z ≤ r)
    (hd : ∀ z ∈ A, ∀ y ∈ A, z < y → b z ≤ y)
    (hf : ∀ z ∈ A, f z ≤ G (b z) - G z)
    (hc : ∀ z ∈ A, 0 < f z → ∃ a ∈ X, a ≤ z ∧ G (b z) - G a ≤ T (b z) - T a) :
    ∑ z ∈ A, f z ≤ 2 * T r := by
  suffices ∀ t ∈ X, t ≤ r → ∑ z ∈ A, f z ≤ T r + T t + (G r - G t) by
    simpa [two_mul] using this r hr le_rfl
  induction A using Finset.induction_on_max generalizing r with
  | empty =>
    intro t ht' htr
    rw [sum_empty]
    exact add_nonneg (add_nonneg (ht₀ r hr) (ht₀ t ht')) (sub_nonneg.mpr (hg ht' hr htr))
  | @insert z A hz ih =>
    intro t ht' htr
    have hza := mem_insert_self z A
    have hmem : ∀ y ∈ A, y ∈ insert z A := fun _ h => mem_insert_of_mem h
    obtain ⟨hx,hb,hzb,hbr⟩ := hs z hza
    have hzr := hzb.trans hbr
    have hi := ih hx (fun y hy => ⟨(hs y (hmem y hy)).1,(hs y (hmem y hy)).2.1,
        (hs y (hmem y hy)).2.2.1, hd y (hmem y hy) z hza (hz y hy)⟩)
      (fun y hy w hw => hd y (hmem y hy) w (hmem w hw))
      (fun y hy => hf y (hmem y hy)) (fun y hy => hc y (hmem y hy))
    rw [sum_insert (fun h => lt_irrefl z (hz z h))]
    rcases le_total t z with htz|hzt
    · linarith only [hi t ht' htz, hf z hza, ht hx hr hzr, hg hb hr hbr]
    rcases le_or_gt (f z) 0 with h₀|h₀
    · linarith only [hi z hx le_rfl, h₀, ht hx ht' hzt, ht ht' hr htr, hg ht' hr htr]
    obtain ⟨a,ha,haz,hcov⟩ := hc z hza h₀
    linarith only [hi a ha haz, hf z hza, hcov, ht hx ht' hzt, ht hb hr hbr, hg ht' hr htr]

end OracleCount.GridCone
