module

public import GridCounts.VisitRare
public import GridCounts.VisitStop
import Mathlib.Tactic

/-! # Rare leaf recurrence for contact sets in a block

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Work on all
finite sets of contacts in the given root simultaneously, so the
choice of contacts may depend on all observations.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Dyadic

theorem nodes_cellOf_local (d h : ℕ) (P : Finset ℝ) (hP : ∀ y ∈ P, 0 < y) :
    nodes h (P.image (cellOf (d+h))) = ∑ i ∈ Finset.range (h+1), (P.image (cellOf (d+i))).card := by
  unfold nodes
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.image_image]
  congr 1
  refine Finset.image_congr fun y hy => ?_
  change cellOf (d+h) y/2^(h+1-1-i) = cellOf (d+i) y
  rw [cellOf_div (by omega) (hP y hy)]
  congr 1
  omega

theorem rare_cells_local :
    ∃ D : ℝ, 0 < D ∧ ∀ n d h k : ℕ, ∀ T : ℝ, 0 < T → (n:ℝ) = T^3 →
      1 ≤ d → k < 2^d → 1 ≤ (n:ℝ)*width (d+h) →
      ∃ Z : (Fin n → ℝ) → ℝ, Measurable Z ∧ (∀ X, 0 ≤ Z X) ∧
        Integrable (fun X => Z X ^ 4) (iidLaw linearLaw n) ∧
        (∫ X, Z X ^ 4 ∂iidLaw linearLaw n) ≤ D ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ P : Finset ℝ, (∀ y ∈ P, y ∈ Ioc (left d k) (right d k)) →
          let S := P.image (cellOf (d+h))
          (S.card:ℝ) ≤ 2*(((S.filter (QuietCell n T (sampleTimes n X) (d+h))).card:ℝ) + Z X) +
            1/5 * ∑ i ∈ Finset.range h, ((P.image (cellOf (d+i))).card:ℝ) := by
  obtain ⟨D,hD,hrare⟩ := rare_leaves_local
  refine ⟨D,hD,?_⟩
  intro n d h k T hT hn hd hk hcount
  have hn' : 0 < n := Nat.cast_pos.mp (by rw [hn]; positivity)
  obtain ⟨E,hE,hp,hq⟩ := quiet_events hT hn hcount
  obtain ⟨Z,hZ,hZ0,hZi,hZb,hZa⟩ := hrare n d h k hn' hd hk E hE hp
  refine ⟨Z,hZ,hZ0,hZi,hZb,?_⟩
  filter_upwards [hZa] with X hX P hP S
  have h0 (y) (hy : y ∈ P) := (left_nonneg _ _).trans_lt (hP y hy).1
  have hS (l) (hl : l ∈ S) : l/2^h = k := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hl
    rw [cellOf_div (by omega) (h0 y hy),Nat.add_sub_cancel,cellOf_eq (hP y hy)]
  have he := hX S hS
  rw [show nodes h S = _ from nodes_cellOf_local d h P h0, Finset.sum_range_succ] at he
  push_cast at he
  have hsub : (S.filter fun l => sampleTimes n X ∈ E l) ⊆
      S.filter (QuietCell n T (sampleTimes n X) (d+h)) := by
    intro l hl
    obtain ⟨hl,hgood⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hl,hq l (descendant_lt hk (mem_descendants.mpr (hS l hl))) _ hgood⟩
  have hb := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)
  have hsum := congrArg Nat.cast (Finset.card_filter_add_card_filter_not
    (s := S) (p := fun l => sampleTimes n X ∈ E l)) (α := ℕ) (β := ℝ)
  push_cast at hsum
  have hpast : 0 ≤ ∑ i ∈ Finset.range h, ((P.image (cellOf (d+i))).card:ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  change _ ≤ Z X + (_ + (S.card:ℝ))/10 at he
  linarith [hZ0 X, Nat.cast_nonneg (α := ℝ) S.card]

end OracleCount.GridCone
