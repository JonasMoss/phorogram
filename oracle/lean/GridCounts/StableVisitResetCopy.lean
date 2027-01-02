module
public import GridCounts.StableVisitReset
public import GridCounts.StableVisitPieceChord
import Mathlib.Tactic

/-! # Copying full zero-price optimality to the reference sample

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Refine the cuts by the price reset. The copied strip contains every
competitor that could improve on the direct edge at zero price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem BestPath.visit_copy_zero {S : Set ℝ} {W V : ℝ → ℝ}
    {D e f : ℝ} {x : ℕ → ℝ} {j : ℕ} (ox : BestPath S (fee V id 0) x j)
    (hj : 0 < j) (hD : x j - x 0 ≤ D)
    (he : ∀ i ≤ j, W (x i) = V (x i) + (e+f*x i))
    (hc : ∀ i < j, ∀ z ∈ S, x i < z → z < x (i+1) →
      |W z - splitChord W z (x i) (x (i+1))| ≤ 2*D^2 → W z = V z + (e+f*z)) :
    BestPath S (fee W id 0) x j := by
  have hd := (sub_pos.mpr (ox.mono hj le_rfl)).trans_le hD
  have h := ox.visit_chord_section hj le_rfl hD (by simp; positivity)
    (fun i _ hi => he i hi) (fun i _ hi => hc i hi)
  simp only [Nat.zero_add,Nat.sub_zero] at h
  exact h.visit_chord_positive hj hD le_rfl

variable {ι : Type} {Y : VisitSections ι} {Z C : Finset ℝ} {W V : ℝ → ℝ}
    {L u t d D s : ℝ} {P : ℕ}

def VisitSections.zeroBest (Y : VisitSections ι) (Z : Finset ℝ) (S : Set ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ i, ∀ a ∈ Y.piece Z i, ∀ b ∈ Y.piece Z i, a < b →
    BestPath S (fee W id 0) (fun j => Y.x (a+j)) (b-a)

theorem VisitSections.copies.zeroBest
    (h : Y.copies u W V Z (D/t^2) s) (hy : Route (latticeSites 0 u) 0 L Y.x Y.j)
    (hj : ∀ i, Y.b i ≤ Y.j) (hw : Y.pieceWidths Z P t d D)
    (ht : 0 < t) (hD : 0 < D) (hs : 2*(P*D/t^2)^2 ≤ s)
    (hr : visitReset (latticeSites 0 u) V Y.x Y.j C) (hC : C ⊆ Z) :
    Y.zeroBest Z (latticeSites 0 u) W := by
  intro i a ha b hb hab
  have ho := hr a b hab (Y.piece_le (hj i.1) hb) (by
    intro z hz
    by_contra! hn
    have h₁ := (mem_filter.mp ha).2.2
    have h₂ := (mem_filter.mp hb).2
    exact (visitRegion.between hn.1 hn.2 h₂.1 (h₁.trans h₂.2.symm)).1 (hC hz))
  obtain ⟨e,f,he,hc⟩ := h i
  have hm (n : ℕ) (hn : n ≤ b-a) : a+n ∈ Y.piece Z i :=
    Y.piece_between hy (hj i.1) ha hb (by omega) (by omega)
  have hspan := hw.span ht hD hy (hj i.1) ha hb
  refine ho.visit_copy_zero (D:=P*D/t^2) (e:=e) (f:=f) (by omega)
    (by simpa only [Nat.add_sub_of_le hab.le,Nat.add_zero] using hspan)
    (fun j hj => he _ (hm j hj)) ?_
  intro j hj z hz hl hr he
  have hj' := hm j hj.le
  have hj'' : a+j+1 ∈ Y.piece Z i := by rw [Nat.add_assoc]; exact hm _ hj
  rw [← Nat.add_assoc] at hr he
  exact hc _ hj' hj'' ((le_div_iff₀ (by positivity : 0 < t^2)).mpr ((hw i).2 _ hj').2)
    z hz hl hr (he.trans hs)

end OracleCount.GridCone
