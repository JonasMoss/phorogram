module

public import TwoNormal.TieLaw
public import TwoNormal.HalfMain
import Mathlib.Tactic

/-!
# Crossings in a part of the interval, and the reflection

Scaled to [0,1], the crossings of a curve in a part of the interval are those of the scaled curve by
the scaled data (`ups_cut`). By the reflection of [0,1], a line that ends at the data has as many
crossings as one that starts there (`mom_flip`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal
open CantorBins
open OracleCount (iidLaw inside sub mem_inside)
open TameBins.FlatPiece (uniformLaw ups line lam ups_le)
open FreeCuts (below)

variable {n m k : ℕ} {p a b : ℝ}

/-! ### Crossings in a part of the interval -/

/-- The data in `[a,b)`, scaled to [0,1). -/
def cut (a b : ℝ) (Y : Fin m → ℝ) : Fin (inside Y (Ico a b)).card → ℝ :=
  sub a (b - a) (inside Y (Ico a b)) Y

theorem ups_cut (hab : a < b) {Y : Fin m → ℝ} (ha : ∀ i, Y i ≠ a) (hb : ∀ i, Y i ≠ b)
    (v : ℝ → ℝ) : ups v Y (Ioc a b) =
      ups (fun t => v (a + (b - a) * t) - below Y a) (cut a b Y) (Ioc 0 1) := by
  have g := sub_pos.2 hab
  set A := inside Y (Ico a b)
  have hmem (j : Fin A.card) : Y (A.orderEmbOfFin rfl j) ∈ Ico a b :=
    mem_inside.1 (A.orderEmbOfFin_mem rfl j)
  have hc (j : Fin A.card) : a + (b - a) * cut a b Y j = Y (A.orderEmbOfFin rfl j) := by
    simp only [cut, sub, A]; field_simp; ring
  have hB (j : Fin A.card) : (below Y (Y (A.orderEmbOfFin rfl j)) : ℝ) =
      below Y a + below (cut a b Y) (cut a b Y j) := by
    rw [below_inside (hmem j).1 (hmem j).2.le Y, cut, below_sub g]
    push_cast; congr 3
    ext i; rw [← hc j]; rfl
  unfold ups
  rw [← Set.ncard_image_of_injective _ (A.orderEmbOfFin rfl).injective]
  congr 1; ext i
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, rfl⟩ : i ∈ range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact mem_inside.2 ⟨h1.1.le, lt_of_le_of_ne h1.2 (hb i)⟩
    refine ⟨j, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · exact div_pos (sub_pos.2 h1.1) g
    · exact (div_le_one g).2 (by linarith [h1.2])
    · rw [hc, show (below (cut a b Y) (cut a b Y j) : ℝ) - (v (Y (A.orderEmbOfFin rfl j)) -
        below Y a) = below Y (Y (A.orderEmbOfFin rfl j)) - v (Y (A.orderEmbOfFin rfl j)) by
          rw [hB]; ring]
      exact h2
  · rintro ⟨j, ⟨-, h2⟩, rfl⟩
    refine ⟨⟨lt_of_le_of_ne (hmem j).1 (ha _).symm, (hmem j).2.le⟩, ?_⟩
    rw [hc] at h2
    rw [hB]; convert h2 using 1; ring

/-! ### The reflection -/

/-- The moments of the number of crossings of a line from 0 to `d`. -/
def mom (r k : ℕ) (d : ℝ) : ℝ := ∫ Y, (ups (line 0 d) Y (Ioc 0 1) : ℝ) ^ r ∂iidLaw uniformLaw k

theorem uniform_flip : MeasurePreserving (fun x : ℝ => 1 - x) uniformLaw uniformLaw := by
  refine ⟨by fun_prop, ?_⟩
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
    (s := Ico (0 : ℝ) 1) measurableSet_Ico
  have e : (fun x : ℝ => 1 - x) ⁻¹' Ico 0 1 = Ioc 0 1 := by
    ext x; simp only [mem_preimage, mem_Ico, mem_Ioc]; constructor <;> rintro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  rw [e, ← restrict_Ico_eq_restrict_Ioc] at h
  exact h.map_eq

theorem flip_law (k : ℕ) : MeasurePreserving (fun Y : Fin k → ℝ => fun i => 1 - Y i)
    (iidLaw uniformLaw k) (iidLaw uniformLaw k) :=
  measurePreserving_pi _ _ fun _ => uniform_flip

/-- No observation in a given countable set. -/
theorem ae_avoid {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ ≪ volume) {S : Set ℝ}
    (hS : S.Countable) (k : ℕ) : ∀ᵐ Y ∂iidLaw μ k, ∀ i, Y i ∉ S :=
  ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae
    (hμ.ae_le (hS.ae_notMem volume))

theorem ups_flip {Y : Fin k → ℝ} (hY : Function.Injective Y) (h0 : ∀ i, Y i ∈ Ioo (0 : ℝ) 1)
    {c d : ℝ} (hZ : ∀ i, ∀ z : ℤ, line c d (Y i) ≠ z) : ups (line c d) Y (Ioc 0 1) =
      ups (line (k - c - d) d) (fun i => 1 - Y i) (Ioc 0 1) := by
  classical
  unfold ups; congr 1; ext i
  have e : below (fun i => 1 - Y i) (1 - Y i) + (below Y (Y i) + 1) = k := by
    have e1 : FreeCuts.upto Y (Y i) = below Y (Y i) + 1 := by
      have : (Finset.univ.filter fun j => Y j ≤ Y i) =
          insert i (Finset.univ.filter fun j => Y j < Y i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [le_iff_eq_or_lt, hY.eq_iff]
      rw [FreeCuts.upto, this, Finset.card_insert_of_notMem (by simp)]; rfl
    rw [← e1]
    simp only [below, FreeCuts.upto, sub_lt_sub_iff_left]
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
    · rw [Finset.filter_true_of_mem fun j _ => lt_or_ge _ _]; simp
    · exact Finset.disjoint_filter.2 fun j _ h1 h2 => absurd h1 (not_lt.2 h2)
  have e' : (below (fun i => 1 - Y i) (1 - Y i) : ℝ) = k - 1 - below Y (Y i) := by
    have : ((below (fun i => 1 - Y i) (1 - Y i) + (below Y (Y i) + 1) : ℕ) : ℝ) = k := by rw [e]
    push_cast at this; linarith
  have h1 := h0 i
  have h2 := hZ i (below Y (Y i))
  have h3 := hZ i (below Y (Y i) + 1)
  simp only [mem_ofPred_eq, e', mem_Ioc]
  have e2 : line (k - c - d) d (1 - Y i) = k - line c d (Y i) := by unfold line; ring
  rw [e2]
  push_cast at h2 h3
  constructor
  · rintro ⟨-, h4, h5⟩
    refine ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_, by linarith⟩
    have := lt_of_le_of_ne h5 fun h => h2 (by linarith)
    linarith
  · rintro ⟨-, h4, h5⟩
    refine ⟨⟨h1.1, h1.2.le⟩, ?_, by linarith⟩
    have := lt_of_le_of_ne h5 fun h => h3 (by linarith)
    linarith

theorem uniform_ac : uniformLaw ≪ volume := Measure.absolutelyContinuous_restrict

theorem measurable_ups_pow (r k : ℕ) (c d : ℝ) :
    Measurable fun Y : Fin k → ℝ => (ups (line c d) Y (Ioc 0 1) : ℝ) ^ r :=
  ((measurable_of_countable fun j : ℕ => (j : ℝ)).comp
    (measurable_line_ups k c d measurableSet_Ioc)).pow_const r

/-- **A line that ends at the data** has as many crossings as one that starts there. -/
theorem mom_flip (r k : ℕ) {d : ℝ} (hd : d ≠ 0) :
    ∫ Y, (ups (line (k - d) d) Y (Ioc 0 1) : ℝ) ^ r ∂iidLaw uniformLaw k = mom r k d := by
  have h0 := integral_map (μ := iidLaw uniformLaw k) (flip_law k).measurable.aemeasurable
    (measurable_ups_pow r k 0 d).aestronglyMeasurable
  rw [(flip_law k).map_eq] at h0
  rw [mom, h0]
  refine integral_congr_ae ?_
  filter_upwards [TameBins.FlatPiece.ae_nice k, ae_avoid uniform_ac
    (countable_range fun z : ℤ => ((z : ℝ) - (k - d)) / d) k] with Y h1 h2
  rw [ups_flip h1.inj h1.mem fun i z h => h2 i ⟨z, by simp only [← h, line]; field_simp; ring⟩]
  simp

end TwoNormal
