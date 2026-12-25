module

public import TameBins.CountInterface
public import TameBins.LinksLine
import Mathlib.Tactic

/-!
# From best contents to bins

Each list of best contents belongs to a set of bins whose loss is as close to the least one as we
like, with the same number of occupied bins and the same number of bins with `k` observations.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Finite
open FreeCuts (Knot below upto loss)
open OracleCount (Bins LineFit sampleMass binValue occupied sizeCount)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {B : Bins} {τ τ' : ℝ}

theorem near_mono (h : NearD D f X τ B) (hτ : τ ≤ τ') : NearD D f X τ' B :=
  ⟨h.1, fun C hC => (h.2 C hC).trans (by linarith)⟩

/-- The value one for a bin with `k` observations. -/
def isSize (X : Fin n → ℝ) (k : ℕ) (e : ℝ × ℝ) : ℝ := by
  classical exact if (n : ℝ) * sampleMass X e.1 e.2 = k then 1 else 0

theorem size_sum (X : Fin n → ℝ) (B : Bins) (k : ℕ) :
    (sizeCount X B k : ℝ) = ∑ e ∈ B, isSize X k e := by
  classical
  simp only [sizeCount, isSize, Finset.sum_boole]

theorem list_count (X : Fin n → ℝ) (L : List ℝ) (h : L.IsChain (· < ·)) {k : ℕ} (hk : 1 ≤ k) :
    ((contents (L.map (leftKnot X))).count k : ℝ) = pairSum (isSize X k) L := by
  induction L with
  | nil => simp [contents, pairSum]
  | cons a L ih => cases L with
    | nil => simp [contents, pairSum]
    | cons b L =>
      have hc := List.isChain_cons_cons.1 h
      have h2 := ih hc.2
      simp only [List.map_cons] at h2 ⊢
      rw [contents, pairSum, ← h2, isSize]
      have hm := FreeCuts.below_mono X hc.1.le
      have e : (n : ℝ) * sampleMass X a b = k ↔ (leftKnot X b).2 - (leftKnot X a).2 = k := by
        have e1 : (n : ℝ) * sampleMass X a b = ((below X b - below X a : ℕ) : ℝ) := by
          rw [sampleMass_below X hc.1.le, Nat.cast_sub hm]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · have : ∀ t, below X t = 0 := fun t => by simp [below]
            simp [this]
          · field_simp
        rw [e1, Nat.cast_inj]; rfl
      simp only [e]
      by_cases h1 : (leftKnot X a).2 < (leftKnot X b).2
      · rw [ite_eq_left h1, List.count_cons]
        simp only [beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [add_comm]
      · rw [ite_eq_right h1, ite_eq_right (by omega), zero_add]

/-- From knots to bins, with the numbers of observations. -/
theorem exists_bins (h : IsHist D X s) (hl : ∀ p ∈ s, p.2 = below X p.1) (f : ℝ → ℝ) :
    ∃ B : Bins, FitD D X B ∧ ∑ e ∈ B, binValue f X e.1 e.2 = loss f n s ∧
      occupied X B = (contents s).length ∧
        ∀ k, 1 ≤ k → sizeCount X B k = (contents s).count k := by
  obtain ⟨p, t, rfl, h0, h1⟩ := h.exists_cons
  have e : ((p :: t).map Prod.fst).map (leftKnot X) = p :: t := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (p :: t)]
    exact List.map_congr_left fun q hq => Prod.ext rfl (hl q hq).symm
  have hc : ((p :: t).map Prod.fst).IsChain (· < ·) :=
    (List.isChain_map _).2 (h.chain.imp fun _ _ h => h.1)
  obtain ⟨hs1, hs2⟩ := list_sums f X _ hc
  have hs3 := fun k => list_count X _ hc (k := k)
  rw [e] at hs1 hs2
  simp only [e] at hs3
  obtain ⟨B, b1, b2, b3, b4⟩ := bins_of_list (t.map Prod.fst) p.1 (by simpa using hc)
  have hlast : (p.1 :: t.map Prod.fst).getLast (by simp) = ((p :: t).getLast (by simp)).1 := by
    have : p.1 :: t.map Prod.fst = (p :: t).map Prod.fst := rfl
    simp only [this, List.getLast_map]
  rw [hlast] at b3
  have hD : ∀ x ∈ p.1 :: t.map Prod.fst, x ∈ D := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (show x ∈ (p :: t).map Prod.fst from hx)
    exact h.place q hq
  refine ⟨B, ⟨⟨fun e he => (b1 e he).1, b2, fun k => b3 _ ?_ ?_⟩,
    fun e he => ⟨hD _ (b1 e he).2.2.1, hD _ (b1 e he).2.2.2⟩⟩, ?_, ?_, fun k hk => ?_⟩
  · exact below_eq_none ((hl p (by simp)).symm.trans h0) k
  · exact below_eq_all ((hl _ (List.getLast_mem _)).symm.trans h1) k
  · rw [hs1]; exact (b4 _).symm
  · have : (occupied X B : ℝ) = (contents (p :: t)).length := by
      rw [occupied_sum, hs2]; exact (b4 _).symm
    exact_mod_cast this
  · have : (sizeCount X B k : ℝ) = (contents (p :: t)).count k := by
      rw [size_sum, hs3 k hk]; exact (b4 _).symm
    exact_mod_cast this

/-- Best contents are the contents of bins arbitrarily close to the least loss. -/
theorem exists_nearD (hf : Integrable f) (hD : D.OrdConnected) (hD' : D.Nonempty)
    (hX : Function.Injective X) (hr : ∀ i, X i ∈ D → ∃ b ∈ D, X i < b) {c : List ℕ}
    (hc : c ∈ best f D X) (hτ : 0 < τ) : ∃ B, NearD D f X τ B ∧ occupied X B = c.length ∧
      ∀ k, 1 ≤ k → sizeCount X B k = c.count k := by
  obtain ⟨s, hs, rfl⟩ := hc (τ / 2) (half_pos hτ)
  obtain ⟨t, h1, h2, h3, h4⟩ := hs.1.move hf (reaches_left hD hX hr) (half_pos hτ)
  obtain ⟨B, h5, h6, h7, h8⟩ := exists_bins h1 h2 f
  refine ⟨B, ⟨h5, fun C hC => ?_⟩, by rw [h7, h3], fun k hk => by rw [h8 k hk, h3]⟩
  obtain ⟨s', h9, h10, -⟩ := exists_hist_of_bins hD' hC.1 hC.2 f
  linarith [hs.2 s' h9]

/-- Almost surely no observation is the right end of `D`. -/
theorem ae_not_last (hf : Density f) (D : Set ℝ) (n : ℕ) :
    ∀ᵐ X ∂samples f n, ∀ i, X i ∈ D → ∃ b ∈ D, X i < b := by
  refine ae_samples hf n (P := fun x => x ∈ D → ∃ b ∈ D, x < b) ?_
  have hs : {x | x ∈ D ∧ ∀ b ∈ D, b ≤ x}.Subsingleton := fun x hx y hy =>
    le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hs.countable.measure_zero volume)] with x hx _ hD
  by_contra! hc
  exact hx ⟨hD, hc⟩

end TameBins.Finite
