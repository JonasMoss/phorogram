module
public import Penalised.FastSlopeSumInsertion
import Mathlib.Tactic

/-! A buffered tiling can be exposed in any feasible histogram. Exterior and tile scores are kept separately. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumBoundary
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumCut SlopeSumForce SlopeSumMany ShapeResidual ShapeSplit SlopeSumMarked SlopeSumBounds SlopeSumEnvelope SlopeSumInsert SlopeSumExpectation SlopeSumInsertion SlopeSumFrame SlopeSumGrid SlopeSumTiling SlopeSumGlue
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R : ℝ}
  {F H : (ℝ × ℝ) → ℝ} {G : Finset ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
variable {Q : Measure ℝ}
variable {k : ℕ} {ε : ℝ}

variable {P : ℝ → Bins}

theorem endpoints (hP : Conditions f D S l U) (ht : Tiling G S x)
    (hw : 0 < w) (hx : 6*w ≤ x) :
    Spaced w (cuts G x) ∧ (cuts G x).card*x ≤ 2 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨e,he,hl,hr⟩ := ht.margin _ hy
    obtain ⟨hl',_,hr'⟩ := hP.partition.proper _ (hP.subset he)
    constructor <;> linarith
  · intro y hy z hz hne
    exact (ht.ends y hy z hz hne).imp (fun h => by linarith) (fun h => by linarith)
  have hc : (cuts G x).card ≤ G.card + G.card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hc' : ((cuts G x).card:ℝ) ≤ (G.card:ℝ) + G.card := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_right hc' (by linarith : 0 ≤ x),ht.size]

theorem decompose (hb : Valid w B) (hP : Conditions f D S l U)
    (ht : Tiling G S x) (hx : 0 < x) (hk : ∀ y ∈ cuts G x, IsKnot B y) :
    ∃ (E : Bins) (P : ℝ → Bins), Frame w G x E ∧
      (∀ y ∈ G, Feasible w y (y+x) (P y)) ∧ SlopeSumFrame.glue E G P = B := by
  let P := fun y => insideBins B y (y+x)
  have hp (y) (hy : y ∈ G) : Feasible w y (y+x) (P y) := by
    obtain ⟨e,he,hl,hr⟩ := ht.inside _ hy
    obtain ⟨hl',_,hr'⟩ := hP.partition.proper _ (hP.subset he)
    exact inside hb (hl'.trans hl.le) (hr.le.trans hr')
      (hk _ (mem_cuts.mpr ⟨y,hy,Or.inl rfl⟩)) (hk _ (mem_cuts.mpr ⟨y,hy,Or.inr rfl⟩))
  have hs (y) (_ : y ∈ G) : P y ⊆ B := Finset.filter_subset _ _
  exact ⟨_,P,SlopeSumFrame.extract hb hx (fun y hy => (hp _ hy).1) hs,hp,
    SlopeSumFrame.restore hs⟩

theorem decompose_marked (hP : Conditions f D S l U)
    (ht : Tiling G S (tileWidth h L)) (hw : 0 < w) (hx : 6*w ≤ tileWidth h L)
    (hu : Allows n Y α w h L ε) (hp : p ∈ Icc (L/2) (2*L))
    (hH : ∀ e, |H e| ≤ L) (hb : Valid w B) :
    ∃ (E : Bins) (P : ℝ → Bins), Frame w G (tileWidth h L) E ∧
      SlopeSumBundle.legal G w h L P ∧
      h*(∑ e ∈ B, marked α p Y H e) ≤ h*(∑ e ∈ E, marked α p Y H e) +
        (∑ y ∈ G, h*(∑ e ∈ P y, marked α p Y H e)) + ε := by
  obtain ⟨hs,hc⟩ := endpoints hP ht hw hx
  obtain ⟨C,hC,hk,hh⟩ := hu p hp _ hs hc H hH B hb
  obtain ⟨E,P,hE,hq,rfl⟩ := decompose hC hP ht (by linarith) hk
  have hpiece := fun y hy => (hq y hy).1
  rw [SlopeSumFrame.glue,Finset.sum_union (SlopeSumFrame.disjoint hE hpiece),
    Finset.sum_biUnion (SlopeSumFrame.pairwise ht.sep hpiece),mul_add,Finset.mul_sum G] at hh
  exact ⟨E,P,hE,hq,hh⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumBoundary
