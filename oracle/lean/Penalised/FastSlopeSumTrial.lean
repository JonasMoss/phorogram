module
public import Penalised.FastSlopeSumFlats
import Mathlib.Tactic

/-! Local replacement with a long-bin perturbation and arbitrary charges for short bins. See oracle/notes/response-profile.md, Local comparison with all bin widths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumTrial
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate MarkedPieces SlopeSumEnvelope ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumBounds SlopeSumFit SlopeSumMarked SlopeSumClip SlopeSumFree
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C D S : Bins}
  {a b u w h L p m U l r x y z α K M T R γ : ℝ}
  {N : ℕ → ℕ} {V W A : ℕ → ℝ}
  {Q : Measure ℝ} {e d : ℝ × ℝ}

variable {s t c q v : ℝ}

variable {k : ℕ} {F : (ℝ × ℝ) → ℝ} {G : Finset ℝ}

variable {ν : Measure (Fin n → ℝ)} {H : (ℝ × ℝ) → ℝ} {δ : ℝ}

structure Trial (w x y δ : ℝ) (H : (ℝ × ℝ) → ℝ) (B : Bins) : Prop where
  feasible : Feasible w x y B
  bound : ∀ C, Feasible w x y C → ∑ e ∈ C, H e ≤ (∑ e ∈ B, H e) + δ

theorem Trial.patch (hf : Trial w x y δ H B) (hd : D ⊆ B) (hp : Piece a b D)
    (hs : Feasible w a b S) (hl : x ≤ a) (hr : b ≤ y) :
    ∑ e ∈ S, H e ≤ (∑ e ∈ D, H e) + δ := by
  have hb := hf.feasible
  have hsub : B \ D ⊆ B := Finset.sdiff_subset
  have hc (e) (he : e ∈ B \ D) (d) (hd' : d ∈ S) : e.2 ≤ d.1 ∨ d.2 ≤ e.1 := by
    obtain ⟨h₁,h₂,h₃⟩ := hs.1.proper d hd'
    by_cases ha : e.2 ≤ a
    · exact Or.inl (ha.trans h₁)
    by_cases hx : b ≤ e.1
    · exact Or.inr (h₃.trans hx)
    obtain ⟨u,hu,ht⟩ := hp.covers (max a e.1)
      ⟨le_max_left ..,max_lt (h₁.trans_lt (h₂.trans_le h₃)) (lt_of_not_ge hx)⟩
    have hh := max_lt (lt_of_not_ge ha) (hb.1.proper _ (hsub he)).2.1
    rcases hb.1.sep e (hsub he) u (hd hu) with rfl|ha|hb
    · exact ((Finset.mem_sdiff.mp he).2 hu).elim
    · exact (hh.not_ge (ha.trans ht.1)).elim
    exact (ht.2.not_ge (hb.trans (le_max_right ..))).elim
  have hdis : Disjoint (B \ D) S := Finset.disjoint_left.mpr fun e he h =>
    (hs.1.proper e h).2.1.not_ge ((hc e he e h).elim id id)
  have hnew : Feasible w x y ((B \ D) ∪ S) := by
    refine ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with h|h
      · exact hb.1.proper e (hsub h)
      obtain ⟨h₁,h₂,h₃⟩ := hs.1.proper _ h
      exact ⟨hl.trans h₁,h₂,h₃.trans hr⟩
    · intro e he d hd'
      rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hd' with hu|hu
      · exact hb.1.sep e (hsub he) d (hsub hu)
      · exact Or.inr (hc e he d hu)
      · exact Or.inr (hc d hu e he).symm
      exact hs.1.sep e he d hu
    · intro t ht
      by_cases h : t ∈ Ico a b
      · obtain ⟨e,he,het⟩ := hs.1.covers t h
        exact ⟨e,Finset.mem_union_right _ he,het⟩
      obtain ⟨e,he,het⟩ := hb.1.covers t ht
      refine ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,?_⟩),het⟩
      intro he'
      obtain ⟨h₁,_,h₂⟩ := hp.proper e he'
      exact h ⟨h₁.trans het.1,het.2.trans_le h₂⟩
    exact fun e he => (Finset.mem_union.mp he).elim (fun h => hb.2 e (hsub h)) (hs.2 e)
  have hu := hf.bound _ hnew
  rw [Finset.sum_union hdis] at hu
  linarith only [hu,Finset.sum_sdiff hd (f := H)]

theorem Trial.split (hf : Trial w x y δ H B) (he : (l,r) ∈ B) (hw : 0 < w)
    (h₁ : w ≤ a-l) (h₂ : w ≤ b-a) (h₃ : w ≤ c-b) (h₄ : w ≤ r-c) :
    H (l,a) + H (a,b) + H (b,c) + H (c,r) ≤ H (l,r) + δ := by
  have i := Feasible.singleton hw h₁
  have j := Feasible.singleton hw h₂
  have k := Feasible.singleton hw h₃
  have m := Feasible.singleton hw h₄
  have ij := i.append j (by linarith) (by linarith)
  have ijk := ij.append k (by linarith) (by linarith)
  have ijkm := ijk.append m (by linarith) (by linarith)
  obtain ⟨hl,ht,hr⟩ := hf.feasible.1.proper _ he
  have hd : Piece l r {(l,r)} := Patch.singleton ht trivial trivial
  have h := hf.patch (Finset.singleton_subset_iff.mpr he) hd ijkm hl hr
  rwa [Finset.sum_union (ijk.1.disjoint m.1),Finset.sum_union (ij.1.disjoint k.1),
    Finset.sum_union (i.1.disjoint j.1),Finset.sum_singleton,Finset.sum_singleton,
    Finset.sum_singleton,Finset.sum_singleton,Finset.sum_singleton] at h

end OracleCount.Penalised.Extreme.Fast.SlopeSumTrial
