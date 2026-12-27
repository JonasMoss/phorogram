module
public import Penalised.FastSlopeSumRunKeep
import Mathlib.Tactic

/-! Exact exterior scores for local marked trials. The gap bin records its
endpoints but contributes neither a fitted score nor a mark. See
oracle/notes/response-profile.md, Count tests and the all-long comparison,
and oracle/notes/rare-exterior.md, A proxy for all exterior choices. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOuterFrame
open Real Set ShapeInterface ShapeReplace SlopeSumMarked SlopeSumTrial
open scoped Classical

variable {n : ℕ} {Y : Fin n → ℝ} {H : ℝ × ℝ → ℝ} {D F C S : Bins}
  {w x y l r h α p v z d τ A B u t δ ρ η : ℝ}

/-- Local feasibility and exact score change for a contiguous replacement. -/
theorem change (hd : Feasible w x y D) (hc : C ⊆ D) (hp : Piece l r C)
    (hs : Feasible w l r S) (hl : x ≤ l) (hr : r ≤ y) (g : ℝ × ℝ → ℝ) :
    Feasible w x y ((D \ C) ∪ S) ∧
    (∑ e ∈ (D \ C) ∪ S, g e) - (∑ e ∈ D, g e) = (∑ e ∈ S, g e) - ∑ e ∈ C, g e := by
  have hsub : D \ C ⊆ D := Finset.sdiff_subset
  have cross (e) (he : e ∈ D \ C) (b) (hb : b ∈ S) : e.2 ≤ b.1 ∨ b.2 ≤ e.1 := by
    obtain ⟨h₁,h₂,h₃⟩ := hs.1.proper b hb
    by_cases ha : e.2 ≤ l
    · exact Or.inl (ha.trans h₁)
    by_cases hx : r ≤ e.1
    · exact Or.inr (h₃.trans hx)
    obtain ⟨a,hu,ht⟩ := hp.covers (max l e.1)
      ⟨le_max_left ..,max_lt (h₁.trans_lt (h₂.trans_le h₃)) (lt_of_not_ge hx)⟩
    have hh := max_lt (lt_of_not_ge ha) (hd.1.proper _ (hsub he)).2.1
    rcases hd.1.sep e (hsub he) a (hc hu) with rfl|ha|hb
    · exact ((Finset.mem_sdiff.mp he).2 hu).elim
    · exact (hh.not_ge (ha.trans ht.1)).elim
    exact (ht.2.not_ge (hb.trans (le_max_right ..))).elim
  have hdis : Disjoint (D \ C) S := Finset.disjoint_left.mpr fun e he h =>
    (hs.1.proper e h).2.1.not_ge ((cross e he e h).elim id id)
  refine ⟨⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩,?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact hd.1.proper e (hsub h)
    obtain ⟨h₁,h₂,h₃⟩ := hs.1.proper _ h
    exact ⟨hl.trans h₁,h₂,h₃.trans hr⟩
  · intro e he b hb
    rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hb with hu|hu
    · exact hd.1.sep e (hsub he) b (hsub hu)
    · exact Or.inr (cross e he b hu)
    · exact Or.inr (cross b hu e he).symm
    exact hs.1.sep e he b hu
  · intro t ht
    by_cases h : t ∈ Ico l r
    · obtain ⟨e,he,het⟩ := hs.1.covers t h
      exact ⟨e,Finset.mem_union_right _ he,het⟩
    obtain ⟨e,he,het⟩ := hd.1.covers t ht
    refine ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,?_⟩),het⟩
    intro he'
    obtain ⟨h₁,_,h₂⟩ := hp.proper e he'
    exact h ⟨h₁.trans het.1,het.2.trans_le h₂⟩
  · exact fun e he => (Finset.mem_union.mp he).elim (fun h => hd.2 e (hsub h)) (hs.2 e)
  rw [Finset.sum_union hdis]
  linarith only [Finset.sum_sdiff hc (f := g)]

structure Frame (w x y l r : ℝ) (F : Bins) : Prop where
  valid : Feasible w x y F
  span : (l,r) ∈ F

def outside (α p v : ℝ) (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) (l r : ℝ) (F : Bins) :=
  ((∑ e ∈ F, marked α p Y H e) - marked α p Y H (l,r)) / v^α

abbrev plug := OuterFrame.plug

theorem rescale (hf : ShapeSwap.Fits w l r t u) (hw : 0 < w)
    (α p v : ℝ) (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) :
    (∑ e ∈ ShapeSwap.bins l r t u, marked α p Y H e) / v^α =
      ShapeSwap.value α p v Y l r t u + (∑ e ∈ ShapeSwap.bins l r t u, H e) / v^α := by
  simp only [marked,Finset.sum_add_distrib,← criterion_sum,add_div,hf.rescale hw]

theorem Frame.insert (hf : Frame w x y l r F) (hw : 0 < w)
    (hc : ShapeSwap.Fits w l r t u) (α p v : ℝ) (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) :
    Feasible w x y (plug F l r t u) ∧
    (∑ e ∈ plug F l r t u, marked α p Y H e) / v^α =
      outside α p v Y H l r F + ShapeSwap.value α p v Y l r t u +
        (∑ e ∈ ShapeSwap.bins l r t u, H e) / v^α := by
  have hs := Finset.singleton_subset_iff.mpr hf.span
  have h₁ := (Feasible.singleton hw (show w ≤ r-l from hf.valid.2 _ hf.span)).1
  obtain ⟨hl,_,hr⟩ := hf.valid.1.proper _ hf.span
  obtain ⟨hp,he⟩ := change hf.valid hs h₁ (hc.feasible hw) hl hr (marked α p Y H)
  refine ⟨hp,?_⟩
  rw [add_assoc,← rescale hc hw,outside,← add_div]
  rw [Finset.sum_singleton] at he
  unfold plug OuterFrame.plug
  congr 1
  linarith only [he]

theorem Frame.bound (hf : Frame w x y l r F) (hw : 0 < w) (hv : 0 < v)
    (fit : Trial w x y δ (marked α p Y H) D) (hc : ShapeSwap.Fits w l r t u) :
    outside α p v Y H l r F + ShapeSwap.value α p v Y l r t u +
      (∑ e ∈ ShapeSwap.bins l r t u, H e) / v^α ≤
      (∑ e ∈ D, marked α p Y H e) / v^α + δ / v^α := by
  obtain ⟨hp,he⟩ := hf.insert hw hc α p v Y H
  rw [← he,← add_div]
  exact div_le_div_of_nonneg_right (fit.bound _ hp) (rpow_pos_of_pos hv α).le

theorem close (hd : Feasible w x y D) (hw : 0 < w) (c : Cut D d l t u r)
    (α p v : ℝ) (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) :
    ∃ F, Frame w x y l r F ∧ (∑ e ∈ D, marked α p Y H e) / v^α =
      outside α p v Y H l r F + ShapeSwap.value α p v Y l r t u +
        (∑ e ∈ ShapeSwap.bins l r t u, H e) / v^α := by
  have hs : ShapeSwap.bins l r t u ⊆ D := (ShapeCore.same_bins l t u r) ▸ c.subset
  have hf : ShapeSwap.Fits w l r t u :=
    ⟨hd.2 _ c.1,c.2.2.2.2.imp_right (fun h => hd.2 _ h.1),hd.2 _ c.2.1⟩
  have htu : t ≤ u := c.2.2.2.2.elim (fun h => h.ge) (fun h => (hd.1.proper _ h.1).2.1.le)
  have he := Feasible.singleton hw (show w ≤ r-l by linarith only [hf.left,hf.right,htu,hw])
  obtain ⟨hp,heq⟩ := change hd hs (hf.feasible hw).1 he (hd.1.proper _ c.1).1
    (hd.1.proper _ c.2.1).2.2 (marked α p Y H)
  refine ⟨_,⟨hp,Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩,?_⟩
  rw [add_assoc,← rescale hf hw,outside,← add_div]
  rw [Finset.sum_singleton] at heq
  congr 1
  linarith only [heq]

structure Allowed (w x y z h τ ρ A B : ℝ) (F : Bins) : Prop where
  frame : Frame w x y (z+h*A) (z+h*B) F
  left : -3*ρ ≤ A
  right : B ≤ 3*ρ
  before : A+ρ/2 ≤ 0
  after : τ+ρ/2 ≤ B

theorem Allowed.fits (hf : Allowed w x y z h τ ρ A B F) (hh : 0 < h)
    (hw : w ≤ h*(ρ/2)) (ht : t ∈ Icc 0 τ) :
    ShapeSwap.Fits w (z+h*A) (z+h*B) (z+h*t) (z+h*t) := by
  refine ⟨hw.trans ?_,.inl rfl,hw.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (hf.before.trans ht.1) hh.le,mul_add h A (ρ/2)]
  · have hu : t+ρ/2 ≤ B := (add_le_add_left ht.2 _).trans hf.after
    linarith only [mul_le_mul_of_nonneg_left hu hh.le,mul_add h t (ρ/2)]

theorem selected (hd : Feasible w x y D) (hw : 0 < w) (hh : 0 < h)
    (c : Cut D d l t u r) (hg : ShapeAnchor.Regular ((l-z)/h) ((r-z)/h) τ ρ η)
    (α p v : ℝ) (Y : Fin n → ℝ) (H : ℝ × ℝ → ℝ) :
    ∃ F, Allowed w x y z h τ ρ ((l-z)/h) ((r-z)/h) F ∧
      (∑ e ∈ D, marked α p Y H e) / v^α =
        outside α p v Y H l r F + ShapeSwap.value α p v Y l r t u +
          (∑ e ∈ ShapeSwap.bins l r t u, H e) / v^α := by
  obtain ⟨F,hf,he⟩ := close hd hw c α p v Y H
  refine ⟨F,⟨?_,hg.left,hg.right,hg.before,hg.after⟩,he⟩
  simpa only [mul_div_cancel₀ _ hh.ne',add_sub_cancel] using hf

end OracleCount.Penalised.Extreme.Fast.SlopeSumOuterFrame
