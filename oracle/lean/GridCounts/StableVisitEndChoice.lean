module
public import GridCounts.StableVisitResidual
import Mathlib.Tactic

/-! # Selecting an end without meetings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the larger signed count difference at the two ends. Positive
overlap of the meeting edges keeps every intervening opposite knot
in the selected end. For a nonpositive target a singleton pair suffices.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def visitContains (x y : ℕ → ℝ) (m : ℕ) (X Y : Finset ℕ) : Prop :=
  ∀ l ∈ X, ∀ r ∈ X, ∀ n ≤ m, x l ≤ y n → y n ≤ x r → n ∈ Y

def visitFreeEnd (W : ℝ → ℝ) (x y : ℕ → ℝ) (j m : ℕ) (U V : Finset ℕ) : Prop :=
  visitContains x y m U V ∧ visitContains y x j V U ∧
    ∃ a b c d, a ≤ b ∧ c ≤ d ∧ U = Finset.Icc a b ∧ V = Finset.Icc c d ∧
      visitFree (visitMeetAt W x y) a b c d

variable {x y : ℕ → ℝ} {S : Set ℝ} {L : ℝ} {j m a b c d l r : ℕ}
    {W : ℝ → ℝ} {X Y : Finset ℕ} {g : ℝ}

private theorem visitContains.prefix
    (h : visitContains x y m (Finset.Icc a b) (Finset.Icc c d))
    (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : b < j) (hl : l ≤ b) (hr : r < m) (ho : x l < y (r+1)) :
    visitContains x y m (Finset.Icc a l) (Finset.Icc c r) := by
  intro i hi i' hi' n hn hu hv
  have hs : Finset.Icc a l ⊆ Finset.Icc a b :=
    fun _ he => mem_Icc.mpr ⟨(mem_Icc.mp he).1,(mem_Icc.mp he).2.trans hl⟩
  have he := (mem_Icc.mp hi').2
  have hl' := hl.trans hb.le
  have ht := hx.mono.monotoneOn (he.trans hl') hl' he
  exact mem_Icc.mpr ⟨(mem_Icc.mp (h i (hs hi) i' (hs hi') n hn hu hv)).1,
    Nat.le_of_lt_succ ((hy.mono.lt_iff_lt hn hr).mp ((hv.trans ht).trans_lt ho))⟩

private theorem visitContains.suffix
    (h : visitContains x y m (Finset.Icc a b) (Finset.Icc c d))
    (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : b < j) (ha : a ≤ l) (hr : r ≤ m) (ho : y (r-1) < x l) :
    visitContains x y m (Finset.Icc l b) (Finset.Icc r d) := by
  intro i hi i' hi' n hn hu hv
  have hs : Finset.Icc l b ⊆ Finset.Icc a b :=
    fun _ he => mem_Icc.mpr ⟨ha.trans (mem_Icc.mp he).1,(mem_Icc.mp he).2⟩
  obtain ⟨he,he'⟩ := mem_Icc.mp hi
  have hi'j := he'.trans hb.le
  have ht := hx.mono.monotoneOn (he.trans hi'j) hi'j he
  have hlt := (hy.mono.lt_iff_lt ((Nat.sub_le r 1).trans hr) hn).mp
    (ho.trans_le (ht.trans hu))
  exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp (h i (hs hi) i' (hs hi') n hn hu hv)).2⟩

private theorem visitFreeEnd.single
    (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hj : X ⊆ range j) (hm : Y ⊆ range m)
    (hc : visitContains x y m X Y) (hc' : visitContains y x j Y X) :
    ∃ i ∈ X, ∃ n ∈ Y, visitFreeEnd W x y j m {i} {n} := by
  obtain ⟨i,hi,n,hn,he⟩ : ∃ i ∈ X, ∃ n ∈ Y, (∃ l ∈ X, ∃ r ∈ Y, x l = y r) → x i = y n := by
    by_cases h : ∃ l ∈ X, ∃ r ∈ Y, x l = y r
    · obtain ⟨l,hl,r,hr,he⟩ := h
      exact ⟨l,hl,r,hr,fun _ => he⟩
    obtain ⟨i,hi⟩ := hX
    obtain ⟨n,hn⟩ := hY
    exact ⟨i,hi,n,hn,fun h' => (h h').elim⟩
  refine ⟨i,hi,n,hn,?_,?_,i,i,n,n,le_rfl,le_rfl,by simp,by simp,?_⟩
  · intro l hl r hr s hs hu hv
    rw [mem_singleton.mp hl] at hu
    rw [mem_singleton.mp hr] at hv
    exact mem_singleton.mpr (hy.mono.injOn hs (mem_range.mp (hm hn)).le
      ((le_antisymm hv hu).trans (he ⟨i,hi,s,hc i hi i hi s hs hu hv,le_antisymm hu hv⟩)))
  · intro l hl r hr s hs hu hv
    rw [mem_singleton.mp hl] at hu
    rw [mem_singleton.mp hr] at hv
    exact mem_singleton.mpr (hx.mono.injOn hs (mem_range.mp (hj hi)).le
      ((le_antisymm hv hu).trans (he ⟨s,hc' n hn n hn s hs hu hv,n,hn,le_antisymm hv hu⟩).symm))
  intro l hl hl'
  exact (hl.not_gt hl').elim

theorem visitResidual.end_choice (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (h : visitResidual (visitMeetAt W x y) X Y g) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hj : X ⊆ range j) (hm : Y ⊆ range m)
    (hc : visitContains x y m X Y) (hc' : visitContains y x j Y X) (σ : ℝ) :
    ∃ U V : Finset ℕ, U ⊆ X ∧ V ⊆ Y ∧ visitFreeEnd W x y j m U V ∧
      σ*g ≤ 2*(σ*visitVertexGap U V) := by
  rcases le_total (σ*g) 0 with hneg|hpos
  · obtain ⟨i,hi,n,hn,he⟩ := visitFreeEnd.single (W:=W) hx hy hX hY hj hm hc hc'
    exact ⟨_,_,singleton_subset_iff.mpr hi,singleton_subset_iff.mpr hn,he,
      by simpa [visitVertexGap] using hneg⟩
  obtain ⟨a,b,c,d,l,e,r,t,rfl,rfl,ht,hg⟩ := h.both ⟨hX,hY⟩
  obtain ⟨ha,hl,hb,hc₁,hr,hd,hf,hf',ht⟩ := ht
  have hbj := mem_range.mp (hj (mem_Icc.mpr ⟨ha.trans (hl.trans hb),le_rfl⟩))
  have hdm := mem_range.mp (hm (mem_Icc.mpr ⟨hc₁.trans (hr.trans hd),le_rfl⟩))
  rcases ht with ⟨he,ht,rfl,rfl⟩|⟨ho,ht⟩
  · refine ⟨_,_,Subset.rfl,Subset.rfl,⟨hc,hc',a,l,c,r,ha,hc₁,rfl,rfl,hf⟩,?_⟩
    rw [visitVertexGap_eq ha hc₁ rfl rfl]
    simp only [he,ht,visitGapBins,Nat.sub_self,Nat.cast_zero,sub_self,add_zero] at hg
    unfold visitGapBins
    linarith only [hpos,congrArg (σ * ·) hg]
  rcases le_total (σ*visitGapBins e b t d) (σ*visitGapBins a l c r) with hle|hle
  · have h₁ := hl.trans hb
    have h₂ := hr.trans hd
    obtain ⟨hp,hq⟩ := visitMeet.overlap ho (hx.inc l (h₁.trans_lt hbj)) (hy.inc r (h₂.trans_lt hdm))
    refine ⟨Finset.Icc a l,Finset.Icc c r,?_,?_,
      ⟨hc.prefix hx hy hbj h₁ (h₂.trans_lt hdm) hp,hc'.prefix hy hx hdm h₂ (h₁.trans_lt hbj) hq,
        a,l,c,r,ha,hc₁,rfl,rfl,hf⟩,?_⟩
    · exact fun _ hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans h₁⟩
    · exact fun _ hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans h₂⟩
    rw [hg,visitVertexGap_eq ha hc₁ rfl rfl]
    linarith only [hle]
  have hs : 1 ≤ e ∧ 1 ≤ t ∧ visitMeetAt W x y (e-1) (t-1) := by
    rcases ht with ⟨rfl,rfl⟩|⟨he,ht,hm⟩
    · exact ⟨by omega,by omega,by simpa using ho⟩
    exact ⟨by omega,by omega,hm⟩
  have hp := visitMeet.overlap hs.2.2 (hx.inc (e-1) (by omega)) (hy.inc (t-1) (by omega))
  rw [Nat.sub_add_cancel hs.1,Nat.sub_add_cancel hs.2.1] at hp
  refine ⟨Finset.Icc e b,Finset.Icc t d,?_,?_,
    ⟨hc.suffix hx hy hbj (ha.trans hl) (hd.trans hdm.le) hp.2,
      hc'.suffix hy hx hdm (hc₁.trans hr) (hb.trans hbj.le) hp.1,
      e,b,t,d,hb,hd,rfl,rfl,hf'⟩,?_⟩
  · exact fun _ hi => mem_Icc.mpr ⟨(ha.trans hl).trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2⟩
  · exact fun _ hi => mem_Icc.mpr ⟨(hc₁.trans hr).trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2⟩
  rw [hg,visitVertexGap_eq hb hd rfl rfl]
  linarith only [hle]

end OracleCount.GridCone
