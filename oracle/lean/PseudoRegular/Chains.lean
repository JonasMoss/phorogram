module

public import PseudoRegular.Defs
import Mathlib.Tactic

/-! Run accounting at cuts and joins. -/

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {B D : Bins}

theorem runs_insert_le (B : Bins) (e : ℝ × ℝ) : runs (insert e B) ≤ runs B + 1 := by
  rw [← Finset.singleton_union, add_comm]
  exact (runs_union_le _ _).trans (Nat.add_le_add_right
    ((runs_le_card _).trans (Finset.card_singleton _).le) _)

theorem runs_erase_le (B : Bins) (e : ℝ × ℝ) : runs (B.erase e) ≤ runs B + 1 := by
  let s := (e.2, 2 * e.2 - e.1)
  have h : runStarts (B.erase e) ⊆ insert s (runStarts B) := by
    intro a ha
    obtain ⟨h1,h2⟩ := mem_runStarts.mp ha
    by_cases hp : prev a = e
    · subst e
      exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl (by simp [s,prev])))
    · exact Finset.mem_insert.mpr (Or.inr (mem_runStarts.mpr
        ⟨Finset.mem_of_mem_erase h1,fun hx => h2 (Finset.mem_erase.mpr ⟨hp,hx⟩)⟩))
  exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _)

theorem runs_split_le (B : Bins) (l x r : ℝ) : runs (splitBin B l x r) ≤ runs B + 3 :=
  (runs_insert_le _ _).trans (Nat.succ_le_succ
    ((runs_insert_le _ _).trans (Nat.succ_le_succ (runs_erase_le _ _))))

theorem same_left (h : FreePartition B) {e f : ℝ × ℝ} (he : e ∈ B) (hf : f ∈ B)
    (ha : e.1 = f.1) : e = f := by
  rcases h.sep _ he _ hf with a|a|a
  · exact a
  · exact ((h.proper _ he).2.1.not_ge (a.trans_eq ha.symm)).elim
  · exact ((h.proper _ hf).2.1.not_ge (a.trans_eq ha)).elim

/-- One run means that every bin has the width of the initial bin. -/
theorem runs_eq_one_iff (h : FreePartition B) :
    runs B = 1 ↔ ∃ d : ℝ, ∀ e ∈ B, e.2 - e.1 = d := by
  obtain ⟨b,hb,hz,hb'⟩ := h.covers 0 ⟨le_rfl,one_pos⟩
  have bs : b ∈ runStarts B := by
    refine mem_runStarts.mpr ⟨hb,fun hp => ?_⟩
    have ha : 2*b.1-b.2 ≥ 0 := (h.proper _ hp).1
    linarith
  constructor
  · intro hr
    refine ⟨b.2-b.1,?_⟩
    by_contra! hn
    obtain ⟨a,ha,hne⟩ := hn
    obtain ⟨e,he,hm⟩ := Finset.exists_min_image
      (B.filter fun e => e.2-e.1 ≠ b.2-b.1) Prod.fst ⟨a,Finset.mem_filter.mpr ⟨ha,hne⟩⟩
    obtain ⟨he,hne⟩ := Finset.mem_filter.mp he
    have es : e ∈ runStarts B := by
      refine mem_runStarts.mpr ⟨he,fun hp => ?_⟩
      have hw : (prev e).2 - (prev e).1 = e.2-e.1 := by unfold prev; dsimp; ring
      have hl := hm _ (Finset.mem_filter.mpr ⟨hp,hw ▸ hne⟩)
      exact (h.proper _ hp).2.1.not_ge hl
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hr
    rw [hc,Finset.mem_singleton] at bs es
    exact hne (by rw [es,bs])
  · rintro ⟨d,hd⟩
    suffices runStarts B = {b} by rw [runs,this,Finset.card_singleton]
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨bs,?_⟩
    intro e he
    obtain ⟨he,hp⟩ := mem_runStarts.mp he
    by_contra hne
    have he0 : 0 < e.1 := lt_of_le_of_ne (h.proper _ he).1 fun hz' =>
      hne (same_left h he hb (hz'.symm.trans (le_antisymm hz (h.proper _ hb).1).symm))
    let S := B.filter fun a => a.1 < e.1
    obtain ⟨a,ha,hm⟩ := Finset.exists_max_image S Prod.fst
      ⟨b,Finset.mem_filter.mpr ⟨hb,hz.trans_lt he0⟩⟩
    obtain ⟨ha,hl⟩ := Finset.mem_filter.mp ha
    have har : a.2 ≤ e.1 := by
      rcases h.sep _ ha _ he with rfl|ha|ha
      · exact (lt_irrefl _ hl).elim
      · exact ha
      · exact ((h.proper _ he).2.1.not_ge (ha.trans hl.le)).elim
    have eq : a.2 = e.1 := by
      by_contra hn
      have ht := lt_of_le_of_ne har hn
      obtain ⟨z,hz',hzl,hzr⟩ := h.covers a.2
        ⟨(h.proper _ ha).1.trans (h.proper _ ha).2.1.le,
          ht.trans_le ((h.proper _ he).2.1.le.trans (h.proper _ he).2.2)⟩
      have hm' := hm z (Finset.mem_filter.mpr ⟨hz',hzl.trans_lt ht⟩)
      rcases h.sep _ ha _ hz' with rfl|hh|hh
      · exact lt_irrefl _ hzr
      · exact (h.proper _ ha).2.1.not_ge (hh.trans hm')
      · exact (h.proper _ ha).2.1.not_ge (hzr.le.trans hh)
    have : prev e = a := Prod.ext (by change 2*e.1-e.2 = a.1; linarith [hd e he,hd a ha]) eq.symm
    exact hp (this.symm ▸ ha)

/-- Exact accounting for a disjoint join. A start disappears exactly when
the other piece supplies its matching predecessor. -/
theorem runs_join (hd : Disjoint B D) :
    runs (B ∪ D) + ((runStarts B).filter fun e => prev e ∈ D).card +
      ((runStarts D).filter fun e => prev e ∈ B).card = runs B + runs D := by
  have he : runStarts (B ∪ D) = ((runStarts B).filter fun e => prev e ∉ D) ∪
      ((runStarts D).filter fun e => prev e ∉ B) := by
    ext e
    simp only [mem_runStarts, Finset.mem_union, Finset.mem_filter]
    tauto
  have dis : Disjoint ((runStarts B).filter fun e => prev e ∉ D)
      ((runStarts D).filter fun e => prev e ∉ B) :=
    hd.mono (fun _ h => (mem_runStarts.mp (Finset.mem_filter.mp h).1).1)
      (fun _ h => (mem_runStarts.mp (Finset.mem_filter.mp h).1).1)
  unfold runs
  rw [he,Finset.card_union_of_disjoint dis]
  have h₁ := Finset.card_filter_add_card_filter_not (s := runStarts B) (fun e => prev e ∈ D)
  have h₂ := Finset.card_filter_add_card_filter_not (s := runStarts D) (fun e => prev e ∈ B)
  omega

/-- Discard the bin crossing a cut, if any. Only the first retained bin
on the right can acquire a new start. -/
theorem runs_cut_le_of_subset (h : FreePartition D) (hs : B ⊆ D) (t : ℝ) :
    runs (B.filter fun e => e.2 ≤ t) + runs (B.filter fun e => t ≤ e.1) ≤ runs B + 1 := by
  let L := B.filter fun e => e.2 ≤ t
  let R := B.filter fun e => t ≤ e.1
  have hl : runStarts L ⊆ runStarts B := by
    intro e he
    obtain ⟨he,hp⟩ := mem_runStarts.mp he
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
    exact mem_runStarts.mpr ⟨he,fun a => hp (Finset.mem_filter.mpr
      ⟨a, (h.proper _ (hs he)).2.1.le.trans ht⟩)⟩
  have hd : Disjoint (runStarts L) (runStarts R) := by
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp (mem_runStarts.mp he).1
    exact (h.proper _ (hs he)).2.1.not_ge (ht.trans (Finset.mem_filter.mp (mem_runStarts.mp hf).1).2)
  change (runStarts L).card + (runStarts R).card ≤ _
  rw [← Finset.card_union_of_disjoint hd]
  by_cases hr : R.Nonempty
  · obtain ⟨a,ha,hm⟩ := Finset.exists_min_image R Prod.fst hr
    refine le_trans (Finset.card_le_card ?_) (Finset.card_insert_le a (runStarts B))
    intro e he
    rcases Finset.mem_union.mp he with he|he
    · exact Finset.mem_insert_of_mem (hl he)
    obtain ⟨he,hp⟩ := mem_runStarts.mp he
    obtain ⟨hb,ht⟩ := Finset.mem_filter.mp he
    by_cases hv : prev e ∈ B
    · have hlt : (prev e).1 < t := lt_of_not_ge fun hn => hp (Finset.mem_filter.mpr ⟨hv,hn⟩)
      obtain ⟨ha,hta⟩ := Finset.mem_filter.mp ha
      have ha' := hm _ he
      apply Finset.mem_insert.mpr
      left
      rcases h.sep _ (hs hv) _ (hs ha) with hy|hy|hy
      · exact (hlt.not_ge (hy.symm ▸ hta)).elim
      · exact same_left h (hs hb) (hs ha) (le_antisymm hy ha')
      · exact ((h.proper _ (hs ha)).2.1.not_ge (hy.trans (hlt.le.trans hta))).elim
    · exact Finset.mem_insert_of_mem (mem_runStarts.mpr ⟨hb,hv⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hr]
    simp [runStarts] at *
    exact (Finset.card_le_card hl).trans (Nat.le_succ _)

theorem runs_cut_le (h : FreePartition B) (t : ℝ) :
    runs (B.filter fun e => e.2 ≤ t) + runs (B.filter fun e => t ≤ e.1) ≤ runs B + 1 :=
  runs_cut_le_of_subset h (Finset.Subset.refl _) t


/-- For increasing cuts, sum the local run counts after discarding every
bin that straddles a cut. The bound also holds for repeated cuts. -/
def blockRuns (B : Bins) : List ℝ → ℕ
  | [] => runs B
  | t :: ts => runs (B.filter fun e => e.2 ≤ t) +
      blockRuns (B.filter fun e => t ≤ e.1) ts

theorem blockRuns_le_of_subset (h : FreePartition D) (hs : B ⊆ D) (ts : List ℝ) :
    blockRuns B ts ≤ runs B + ts.length := by
  induction ts generalizing B with
  | nil => simp [blockRuns]
  | cons t ts ih =>
    have hl := runs_cut_le_of_subset h hs t
    have hr := ih (B := B.filter fun e => t ≤ e.1) ((Finset.filter_subset _ _).trans hs)
    rw [blockRuns, List.length_cons]
    omega

theorem blockRuns_le (h : FreePartition B) (ts : List ℝ) :
    blockRuns B ts ≤ runs B + ts.length :=
  blockRuns_le_of_subset h (Finset.Subset.refl _) ts

end OracleCount.PseudoRegular
