module

public import Count.GridRange

/-! Merge two adjacent bins. The merged partition uses only old knots, so a
minimizer passes the comparison. Adjacent bins of equal height can be merged
without changing the loss. -/

open Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {l x r : ℝ}

def joinBin (B : Bins) (l x r : ℝ) : Bins :=
  insert (l,r) ((B.erase (l,x)).erase (x,r))

theorem PartitionOn.join_old (h : PartitionOn allowed B) (he : (l,x) ∈ B) (hf : (x,r) ∈ B)
    {e : ℝ × ℝ} (hm : e ∈ (B.erase (l,x)).erase (x,r)) : e.2 ≤ l ∨ r ≤ e.1 := by
  obtain ⟨h₁,hm⟩ := Finset.mem_erase.mp hm
  obtain ⟨h₂,hm⟩ := Finset.mem_erase.mp hm
  have ha := (h.sep _ hm _ he).resolve_left h₂
  have hb := (h.sep _ hm _ hf).resolve_left h₁
  have hp := (h.proper _ hm).2.1
  simp only at ha hb
  rcases ha with ha|ha
  · exact .inl ha
  · rcases hb with hb|hb
    · linarith
    · exact .inr hb

theorem PartitionOn.join (h : PartitionOn allowed B) (he : (l,x) ∈ B) (hf : (x,r) ∈ B) :
    PartitionOn allowed (joinBin B l x r) := by
  obtain ⟨hl,hlx,_⟩ := h.proper _ he
  obtain ⟨_,hxr,hr⟩ := h.proper _ hf
  simp only at hl hlx hxr hr
  unfold joinBin
  constructor
  · intro e hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact ⟨hl,hlx.trans hxr,hr⟩
    · exact h.proper _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  · intro e hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact ⟨(h.knots _ he).1,(h.knots _ hf).2⟩
    · exact h.knots _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  · intro e hm g hg
    rcases Finset.mem_insert.mp hm with rfl|hm <;> rcases Finset.mem_insert.mp hg with rfl|hg
    · exact .inl rfl
    · exact .inr (h.join_old he hf hg).symm
    · exact .inr (h.join_old he hf hm)
    · exact h.sep _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)) _
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))
  · intro t ht
    obtain ⟨e,hm,ht'⟩ := h.covers t ht
    by_cases h₁ : e = (l,x)
    · subst h₁
      exact ⟨(l,r),Finset.mem_insert_self _ _,ht'.1,ht'.2.trans hxr⟩
    by_cases h₂ : e = (x,r)
    · subst h₂
      exact ⟨(l,r),Finset.mem_insert_self _ _,hlx.le.trans ht'.1,ht'.2⟩
    exact ⟨e,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h₂,Finset.mem_erase.mpr ⟨h₁,hm⟩⟩),ht'⟩

theorem PartitionOn.not_mem_join (h : PartitionOn allowed B) (he : (l,x) ∈ B) (hf : (x,r) ∈ B) :
    (l,r) ∉ (B.erase (l,x)).erase (x,r) := by
  intro hm
  have h₁ := (h.proper _ he).2.1
  have h₂ := (h.proper _ hf).2.1
  have := h.join_old he hf hm
  simp only at h₁ h₂ this
  rcases this with h|h <;> linarith

theorem PartitionOn.join_card (h : PartitionOn allowed B) (he : (l,x) ∈ B) (hf : (x,r) ∈ B) :
    (joinBin B l x r).card + 1 = B.card := by
  have hne : (x,r) ∈ B.erase (l,x) := by
    refine Finset.mem_erase.mpr ⟨?_,hf⟩
    intro e
    have := (h.proper _ he).2.1
    simp only [Prod.mk.injEq] at e
    simp only at this
    linarith [e.1]
  have h₁ := Finset.card_erase_of_mem hne
  have h₂ := Finset.card_erase_of_mem he
  have h₃ := Finset.card_pos.mpr ⟨_,hne⟩
  unfold joinBin
  rw [Finset.card_insert_of_notMem (h.not_mem_join he hf)]
  omega

theorem PartitionOn.join_loss (h : PartitionOn allowed B) (he : (l,x) ∈ B) (hf : (x,r) ∈ B)
    (X : Fin n → ℝ) :
    totalLoss X (joinBin B l x r) - totalLoss X B = sampleGain X l x r := by
  have hne : (x,r) ∈ B.erase (l,x) := by
    refine Finset.mem_erase.mpr ⟨?_,hf⟩
    intro e
    have := (h.proper _ he).2.1
    simp only [Prod.mk.injEq] at e
    simp only at this
    linarith [e.1]
  unfold totalLoss joinBin sampleGain
  rw [Finset.sum_insert (h.not_mem_join he hf), ← Finset.add_sum_erase B _ he,
    ← Finset.add_sum_erase _ _ hne]
  ring

/-- No merger lowers the loss of a minimizer. -/
theorem NearFit.join_gain (h : NearFit X allowed B 0) (he : (l,x) ∈ B) (hf : (x,r) ∈ B) :
    0 ≤ sampleGain X l x r := by
  rw [← h.valid.join_loss he hf X]
  linarith [h.bound _ (h.valid.join he hf)]

theorem PartitionOn.join_occupied (h : PartitionOn allowed B) (he : (l,x) ∈ B) (hf : (x,r) ∈ B)
    (X : Fin n → ℝ) : occupied X (joinBin B l x r) ≤ occupied X B := by
  let p := fun e : ℝ × ℝ => 0 < sampleMass X e.1 e.2
  have hlx := (h.proper _ he).2.1.le
  have hxr := (h.proper _ hf).2.1.le
  simp only at hlx hxr
  have hsplit := sampleMass_split X hlx hxr
  have hn (a b : ℝ) : 0 ≤ sampleMass X a b := by unfold sampleMass; positivity
  let c : ℝ × ℝ := if p (l,x) then (l,x) else (x,r)
  have hc : c ∈ B := by unfold c; split <;> assumption
  have hc' : c ∉ (B.erase (l,x)).erase (x,r) := by unfold c; split <;> simp
  have hpc : p (l,r) → p c := by
    intro hp
    unfold c
    split
    · assumption
    · next hh =>
      have h0 : sampleMass X l x = 0 := le_antisymm (le_of_not_gt hh) (hn _ _)
      change 0 < sampleMass X x r
      change 0 < sampleMass X l r at hp
      linarith
  unfold occupied
  apply Finset.card_le_card_of_injOn (fun e => if e = (l,r) then c else e)
  · intro e hm
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hm
    simp only
    split
    · next heq => subst heq; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hc,hpc hp⟩)
    · next hne =>
      have hm' := (Finset.mem_insert.mp hm).resolve_left hne
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm'),hp⟩)
  · intro e hm g hg heq
    have hm' := Finset.mem_insert.mp (Finset.mem_filter.mp hm).1
    have hg' := Finset.mem_insert.mp (Finset.mem_filter.mp hg).1
    simp only at heq
    split_ifs at heq with h₁ h₂ h₂
    · rw [h₁,h₂]
    · exact (hc' (heq ▸ hg'.resolve_left h₂)).elim
    · exact (hc' (heq ▸ hm'.resolve_left h₁)).elim
    · exact heq

/-- A minimizer with the least occupied count and no two adjacent bins of
zero merging gain. -/
theorem gridMin_strict (X : Fin n → ℝ) (hG : 0 < G) :
    ∃ B, GridMinimizer X G B ∧ gridMinCount G X = (occupied X B:ℝ) ∧
      ∀ l x r, (l,x) ∈ B → (x,r) ∈ B → 0 < sampleGain X l x r := by
  let S := (gridPartitions G).filter fun B => GridMinimizer X G B ∧ gridMinCount G X = (occupied X B:ℝ)
  have hS : S.Nonempty := by
    obtain ⟨C,_,hC,_,he,_⟩ := gridCounts_attained X hG
    exact ⟨C,Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr hC.valid,hC,he⟩⟩
  obtain ⟨B,hB,hmin⟩ := Finset.exists_min_image S Finset.card hS
  obtain ⟨_,hB,hocc⟩ := Finset.mem_filter.mp hB
  refine ⟨B,hB,hocc,fun l x r he hf => ?_⟩
  refine lt_of_le_of_ne (hB.join_gain he hf) fun h0 => ?_
  have hloss := hB.valid.join_loss he hf X
  have hJ : GridMinimizer X G (joinBin B l x r) :=
    ⟨hB.valid.join he hf,fun C hC => by linarith [hB.bound C hC]⟩
  have hle := hB.valid.join_occupied he hf X
  have hge := hJ.gridCounts.1
  rw [hocc] at hge
  have hge' : occupied X B ≤ occupied X (joinBin B l x r) := by exact_mod_cast hge
  have := hmin _ (Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr hJ.valid,hJ,by
    rw [hocc]; exact_mod_cast le_antisymm hge' hle⟩)
  have hcard := hB.valid.join_card he hf
  omega

end OracleCount
