module

public import Count.Fit
public import Count.FreeCounts
public import Count.TwoCost

/-! Failure of attainment with two observations and half-open bins.
Only the occupied intervals contribute to the loss above its fixed offset. -/

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {X : Fin 2 → ℝ} {B : Bins} {allowed : ℝ → Prop} {e f : ℝ × ℝ}

private def offset : ℝ := ∫ z in (0:ℝ)..1, density z ^ 2

private theorem two_reduce (h : PartitionOn allowed B) (he : e ∈ B) (hf : f ∈ B)
    (hx : X 0 ∈ Ico e.1 e.2) (hy : X 1 ∈ Ico f.1 f.2) :
    (e = f ∧ totalLoss X B = offset + edge 1 e.1 e.2) ∨
    (e ≠ f ∧ occupied X B = 2 ∧
      totalLoss X B = offset + (edge (1/2) e.1 e.2 + edge (1/2) f.1 f.2)) := by
  have hmass (g : ℝ × ℝ) (hg : g ∈ B) :
      sampleMass X g.1 g.2 =
        ((if g = e then (1:ℝ) else 0) + (if g = f then 1 else 0)) / 2 := by
    have hu (a : ℝ × ℝ) (ha : a ∈ B) (x : ℝ) (hxa : x ∈ Ico a.1 a.2) :
        (g.1 ≤ x ∧ x < g.2) ↔ g = a :=
      ⟨fun h' => Classical.byContradiction fun hne => disjoint_left.mp (h.disjoint hg ha hne) h' hxa,
        fun h' => h'.symm ▸ hxa⟩
    simp only [sampleMass, Fin.sum_univ_two, hu e he _ hx, hu f hf _ hy, Nat.cast_ofNat]
  have hp : ({e,f} : Bins) ⊆ B := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> assumption
  have hocc : (B.filter fun g => 0 < sampleMass X g.1 g.2) = {e,f} := by
    ext g
    by_cases hg : g ∈ B
    · rw [Finset.mem_filter, hmass g hg]
      simp only [hg, true_and, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> norm_num <;> grind
    · exact iff_of_false (fun h' => hg (Finset.mem_filter.mp h').1) (fun h' => hg (hp h'))
  let E := fun g : ℝ × ℝ => edge (sampleMass X g.1 g.2) g.1 g.2
  have hl : totalLoss X B = offset + ∑ g ∈ ({e,f} : Bins), E g := by
    have hs : ∑ g ∈ ({e,f} : Bins), E g = ∑ g ∈ B, E g := by
      refine Finset.sum_subset hp ?_
      intro g hg hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [E, hmass g hg, hnot.1, hnot.2, edge]
    rw [hs, offset, (h.integrate X (fun _ z => density z ^ 2)
      (by intro; unfold density; fun_prop)).2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [sampleLoss, binLoss_expand (h.proper _ hg).2.1]
    unfold E edge
    ring
  by_cases hef : e = f
  · subst f
    left
    refine ⟨rfl, ?_⟩
    simpa [E, hmass e he, show ((1:ℝ)+1)/2 = 1 by norm_num] using hl
  right
  refine ⟨hef, by simp [occupied, hocc, hef], ?_⟩
  simpa [hef, Ne.symm hef, E, hmass e he, hmass f hf] using hl

private theorem unrestricted_unit : PartitionOn (fun _ => True) {(0,1)} := by
  constructor <;> simp

private theorem unit_cost (hx : 700/1000 < X 0) (hxy : X 0 < X 1) (hy : X 1 < 705/1000) :
    totalLoss X {(0,1)} = offset + -1 := by
  have h₀ : X 0 ∈ Ico (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h₁ : X 1 ∈ Ico (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h := two_reduce (X := X) unrestricted_unit (Finset.mem_singleton_self (0,1))
    (Finset.mem_singleton_self (0,1)) h₀ h₁
  have hh := (h.resolve_right fun he => he.1 rfl).2
  rw [hh]
  norm_num [edge]

private theorem two_split {t : ℝ} (hx : 700/1000 < X 0) (hy : X 1 < 705/1000)
    (hl : X 0 < t) (hr : t ≤ X 1) :
    ∃ B, PartitionOn (fun _ => True) B ∧ occupied X B = 2 ∧
      totalLoss X B = offset + (edge (1/2) 0 t + edge (1/2) t 1) := by
  have ht : 0 < t := by linarith
  have ht' : t < 1 := by linarith
  have hp := unrestricted_unit.split (Finset.mem_singleton_self (0,1)) ht ht' trivial
  have he : ((0,t) : ℝ × ℝ) ≠ (t,1) := fun h => ht.ne (congrArg Prod.fst h)
  have h := two_reduce (X := X) (e := (0,t)) (f := (t,1)) hp (by simp [splitBin])
    (by simp [splitBin]) ⟨by change 0 ≤ X 0; linarith,hl⟩ ⟨hr,by change X 1 < 1; linarith⟩
  exact ⟨_,hp,(h.resolve_left fun h' => he h'.1).2⟩

theorem two_unit_le (hx : 700/1000 < X 0) (hxy : X 0 < X 1) (hy : X 1 < 705/1000)
    (h : PartitionOn allowed B) (hc : occupied X B ≠ 2) :
    totalLoss X {(0,1)} ≤ totalLoss X B := by
  obtain ⟨e,he,h₀⟩ := h.covers (X 0) ⟨by linarith, by linarith⟩
  obtain ⟨f,hf,h₁⟩ := h.covers (X 1) ⟨by linarith, by linarith⟩
  have hcost := ((two_reduce (X := X) h he hf h₀ h₁).resolve_right fun h' => hc h'.2.1).2
  obtain ⟨hl,hlr,hr⟩ := h.proper _ he
  rw [unit_cost hx hxy hy, hcost]
  exact add_le_add_right (edge_one hl hlr hr) _

theorem two_better (hx : 700/1000 < X 0) (hxy : X 0 < X 1) (hy : X 1 < 705/1000) :
    ∃ B, PartitionOn (fun _ => True) B ∧ occupied X B = 2 ∧
      totalLoss X B < totalLoss X {(0,1)} := by
  obtain ⟨B,hB,hc,hl⟩ := two_split hx hy hxy le_rfl
  refine ⟨B,hB,hc,?_⟩
  rw [hl, unit_cost hx hxy hy]
  exact add_lt_add_right (edge_better (hx.trans hxy) hy) _

private theorem two_strict (hx : 700/1000 < X 0) (hxy : X 0 < X 1) (hy : X 1 < 705/1000)
    (h : FreePartition B) :
    offset + (edge (1/2) 0 (X 0) + edge (1/2) (X 0) 1) < totalLoss X B := by
  obtain ⟨e,he,h₀⟩ := h.covers (X 0) ⟨by linarith, by linarith⟩
  obtain ⟨f,hf,h₁⟩ := h.covers (X 1) ⟨by linarith, by linarith⟩
  obtain ⟨hl,hlr,hr⟩ := h.proper _ he
  obtain ⟨_,hts,hs⟩ := h.proper _ hf
  rcases two_reduce (X := X) h he hf h₀ h₁ with ⟨_,hloss⟩ | ⟨hne,_,hloss⟩
  · rw [hloss]
    exact add_lt_add_right ((edge_better hx (hxy.trans hy)).trans_le (edge_one hl hlr hr)) _
  have hrt : e.2 ≤ f.1 :=
    ((h.sep _ he _ hf).resolve_left hne).resolve_right
      (fun h' => hxy.not_ge (h₁.2.le.trans (h'.trans h₀.1)))
  have ht := h₁.1.trans_lt hy
  rw [hloss]
  exact add_lt_add_right
    ((edge_inc hx (h₀.2.trans_le hrt) ht).trans_le (edge_two hl hlr hrt hts hs ht)) _

/-- Moving the separating knot toward the first observation from the
right realizes the infimum in the limit. -/
theorem two_freeLoss (hx : 700/1000 < X 0) (hxy : X 0 < X 1) (hy : X 1 < 705/1000) :
    freeLoss X = (∫ z in (0:ℝ)..1, density z ^ 2) +
      (edge (1/2) 0 (X 0) + edge (1/2) (X 0) 1) := by
  let g := fun t => offset + (edge (1/2) 0 t + edge (1/2) t 1)
  change freeLoss X = g (X 0)
  apply le_antisymm
  · have hg : ContinuousAt g (X 0) := by
      unfold g edge
      fun_prop (disch := linarith)
    apply ge_of_tendsto (hg.continuousWithinAt (s := Ioi (X 0))).tendsto
    filter_upwards [Ioo_mem_nhdsGT hxy] with t ht
    obtain ⟨C,hC,_,hc⟩ := two_split hx hy ht.1 ht.2.le
    exact (freeLoss_le X hC).trans_eq hc
  · by_contra! h
    obtain ⟨C,hC,hlt⟩ := freeLoss_lt_iff.mp h
    exact hlt.not_ge (two_strict hx hxy hy hC).le

/-- The first observation cannot itself be a separating knot. -/
theorem two_nonattain (hx : 700/1000 < X 0) (hxy : X 0 < X 1) (hy : X 1 < 705/1000) :
    ¬ ∃ B, NearFit X (fun _ => True) B 0 := by
  rintro ⟨B,h⟩
  have hu := (nearFit_free_iff.mp h).2
  rw [two_freeLoss hx hxy hy, add_zero] at hu
  exact (two_strict hx hxy hy h.valid).not_ge hu

end OracleCount
