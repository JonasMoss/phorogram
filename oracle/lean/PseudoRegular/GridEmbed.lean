module

public import PseudoRegular.GridRuns
public import PseudoRegular.Chains
import Mathlib.Tactic

/-! Realize grid widths on the unit interval, preserving equal-width joins. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk

def gridBins (m i : ℕ) : List ℕ → Bins
  | [] => ∅
  | w :: ws => insert ((i:ℝ)/m,((i+w:ℕ):ℝ)/m) (gridBins m (i+w) ws)

private theorem gridBins_spec (c : ℝ × ℝ → ℝ) {m : ℕ} (hm : 0 < m)
    (i : ℕ) (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    let B := gridBins m i ws
    let stop := ((i+ws.sum:ℕ):ℝ)/m
    (∀ e ∈ B, (i:ℝ)/m ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ stop) ∧
    (∀ e ∈ B, ∀ f ∈ B, e = f ∨ e.2 ≤ f.1 ∨ f.2 ≤ e.1) ∧
    (∀ t ∈ Ico ((i:ℝ)/m) stop, ∃ e ∈ B, t ∈ Ico e.1 e.2) ∧
    (∑ e ∈ B, c e) = gridCost (fun i j => c ((i:ℝ)/m,(j:ℝ)/m)) i ws ∧
    runs B ≤ gridRuns ws := by
  induction ws generalizing i with
  | nil => simp [gridBins,gridCost,gridRuns]
  | cons w ws ih =>
    have hp := hw w List.mem_cons_self
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih (i+w) (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    let e : ℝ × ℝ := ((i:ℝ)/m,((i+w:ℕ):ℝ)/m)
    let B := gridBins m (i+w) ws
    have hlt : e.1 < e.2 := by
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_add_of_pos_right hp)) (by positivity)
    have hne : e ∉ B := fun h => hlt.not_ge (h1 _ h).1
    simp only [gridBins,List.sum_cons,← Nat.add_assoc]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact ⟨le_rfl,hlt,div_le_div_of_nonneg_right (Nat.cast_le.mpr
          (Nat.le_add_right _ _)) (by positivity)⟩
      · exact ⟨hlt.le.trans (h1 f hf).1,(h1 f hf).2⟩
    · intro f hf g hg
      rcases Finset.mem_insert.mp hf with rfl | hf <;>
        rcases Finset.mem_insert.mp hg with rfl | hg
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (h1 g hg).1)
      · exact Or.inr (Or.inr (h1 f hf).1)
      · exact h2 f hf g hg
    · intro t ht
      by_cases h : t < e.2
      · exact ⟨e,Finset.mem_insert_self _ _,ht.1,h⟩
      obtain ⟨f,hf,hg⟩ := h3 t ⟨le_of_not_gt h,ht.2⟩
      exact ⟨f,Finset.mem_insert_of_mem hf,hg⟩
    · rw [Finset.sum_insert hne,h4,gridCost]
    · change runs (insert e B) ≤ _
      rw [gridRuns]
      split_ifs with h
      · have hws : ∃ ys, ws = w :: ys := by
          cases ws with
          | nil => simp at h
          | cons x xs => exact ⟨xs,by rw [show x = w from Option.some.inj h]⟩
        obtain ⟨ys,hys⟩ := hws
        let f : ℝ × ℝ := (((i+w:ℕ):ℝ)/m,((i+w+w:ℕ):ℝ)/m)
        have hf : f ∈ B := by unfold B; rw [hys,gridBins]; exact Finset.mem_insert_self _ _
        have hprev : prev f = e := by
          unfold prev f e
          simp only [Prod.mk.injEq,Nat.cast_add]
          exact ⟨by ring,trivial⟩
        have hj := runs_join (show Disjoint {e} B from Finset.disjoint_singleton_left.mpr hne)
        have hc : 0 < ((runStarts B).filter fun z => prev z ∈ ({e} : Bins)).card :=
          Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨mem_runStarts.mpr
            ⟨hf,by rwa [hprev]⟩,Finset.mem_singleton.mpr hprev⟩⟩
        have hu : runs {e} ≤ 1 := (runs_le_card _).trans (Finset.card_singleton _).le
        rw [Finset.singleton_union] at hj
        change runs B ≤ gridRuns ws at h5
        omega
      · exact (runs_insert_le B e).trans (Nat.succ_le_succ h5)

theorem grid_embed (c : ℝ × ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) {m : ℕ} (hm : 0 < m) :
    ∃ B, FreePartition B ∧ (∑ e ∈ B, c e) + s * runs B ≤
      opt (fun i j => runEdge (fun i j => c ((i:ℝ)/m,(j:ℝ)/m)) i j + s) m := by
  obtain ⟨ws,hw,ht,ho⟩ := opt_run_eq (fun i j => c ((i:ℝ)/m,(j:ℝ)/m)) hs m
  obtain ⟨h1,h2,h3,h4,h5⟩ := gridBins_spec c hm 0 ws hw
  simp only [ht,Nat.zero_add,Nat.cast_zero,zero_div,div_self (show (m:ℝ) ≠ 0 by positivity)] at h1 h3
  refine ⟨_,⟨h1,fun _ _ => ⟨trivial,trivial⟩,h2,h3⟩,?_⟩
  rw [ho,gridObjective,h4]
  gcongr

end OracleCount.PseudoRegular
