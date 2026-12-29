module
public import GridCounts.StableEraseSite
public import GridCounts.StableSiteMeas
import Mathlib.Tactic

/-! # Measuring strip contacts and failed removals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The contact test is a finite test on optimal edge sets. It and
the selection test after a shift ignore a constant added to all
heights, so they can be read from the increment vector.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r z H d c : ℝ} {W V : ℝ → ℝ}

private theorem stripNearSite_move (he : ∀ a ∈ S ∩ Icc l r, V a = W a + c)
    (h : stripNearSite S l r z H W) : stripNearSite S l r z H V := by
  refine ⟨h.1,?_⟩
  intro x j hx hb
  have hi : ∀ a ∈ S ∩ Icc l r, W a = V a + (-c) := by
    intro a ha
    rw [he _ ha]; ring
  obtain ⟨i,hij,hl,hr,hc⟩ := h.2 hx (hx.best_height_shift hi hb)
  have hz : z ∈ S ∩ Icc l r := ⟨h.1.1,Ioo_subset_Icc_self h.1.2⟩
  have hh : V z - splitChord V z (x i) (x (i+1)) =
      W z - splitChord W z (x i) (x (i+1)) := by
    rw [splitChord,splitChord,he z hz,he _ (hx.site hij.le),he _ (hx.site hij)]
    ring
  exact ⟨i,hij,hl,hr,by rwa [hh]⟩

theorem stripNearSite_congr (he : ∀ a ∈ S ∩ Icc l r, V a = W a + c) :
    stripNearSite S l r z H W ↔ stripNearSite S l r z H V := by
  refine ⟨stripNearSite_move he,stripNearSite_move (c := -c) ?_⟩
  intro a ha
  rw [he _ ha]; ring

def eraseFail (S : Set ℝ) (l r z H d : ℝ) (W : ℝ → ℝ) :=
  stripNearSite S l r z H W ∧ splitUsed S l r z (raiseSite z d W)

theorem eraseFail_congr (he : ∀ a ∈ S ∩ Icc l r, V a = W a + c) :
    eraseFail S l r z H d W ↔ eraseFail S l r z H d V := by
  refine and_congr (stripNearSite_congr he) (splitUsed_congr (c:=c) ?_)
  intro a ha
  unfold raiseSite
  rw [he _ ha]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ → ℝ}

theorem measurableSet_stripNearSite (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => X ω a)) (z H : ℝ) :
    MeasurableSet {ω | stripNearSite S l r z H (X ω)} := by
  by_cases hp : z ∈ S ∩ Ioo l r
  · have hwp := hw z ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
    let Q := fun ω (E : Finset (ℝ × ℝ)) => ∃ e : E, e.val.1 < z ∧ z < e.val.2 ∧
      |X ω z - splitChord (X ω) z e.val.1 e.val.2| ≤ H
    have hq (E) (hE : E ∈ edgeFamily S l r (fun _ _ => True)) :
        MeasurableSet {ω | Q ω E} := by
      obtain ⟨x,j,hx,_,rfl⟩ := hE
      unfold Q
      rw [ofPred_exists]
      apply MeasurableSet.iUnion
      rintro ⟨e,he⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      have hij := (Finset.mem_Ico.mp hi).2
      have hm : Measurable (fun ω => |X ω z - splitChord (X ω) z (x i) (x (i+1))|) := by
        have h₁ := hw _ (hx.site hij.le)
        have h₂ := hw _ (hx.site hij)
        unfold splitChord
        fun_prop
      exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (measurableSet_le hm measurable_const))
    have h := measurable_optimal_edges hs hw (fun _ _ => True) hq
    refine h.congr ?_
    ext ω
    simp only [mem_ofPred_eq,stripNearSite,hp,true_and]
    constructor
    · intro ha x j hx hb
      obtain ⟨⟨e,he⟩,hband⟩ := ha hx trivial hb
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact ⟨i,(Finset.mem_Ico.mp hi).2,hband⟩
    · intro ha x j hx _ hb
      obtain ⟨i,hi,hband⟩ := ha hx hb
      exact ⟨⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨Nat.zero_le _,hi⟩,rfl⟩⟩,hband⟩
  · simp [stripNearSite,hp]

theorem measurableSet_eraseFail (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => X ω a)) (z H d : ℝ) :
    MeasurableSet {ω | eraseFail S l r z H d (X ω)} :=
  (measurableSet_stripNearSite hs hw z H).inter
    (measurableSet_splitUsed (W:=fun ω => raiseSite z d (X ω)) hs
      (fun a ha => (hw a ha).add_const _) z)

end OracleCount.GridCone
