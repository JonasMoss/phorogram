module
public import GridCounts.StableVisitContents
import Mathlib.Tactic

/-! # Composition of exchanges on disjoint groups

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The first exchange leaves every center fixed. On each group the two
exchanges therefore cancel exactly when both masks select the group.
-/

open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem VisitScheme.swap_masks {ι : Type*} {k : ℕ} (S : VisitScheme k)
    {U : ι → Set (Fin k)} (hd : Pairwise (fun l r => Disjoint (U l) (U r)))
    (f g : ι → Bool) (D : ℝ) (v : Fin k → ℝ) :
    (S.restrict (visitMask U g)).swap D ((S.restrict (visitMask U f)).swap D v) =
      (S.restrict (visitMask U (fun i => xor (f i) (g i)))).swap D v := by
  apply (visitHeights_bijective k).1
  funext i
  obtain ⟨hl,hr⟩ := S.fixed_centers (visitMask U f) D v
  have hh := congrFun (congrArg visitHeights ((S.restrict (visitMask U f)).involutive D v)) i
  rw [S.restrict_heights] at hh
  rw [S.restrict_heights,S.restrict_heights (visitMask U (fun i => xor (f i) (g i)))]
  simp only [visitExchange,hl,hr,Set.mem_inter_iff] at hh ⊢
  by_cases hi : ∃ a, i ∈ U a
  · obtain ⟨a,ha⟩ := hi
    simp only [visitMask_mem hd _ ha] at hh ⊢
    cases hf : f a <;> cases g a <;> simp [hf] at hh ⊢
    · exact hh
    · rw [hh]
    · rw [S.restrict_heights]
      simp [visitExchange,visitMask_mem hd _ ha,hf]
    · exact hh
  have hn (h : ι → Bool) : i ∉ visitMask U h := fun ⟨a,ha,_⟩ => hi ⟨a,ha⟩
  simp [hn,S.restrict_heights,visitExchange]

end OracleCount.GridCone
