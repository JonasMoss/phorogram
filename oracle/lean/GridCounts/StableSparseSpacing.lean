module
public import GridCounts.StableSparseRise
public import GridCounts.StableOrderLimit
import Mathlib.Tactic

/-! # Counting close returns on ordered runs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Label a retained knot by its rank modulo P+1. Equal labels must be far apart in the original path. The count uses the original path length, including all knots removed by pruning.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem sparse_spacing {I : Finset ℕ} {g : ℕ → ℕ} {n M P : ℕ}
    (hg : ∀ e ∈ I, g e + M ≤ n)
    (hs : ∀ e ∈ I, ∀ f ∈ I, e+1+P ≤ f → g e+M ≤ g f) :
    I.card * M ≤ n * (P+1) := by
  rw [← card_range M,← card_product,← card_range n,← card_range (P+1),← card_product]
  refine card_le_card_of_injOn (fun a => (g a.1+a.2,a.1 % (P+1))) ?_ ?_
  · rintro ⟨e,i⟩ ha
    obtain ⟨he,hi⟩ := mem_product.mp ha
    exact mem_product.mpr ⟨mem_range.mpr (Nat.add_lt_add_left (mem_range.mp hi) _
      |>.trans_le (hg e he)),mem_range.mpr (Nat.mod_lt _ (by omega))⟩
  rintro ⟨e,i⟩ ha ⟨f,k⟩ hb h
  obtain ⟨he,hi⟩ := mem_product.mp ha
  obtain ⟨hf,hk⟩ := mem_product.mp hb
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp hk
  change (g e+i,e%(P+1)) = (g f+k,f%(P+1)) at h
  have ha : g e+i = g f+k := congrArg Prod.fst h
  have hm : Nat.ModEq (P+1) e f := congrArg Prod.snd h
  rcases lt_trichotomy e f with h'|rfl|h'
  · have hh := hs e he f hf (by have := hm.add_le_of_lt h'; omega)
    omega
  · have : i = k := by omega
    exact Prod.ext rfl this
  · have hh := hs f hf e he (by have := hm.symm.add_le_of_lt h'; omega)
    omega

variable {S : Set ℝ} {l r : ℝ} {y z : ℕ → ℝ} {g : ℕ → ℕ} {m n : ℕ}

theorem Route.sparse_index (hy : Route S l r y m) (hz : Route S l r z n)
    (hsub : ∀ i ≤ m, y i ∈ z '' Set.Iic n) :
    ∃ g : ℕ → ℕ, (∀ i ≤ m, g i ≤ n ∧ z (g i) = y i) ∧
      StrictMonoOn g (Set.Iic m) ∧ g m = n ∧
      ∀ e f : ℕ, e ≤ f → f ≤ m → f-e ≤ g f-g e := by
  choose! g hg he using hsub
  have hmono : StrictMonoOn g (Set.Iic m) := by
    intro e h₁ f h₂ h
    apply (hz.mono.lt_iff_lt (hg e h₁) (hg f h₂)).mp
    rw [he e h₁,he f h₂]
    exact hy.mono h₁ h₂ h
  refine ⟨g,fun i hi => ⟨hg _ hi,he _ hi⟩,hmono,
    hz.mono.injOn (hg m le_rfl) (le_refl n) (by rw [he m le_rfl,hz.right,hy.right]),?_⟩
  intro e f hef hf
  induction f with
  | zero => omega
  | succ f ih =>
    rcases hef.eq_or_lt with h|h
    · omega
    have h₁ := ih (by omega) (by omega)
    have h₂ := hmono (show f ≤ m by omega) hf (Nat.lt_succ_self f)
    have h₃ := hmono.monotoneOn (show e ≤ m by omega) (show f ≤ m by omega) (by omega : e ≤ f)
    omega

end OracleCount.GridCone
