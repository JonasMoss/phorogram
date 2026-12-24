module

public import Intrinsic.Menu
import Mathlib.Tactic

/-! Impose a total bin budget after selecting the mandatory cuts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic

def restrictBins (S : Finset Bins) (K : ℕ) (R : Bins) : Finset Bins :=
  let T := S.filter (fun B => B.card ≤ K)
  if T.Nonempty then T else {R}

theorem restrictBins_keep {S : Finset Bins} {K : ℕ} {B : Bins} (R : Bins)
    (hb : B ∈ S) (hk : B.card ≤ K) : B ∈ restrictBins S K R := by
  have h : B ∈ S.filter (fun C => C.card ≤ K) := Finset.mem_filter.mpr ⟨hb,hk⟩
  have hn : (S.filter (fun C => C.card ≤ K)).Nonempty := ⟨B,h⟩
  simp only [restrictBins, hn, ↓reduceIte]
  exact h

theorem restrictBins_valid {S : Finset Bins} {K : ℕ} {R D : Bins}
    (hs : ∀ B ∈ S, B ⊆ D ∧ FreePartition B)
    (hr : R ⊆ D ∧ FreePartition R ∧ R.card ≤ K) :
    (restrictBins S K R).Nonempty ∧
    (∀ B ∈ restrictBins S K R, B ⊆ D ∧ FreePartition B ∧ B.card ≤ K) ∧
    ((restrictBins S K R).card ≤ 1 ∨ ∀ B ∈ restrictBins S K R, B ∈ S) := by
  unfold restrictBins
  dsimp only
  split
  · rename_i hn
    refine ⟨hn,fun B hb => ?_,Or.inr fun _ hb => (Finset.mem_filter.mp hb).1⟩
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    exact ⟨(hs B h1).1,(hs B h1).2,h2⟩
  · simp [hr]

theorem Reads.restrict {n : ℕ} {D : Bins} {S : (Fin n → ℝ) → Finset Bins}
    (hs : Reads D S) (K : ℕ) (R : Bins) : Reads D (fun X => restrictBins (S X) K R) := by
  intro X Y he
  exact congrArg (fun s => restrictBins s K R) (hs X Y he)

end OracleCount.Intrinsic
