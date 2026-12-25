module

public import TameBins.ProfileLlnMain
public import TameBins.ProfileRhoSmall
public import TameBins.ProfileLawsMain
public import TameBins.ProfileAssemblyMain
public import TameBins.ProfileExample

/-!
# The contents law for index below 3/2

The written proof is `oracle/notes/contents-proof.md`.
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Profile

/-- **The profile.** There are functions `ρ k`, one family for all densities, such that a place where
`n t f(t)` is `lam` has `ρ k lam` bins with `k` observations per observation. -/
theorem profile_goal : ProfileGoal := profile_of error_law_goal many_goal

/-- **The contents law for index below 3/2.** The shares of the bins with `k = 1, 2, ...` observations
in all best histograms converge to a law that depends on the index only. The laws start with the
sparse law and move continuously. -/
theorem low_contents_law : LowContentsLaw := low_of profile_goal laws_goal

/-- There is exactly one such family of laws on `[1, 3/2)`. -/
theorem low_laws : ∃ π, IsLowLaw π ∧
    ∀ π', IsLowLaw π' → ∀ p ∈ Ico (1 : ℝ) (3 / 2), ∀ k, 1 ≤ k → π' p k = π p k :=
  low_law_exists_unique low_contents_law

/-- **The same for tame densities**: definable in an o-minimal structure with `exp`. -/
theorem tame_low_law.{u, v} (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (hL : OMinimal L)
    (he : DefinableFun L Real.exp) : ∃ π, IsLowLaw π ∧ (∀ k, 1 ≤ k → π 1 k = sparse k) ∧
      (∀ k, 1 ≤ k → ContinuousOn (fun p => π p k) (Ico 1 (3 / 2))) ∧
      ∀ f D, DefinableFun L f → Density f → IsDomain f D → index f < 3 / 2 → ∀ ε : ℝ, 0 < ε →
        Likely f D fun _ c => ∑' k, |share c (k + 1) - π (index f).toReal (k + 1)| ≤ ε := by
  obtain ⟨π, h1, h2, h3, h4⟩ := low_contents_law
  exact ⟨π, ⟨h1, h4⟩, h2, h3, fun f D hf hd hD hi =>
    h4 f D (tame_shape L hL f hf hd) (tame_logShape L hL he f hf hd) hD hi⟩

end TameBins.Profile
