module

public import SampleMenu.Rule
public import MenuLower.Main
public import MeshExcess.Order

/-! # A menu computed from the sample has the best order

`sample_menu_order`: with about l n^(1/3) knots computed from the sample and a uniform share
l^(-1/2), the histogram of `MenuRule` has an excess of order l^(-1/2) over free knots. By
`menu_lower` no menu of this length that is fixed before the sample is drawn has a smaller order,
even if it is chosen with full knowledge of f. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral ScoreWeight

/-- **One sample is enough.** The rules B l are computed from the sample alone, for every l > 1.
For every density f in H¹[0,1] that is not uniform, large l and all large n, the risk of B l times
n^(2/3) is at most the constant of free knots plus (K J^(3/2) + ε)/√l. Here J is the integral of
f^(1/3)|f'|^(2/3). For every set M of at most l n^(1/3) allowed knots that does not depend on the
sample, the best histogram with knots in M has excess at least (c J^(3/2) - ε)/√l. The constants c
and K do not depend on f. -/
theorem sample_menu_order : ∃ c K : ℝ, 0 < c ∧ ∃ B : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Bins,
    (∃ s, ∀ l, 1 < l → MenuRule s l (1/√l) (B l)) ∧
    ∀ f : ℝ → ℝ, H1Density f → (¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => histLoss f X (B l n X)) (sampleLaw f n) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B l n X) ∂sampleLaw f n ≤
        freeConst f + (K * (scoreJ f)^(3/2:ℝ) + ε)/√l ∧
      ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 → (M.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
        freeConst f + (c * (scoreJ f)^(3/2:ℝ) - ε)/√l ≤
          (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n := by
  classical
  obtain ⟨c, hc, hlow⟩ := MenuLower.menu_lower
  obtain ⟨_, K, -, hup⟩ := MeshExcess.menu_order
  obtain ⟨s, hs⟩ := exists_menuRule
  have hη {l : ℝ} (hl : 1 < l) : 0 < 1/√l ∧ 1/√l < 1 := by
    have h1 : 1 < √l := Real.lt_sqrt_of_sq_lt (by linarith)
    exact ⟨by positivity, (div_lt_one (by linarith)).2 h1⟩
  let B (l : ℝ) : ∀ n : ℕ, (Fin n → ℝ) → Bins :=
    if hl : 1 < l then (hs l (1/√l) (hη hl).1 (hη hl).2).choose else fun _ _ => ∅
  have hB (l : ℝ) (hl : 1 < l) : MenuRule s l (1/√l) (B l) := by
    simp only [B, hl, dite_true]
    exact (hs l (1/√l) (hη hl).1 (hη hl).2).choose_spec
  refine ⟨c, K, hc, B, ⟨s, hB⟩, fun f h hne ε hε => ?_⟩
  filter_upwards [hlow f h ε hε, hup f h hne (ε/2) (by positivity), eventually_gt_atTop 1]
    with l h1 h2 hl
  have hr : 0 < √l := Real.sqrt_pos.2 (by linarith)
  obtain ⟨h3, h4⟩ := menuRule_risk h hne (by linarith) (hη hl).1 (hη hl).2 (hB l hl)
  have h5 : placedConst f (deriv f) (fun x => (1-1/√l) * scoreDens f x + 1/√l) l <
      freeConst f + (K * (scoreJ f)^(3/2:ℝ) + ε)/√l := by
    refine h2.2.trans_lt ?_
    gcongr
    linarith
  filter_upwards [h1, h3, h4.eventually_le_const h5] with n h6 h7 h8
  exact ⟨h7, h8, h6⟩

end OracleCount.SampleMenu
