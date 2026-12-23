module

public import SampleMenu.Main

/-! # The menu computed from the sample has the best constant

The hypothesis `PhiLaw c` says √r (φ(r) - C) → c. Here φ(r) is the cost of a mesh with r knots per
unit and C that of free knots. It is proved in `PhiFinite/LawFinal.lean`. With it the rule computed
from the sample is as good for long menus as the best density of allowed knots for f, including the
constant of the excess. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral ScoreWeight

/-- **The rule from the sample has the best constant.** Let B l be computed from the sample as in
`MenuRule`, with about l n^(1/3) knots and a uniform share l^(-1/2). Let f be a density in H¹[0,1]
that is not uniform, J = ∫ f^(1/3)|f'|^(2/3), and assume `PhiLaw c` with c > 0. Then the scaled risk
of B l has a limit R l for every l > 1, and

1. √l (R l - freeConst f) tends to c J^(3/2),
2. no density ρ of allowed knots, which may depend on f and l, has excess below
   (c J^(3/2) - ε)/√l for large l,
3. so R l is at most ε/√l above the limit constant of any such ρ.

In 2 and 3 the bound on l depends on f and ε, not on ρ. The limit constant of ρ is `placeRisk`. If ρ
is bounded below, it is the limit of the scaled risk (`placed_critical_risk`). -/
theorem sample_menu_sharp {s : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)}
    {B : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Bins} (hB : ∀ l, 1 < l → MenuRule (s l) l (1/√l) (B l))
    {c : ℝ} (hc : 0 < c) (hφ : PhiLaw c) {f : ℝ → ℝ} (h : H1Density f)
    (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    ∃ R : ℝ → ℝ,
      (∀ l, 1 < l → (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B l n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B l n X) ∂sampleLaw f n) atTop
          (𝓝 (R l))) ∧
      Tendsto (fun l : ℝ => √l * (R l - freeConst f)) atTop (𝓝 (c * (scoreJ f)^(3/2:ℝ))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℝ in atTop, ∀ ρ, Alloc ρ →
        ENNReal.ofReal (freeConst f + (c * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
          placeRisk f (deriv f) ρ l ∧
        ENNReal.ofReal (R l - ε/√l) ≤ placeRisk f (deriv f) ρ l := by
  have hlim := (score_attains h hne hφ).2
  refine ⟨fun l => placedConst f (deriv f) (scoreMix f l) l, fun l hl => ?_, hlim, fun ε hε => ?_⟩
  · have h1 : 1 < √l := Real.lt_sqrt_of_sq_lt (by linarith)
    exact menuRule_risk h hne (by linarith) (by positivity) ((div_lt_one (by linarith)).2 h1)
      (hB l hl)
  · filter_upwards [score_lower h hne hc hφ hε, score_lower h hne hc hφ (half_pos hε),
      hlim.eventually_le_const (lt_add_of_pos_right _ (half_pos hε)), eventually_gt_atTop 0]
      with l h1 h2 h3 hl ρ hρ
    refine ⟨h1 ρ hρ, le_trans (ENNReal.ofReal_le_ofReal ?_) (h2 ρ hρ)⟩
    have hs := Real.sqrt_pos.2 hl
    have h4 := (le_div_iff₀' hs).2 h3
    have h5 : (c * (scoreJ f)^(3/2:ℝ) + ε/2)/√l =
        (c * (scoreJ f)^(3/2:ℝ) - ε/2)/√l + ε/√l := by ring
    linarith

/-- The rules of `sample_menu_order` satisfy this, so one family of rules serves all densities. -/
theorem exists_sharp_menu : ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1))
    (B : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Bins), (∀ l, 1 < l → MenuRule s l (1/√l) (B l)) ∧
    ∀ c : ℝ, 0 < c → PhiLaw c → ∀ f : ℝ → ℝ, H1Density f → (¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) →
      ∃ R : ℝ → ℝ, (∀ l, 1 < l → Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
          ∫ X, histLoss f X (B l n X) ∂sampleLaw f n) atTop (𝓝 (R l))) ∧
        Tendsto (fun l : ℝ => √l * (R l - freeConst f)) atTop (𝓝 (c * (scoreJ f)^(3/2:ℝ))) := by
  obtain ⟨_, _, -, B, ⟨s, hB⟩, -⟩ := sample_menu_order
  refine ⟨s, B, hB, fun c hc hφ f h hne => ?_⟩
  obtain ⟨R, h1, h2, -⟩ := sample_menu_sharp (s := fun _ => s) hB hc hφ h hne
  exact ⟨R, fun l hl => (h1 l hl).2, h2⟩

end OracleCount.SampleMenu
