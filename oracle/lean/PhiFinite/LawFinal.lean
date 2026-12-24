module

public import PhiFinite.SumsMain
public import PhiFinite.LawMenu

/-! # The limit on fine meshes and long menus, without hypotheses

`local_law` and `kinks_agree` give the limit of √r (φ(r) - C). The limit is `lawC` and it is
positive. The four theorems on long menus of allowed knots follow, with this constant. `lawC_eq_zeta`
(ConstZeta) is a formula for it. Its numerical value is not known. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open GeneralPilot SharpRisk GridGeneral ScoreWeight SampleMenu
variable {f : ℝ → ℝ}

theorem lawC_pos : 0 < lawC := (lawC_law local_law kinks_agree).1

/-- **The limit law for fine meshes.** φ(r) is the least cost per unit length with r equally
spaced allowed knots per unit, C the least cost with free knots. -/
theorem phi_limit : Tendsto (fun r : ℝ => √r * (GridGeneral.phi r - sharpC)) atTop (𝓝 lawC) :=
  (lawC_law local_law kinks_agree).2

/-- No density of allowed knots beats the excess c J^(3/2)/√l. -/
theorem menu_score_lower (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ l : ℝ in atTop, ∀ ρ, Alloc ρ →
      ENNReal.ofReal (freeConst f + (lawC * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
        placeRisk f (deriv f) ρ l :=
  score_lower_of local_law kinks_agree h hne hε

/-- The score weight with a uniform share attains the bound. -/
theorem menu_score_attains (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    (∀ l, 1 < l → Placement (scoreMix f l) (1/√l)) ∧
    Tendsto (fun l : ℝ => √l * (placedConst f (deriv f) (scoreMix f l) l - freeConst f)) atTop
      (𝓝 (lawC * (scoreJ f)^(3/2:ℝ))) :=
  score_attains_of local_law kinks_agree h hne

/-- Every other fixed density is strictly worse. -/
theorem menu_score_unique (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) {ρ : ℝ → ℝ}
    (hρ : Alloc ρ) (hd : ¬ ρ =ᵐ[unitVol] scoreDens f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ l : ℝ in atTop,
      ENNReal.ofReal (freeConst f + (lawC * (scoreJ f)^(3/2:ℝ) + ε)/√l) ≤
        placeRisk f (deriv f) ρ l :=
  score_unique_of local_law kinks_agree h hne hρ hd

/-- The rule computed from the sample has the best constant. See `sample_menu_sharp`. -/
theorem menu_sample_sharp
    {s : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Fin (GeneralPilot.top n + 1)}
    {B : ℝ → ∀ n : ℕ, (Fin n → ℝ) → Bins} (hB : ∀ l, 1 < l → MenuRule (s l) l (1/√l) (B l))
    (h : H1Density f) (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    ∃ R : ℝ → ℝ,
      (∀ l, 1 < l → (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B l n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B l n X) ∂sampleLaw f n) atTop
          (𝓝 (R l))) ∧
      Tendsto (fun l : ℝ => √l * (R l - freeConst f)) atTop (𝓝 (lawC * (scoreJ f)^(3/2:ℝ))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℝ in atTop, ∀ ρ, Alloc ρ →
        ENNReal.ofReal (freeConst f + (lawC * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
          placeRisk f (deriv f) ρ l ∧
        ENNReal.ofReal (R l - ε/√l) ≤ placeRisk f (deriv f) ρ l :=
  sample_menu_sharp_of local_law kinks_agree hB h hne

end OracleCount.PhiFinite
