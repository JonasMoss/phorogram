module

public import PhiFinite.LawMain
public import SampleMenu.Sharp

/-! # Long menus of knots, from the two propositions

The theorems `score_lower`, `score_attains`, `score_unique` of `ScoreWeight` and
`sample_menu_sharp` of `SampleMenu` assume `PhiLaw c` with c > 0. Here `LocalLaw` and `KinksAgree`
take the place of this hypothesis. The constant is `lawC`, the limit of √r (φ(r) - C), and it is
the same in all four theorems. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open GeneralPilot SharpRisk GridGeneral ScoreWeight SampleMenu
variable {f : ℝ → ℝ}

/-- The limit of √r (φ(r) - C). It exists by `lawC_law`. -/
def lawC : ℝ := limUnder atTop fun r : ℝ => √r * (GridGeneral.phi r - sharpC)

theorem lawC_law (h4 : LocalLaw) (h5 : KinksAgree) : 0 < lawC ∧ PhiLaw lawC := by
  obtain ⟨c, hc, h⟩ := phi_law_of h4 h5
  have e : lawC = c := Tendsto.limUnder_eq h
  rw [e]; exact ⟨hc, h⟩

/-- No density of allowed knots beats the excess c J^(3/2)/√l. -/
theorem score_lower_of (h4 : LocalLaw) (h5 : KinksAgree) (h : H1Density f)
    (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ ρ, Alloc ρ →
      ENNReal.ofReal (freeConst f + (lawC * (scoreJ f)^(3/2:ℝ) - ε)/√l) ≤
        placeRisk f (deriv f) ρ l :=
  score_lower h hne (lawC_law h4 h5).1 (lawC_law h4 h5).2 hε

/-- The score weight with a uniform share attains the bound. -/
theorem score_attains_of (h4 : LocalLaw) (h5 : KinksAgree) (h : H1Density f)
    (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) :
    (∀ l, 1 < l → Placement (scoreMix f l) (1/√l)) ∧
    Tendsto (fun l : ℝ => √l * (placedConst f (deriv f) (scoreMix f l) l - freeConst f)) atTop
      (𝓝 (lawC * (scoreJ f)^(3/2:ℝ))) :=
  score_attains h hne (lawC_law h4 h5).2

/-- Every other fixed density is strictly worse. -/
theorem score_unique_of (h4 : LocalLaw) (h5 : KinksAgree) (h : H1Density f)
    (hne : ¬ ∀ x ∈ Icc (0:ℝ) 1, f x = 1) {ρ : ℝ → ℝ} (hρ : Alloc ρ)
    (hd : ¬ ρ =ᵐ[unitVol] scoreDens f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ l : ℝ in atTop,
      ENNReal.ofReal (freeConst f + (lawC * (scoreJ f)^(3/2:ℝ) + ε)/√l) ≤
        placeRisk f (deriv f) ρ l :=
  score_unique h hne (lawC_law h4 h5).1 (lawC_law h4 h5).2 hρ hd

/-- The rule computed from the sample has the best constant. See `sample_menu_sharp`. -/
theorem sample_menu_sharp_of (h4 : LocalLaw) (h5 : KinksAgree)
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
  sample_menu_sharp hB (lawC_law h4 h5).1 (lawC_law h4 h5).2 h hne

end OracleCount.PhiFinite
