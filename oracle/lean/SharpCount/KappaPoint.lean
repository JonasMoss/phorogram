module

public import SharpCount.KappaOpt
public import SharpRisk.Constant

/-! # The mean gain for a fixed slope and density

Lemma 14 of the note gives the gain per unit of length for slope one and density one, at two small
tilts. Scaling (Lemma 15) gives it for every slope and density. Since the gain decreases in the
tilt, the bound holds for all smaller tilts, with the same mesh and the same length. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {ω : ℝ → ℝ} {m : ℕ} {a a₁ b δ η θ : ℝ}

/-- The statement of Lemma 14: ω a is the tube density of the model at width a. -/
def IsTubeDensity (ω : ℝ → ℝ) : Prop := ∀ a : ℝ, 0 < a → 0 ≤ ω a ∧ ω a ≤ 1/a ∧
  ∀ ϑ : ℝ, 0 < ϑ → ∃ η L δ₀ : ℝ, 0 < η ∧ 0 < L ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ →
      |(tiltRisk a 1 1 δ η m - modelRisk 1 1 δ m) / η - ω a * (m*δ)| ≤ ϑ * (m*δ) ∧
      |(modelRisk 1 1 δ m - tiltRisk a 1 1 δ (-η) m) / η - ω a * (m*δ)| ≤ ϑ * (m*δ)

/-- The statement of Lemma 15. -/
def TiltScale : Prop := ∀ a a₁ b t : ℝ, 0 < b → 0 < t → b*t^3 = a₁^2 → 0 < a₁ →
  ∀ (δ η : ℝ) (m : ℕ), tiltRisk a a₁ b δ η m =
    b * tiltRisk (a * (t^2/a₁)) 1 1 (t*δ) (η * (t/a₁)) m

/-- Tube mass per unit of length at slope a₁ and density b. -/
def tubeRate (ω : ℝ → ℝ) (a a₁ b : ℝ) : ℝ := (b*a₁)^(1/3:ℝ) * ω (a * (a₁/b^2)^(1/3:ℝ))

theorem cube_eq {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (h : x^3 = y) : y^(1/3:ℝ) = x := by
  rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem tubeRate_nonneg (hω : IsTubeDensity ω) (ha : 0 < a) (ha₁ : 0 ≤ a₁) (hb : 0 < b) :
    0 ≤ tubeRate ω a a₁ b := by
  unfold tubeRate
  rcases ha₁.eq_or_lt with rfl | h
  · rw [mul_zero, Real.zero_rpow (by norm_num), zero_mul]
  · exact mul_nonneg (by positivity) (hω _ (by positivity)).1

theorem tubeRate_zero (ω : ℝ → ℝ) (a b : ℝ) : tubeRate ω a 0 b = 0 := by
  rw [tubeRate, mul_zero, Real.zero_rpow (by norm_num), zero_mul]

/-- The rate is at most the density over the width. -/
theorem tubeRate_le (hω : IsTubeDensity ω) (ha : 0 < a) (ha₁ : 0 ≤ a₁) (hb : 0 < b) :
    tubeRate ω a a₁ b ≤ b/a := by
  rcases ha₁.eq_or_lt with rfl | h
  · rw [tubeRate_zero]; positivity
  · have hp : 0 < (a₁/b^2)^(1/3:ℝ) := by positivity
    have e : (b*a₁)^(1/3:ℝ) = b * (a₁/b^2)^(1/3:ℝ) := by
      refine cube_eq (by positivity) (by positivity) ?_
      rw [mul_pow, ← Real.rpow_natCast ((a₁/b^2)^(1/3:ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
      field_simp
    calc tubeRate ω a a₁ b ≤ (b*a₁)^(1/3:ℝ) * (1/(a * (a₁/b^2)^(1/3:ℝ))) :=
          mul_le_mul_of_nonneg_left (hω _ (by positivity)).2.1 (by positivity)
      _ = _ := by rw [e]; field_simp

/-- **The gain for one slope and density.** One mesh and one length serve all small tilts. -/
theorem rate_point (hω : IsTubeDensity ω) (hs : TiltScale) (ha : 0 < a) (ha₁ : 0 < a₁)
    (hb : 0 < b) {ϑ : ℝ} (hϑ : 0 < ϑ) : ∃ η L δ₀ : ℝ, 0 < η ∧ 0 < L ∧ 0 < δ₀ ∧
      ∀ (δ : ℝ) (m : ℕ), 0 < δ → δ ≤ δ₀ → L ≤ m*δ → ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ η →
        |gainRisk a a₁ b δ θ m - tubeRate ω a a₁ b * (m*δ)| ≤ ϑ * (m*δ) := by
  set t := (a₁^2/b)^(1/3:ℝ) with ht
  have ht0 : 0 < t := by positivity
  have ht3 : t^3 = a₁^2/b := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hbt : b*t^3 = a₁^2 := by rw [ht3]; field_simp
  have e1 : (b*a₁)^(1/3:ℝ) = b*t^2/a₁ := by
    refine cube_eq (by positivity) (by positivity) ?_
    calc (b*t^2/a₁)^3 = b*(b*t^3)^2/a₁^3 := by ring
      _ = _ := by rw [hbt]; field_simp
  have e2 : (a₁/b^2)^(1/3:ℝ) = t^2/a₁ := by
    refine cube_eq (by positivity) (by positivity) ?_
    calc (t^2/a₁)^3 = (b*t^3)^2/(b^2*a₁^3) := by field_simp
      _ = _ := by rw [hbt]; field_simp
  have hR : tubeRate ω a a₁ b = b*t^2/a₁ * ω (a * (t^2/a₁)) := by rw [tubeRate, e1, e2]
  obtain ⟨-, -, h⟩ := hω (a * (t^2/a₁)) (by positivity)
  obtain ⟨η, L, δ₀, hη, hL, hδ₀, h⟩ := h (ϑ*a₁/(b*t^2)) (by positivity)
  have key (δ : ℝ) (m : ℕ) (hδ : 0 < δ) (h1 : δ ≤ δ₀/t) (h2 : L/t ≤ m*δ) :
      |gainRisk a a₁ b δ (η*(a₁/t)) m - tubeRate ω a a₁ b * (m*δ)| ≤ ϑ * (m*δ) ∧
      |gainRisk a a₁ b δ (-(η*(a₁/t))) m - tubeRate ω a a₁ b * (m*δ)| ≤ ϑ * (m*δ) := by
    rw [le_div_iff₀ ht0] at h1
    rw [div_le_iff₀ ht0] at h2
    obtain ⟨h3, h4⟩ := h (t*δ) m (by positivity) (by linarith) (by linarith)
    have hsc (θ : ℝ) (e : ℝ) (he : θ = e * (a₁/t)) (he0 : e ≠ 0) :
        gainRisk a a₁ b δ θ m - tubeRate ω a a₁ b * (m*δ) = b*t/a₁ *
          ((tiltRisk (a * (t^2/a₁)) 1 1 (t*δ) e m - modelRisk 1 1 (t*δ) m)/e -
            ω (a * (t^2/a₁)) * (m*(t*δ))) := by
      rw [gainRisk, hs a a₁ b t hb ht0 hbt ha₁, modelRisk_scale hb.le hbt, hR,
        show θ*(t/a₁) = e by rw [he]; field_simp, he]
      field_simp
    have hfin (x : ℝ) (hx : |x| ≤ ϑ*a₁/(b*t^2) * (m*(t*δ))) : |b*t/a₁*x| ≤ ϑ*(m*δ) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ b*t/a₁*(ϑ*a₁/(b*t^2) * (m*(t*δ))) := by gcongr
        _ = _ := by field_simp
    constructor
    · rw [hsc _ η rfl hη.ne']; exact hfin _ h3
    · rw [hsc _ (-η) (by ring) (neg_ne_zero.mpr hη.ne')]
      refine hfin _ ?_
      rw [div_neg, ← neg_div, neg_sub]; exact h4
  refine ⟨η*(a₁/t), L/t, δ₀/t, by positivity, by positivity, by positivity,
    fun δ m hδ h1 h2 θ hθ hθη => ?_⟩
  obtain ⟨h3, h4⟩ := key δ m hδ h1 h2
  obtain ⟨h5, h6⟩ := abs_le.mp hθη
  have hpos : 0 < η*(a₁/t) := by positivity
  have h7 := gainRisk_anti (a := a) (m := m) ha hb.le hδ.le hθ hpos.ne' h6 a₁
  have h8 := gainRisk_anti (a := a) (m := m) ha hb.le hδ.le (neg_ne_zero.mpr hpos.ne') hθ h5 a₁
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h4.2]

end OracleCount.SharpCount
