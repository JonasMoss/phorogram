import CountCurve.Regret

/-! # Bounds in the scale n w, when n w³ stays bounded

With s = n w and Y = s Z + 1, the loss of the choice and all gaps of fits with at least δ/w bins
are at most a constant times Y, and Y has a bounded second moment. -/

open MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {n : ℕ} {w τ C a Λ : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ} {K : (Fin n → ℝ) → Numbers w}

/-- The rows considered: n w³ ≤ Λ and n w τ ≤ 1. -/
structure Scale (n : ℕ) (w τ Λ : ℝ) : Prop where
  pos : 0 < w
  le : w ≤ 1/2
  one : 1 ≤ n*w
  tol : 0 ≤ τ
  small : n*w*τ ≤ 1
  bound : n*w*w^2 ≤ Λ

def env (w : ℝ) (Z : (Fin n → ℝ) → ℝ) (X : Fin n → ℝ) : ℝ := n*w*Z X + 1

variable (H : Control f n w C a R Z) (h : H1Density f) (hC : 0 < C) (ha : 0 < a)
  (hs : Scale n w τ Λ)

include H h hC hs in
theorem env_moments : Integrable (env w Z) (sampleLaw f n) ∧
    Integrable (fun X => env w Z X ^ 2) (sampleLaw f n) ∧
    ∫ X, env w Z X ∂sampleLaw f n ≤ 2*C+2 ∧ ∫ X, env w Z X ^ 2 ∂sampleLaw f n ≤ 2*C+2 := by
  have := sampleLaw_prob h n
  have hs0 : 0 < n*w := zero_lt_one.trans_le hs.one
  have hZ := H.Z_int h
  have i1 : Integrable (env w Z) (sampleLaw f n) := (hZ.const_mul _).add (integrable_const 1)
  have i2 : Integrable (fun X => 2*(n*w)^2*Z X^2 + 2) (sampleLaw f n) :=
    (H.int.const_mul _).add (integrable_const 2)
  have hle : ∀ X, env w Z X ^ 2 ≤ 2*(n*w)^2*Z X^2 + 2 := fun X => by
    unfold env; nlinarith [sq_nonneg (n*w*Z X - 1)]
  have i3 : Integrable (fun X => env w Z X ^ 2) (sampleLaw f n) :=
    i2.mono' (i1.aestronglyMeasurable.pow 2) (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle X)
  have e2 : ∫ X, env w Z X ^ 2 ∂sampleLaw f n ≤ 2*C+2 := by
    refine (integral_mono i3 i2 hle).trans ?_
    rw [integral_add (H.int.const_mul _) (integrable_const 2), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have := mul_le_mul_of_nonneg_left H.mean (show 0 ≤ 2*(n*w)^2 by positivity)
    have e : 2*(n*w)^2*(C/(n*w)^2) = 2*C := by
      have hne := hs0.ne'
      generalize (n:ℝ)*w = s at hne ⊢
      field_simp
    linarith
  refine ⟨i1, i3, (integral_mono i1 i3 fun X => ?_).trans e2, e2⟩
  have : 1 ≤ env w Z X := by
    unfold env; linarith [mul_nonneg hs0.le (H.nonneg X)]
  nlinarith

theorem env_ge (H : Control f n w C a R Z) (hs : Scale n w τ Λ) (X : Fin n → ℝ) :
    1 ≤ env w Z X := by
  unfold env; linarith [mul_nonneg (zero_le_one.trans hs.one) (H.nonneg X)]

variable (hc : Fits w τ c)
include H h hC hs hc

/-- All gaps of fits with at least δ/w bins. -/
theorem dev_env {δ : ℝ} (hδ : 0 < δ) (hΛ : 0 ≤ Λ) : ∀ᵐ X ∂sampleLaw f n, ∀ k : Numbers w,
    δ ≤ k*w → n*w*|dev f R c k X| ≤ (3*C + C*Λ/δ^2 + Λ)*env w Z X := by
  filter_upwards [H.dev_le h hs.pos hC hc one_pos, H.loss_le h hs.pos hC hc] with X h1 h2 k hk
  have hs0 : 0 < n*w := zero_lt_one.trans_le hs.one
  have hw := hs.pos
  have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
  have z := H.nonneg X
  have h3 : n*w*(1/((k:ℕ):ℝ)^2) ≤ Λ/δ^2 := by
    have h4 : 1/((k:ℕ):ℝ)^2 ≤ w^2/δ^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc δ^2 ≤ (k*w)^2 := pow_le_pow_left₀ hδ.le hk 2
        _ = _ := by ring
    calc _ ≤ n*w*(w^2/δ^2) := by gcongr
      _ = n*w*w^2/δ^2 := by ring
      _ ≤ _ := by gcongr; exact hs.bound
  have h5 : n*w*listLoss f c k X ≤ C*(1 + n*w*Z X + Λ/δ^2) := by
    calc _ ≤ n*w*(C*(τ + Z X + 1/((k:ℕ):ℝ)^2)) := mul_le_mul_of_nonneg_left (h2 k) hs0.le
      _ = C*(n*w*τ + n*w*Z X + n*w*(1/((k:ℕ):ℝ)^2)) := by ring
      _ ≤ _ := by gcongr; exact hs.small
  have h6 : n*w*|dev f R c k X| ≤ C*(n*w*Z X) + (n*w*listLoss f c k X + n*w*w^2) := by
    calc _ ≤ n*w*(C/1*Z X + 1*(listLoss f c k X + w^2)) := mul_le_mul_of_nonneg_left (h1 k) hs0.le
      _ = _ := by ring
  have hb := hs.bound
  have hv : 0 ≤ n*w*Z X := by positivity
  have hq : 0 ≤ C*Λ/δ^2 := by positivity
  have e : C*(1 + n*w*Z X + Λ/δ^2) = C + C*(n*w*Z X) + C*Λ/δ^2 := by ring
  rw [e] at h5
  unfold env
  nlinarith [mul_nonneg hq hv, mul_nonneg hΛ hv, mul_nonneg hC.le hv]

include ha in
/-- The loss of the choice. -/
theorem loss_env (hK : PerfectChoice f c K) (hΛ : 0 ≤ Λ) : ∃ B, 0 < B ∧ B =
      (let e := 1/(4*(1+C/a)); 2*(4*C/e + 8*C + 4*(C/e+e*C)*(2*C+2) + 4*e*C + 8*e*Λ + 8*C*Λ + 1)) ∧
    ∀ᵐ X ∂sampleLaw f n, n*w*listLoss f c (K X) X ≤ B*env w Z X := by
  set e := 1/(4*(1+C/a)) with he
  have he0 : 0 < e := by positivity
  refine ⟨_, ?_, rfl, ?_⟩
  · dsimp only; positivity
  have hw := hs.pos
  have hs0 : 0 < n*w := zero_lt_one.trans_le hs.one
  have hθ : 2*e*(1+C/a) = 1/2 := by rw [he]; field_simp; norm_num
  let k : Numbers w := ⟨⌊1/w⌋₊, Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ hw]; linarith [hs.le]), by
    have := Nat.floor_le (show 0 ≤ 1/w by positivity)
    rwa [le_div_iff₀ hw] at this⟩
  have hk : 1/w - 1 < ((k:ℕ):ℝ) := by
    have := Nat.lt_floor_add_one (1/w)
    change 1/w - 1 < ((⌊1/w⌋₊:ℕ):ℝ); linarith
  have hk2 : 1/((k:ℕ):ℝ)^2 ≤ 4*w^2 := by
    have h2w : 2 ≤ 1/w := by rw [le_div_iff₀ hw]; linarith [hs.le]
    have h1 : 1/w/2 ≤ ((k:ℕ):ℝ) := by linarith
    calc _ ≤ 1/(1/w/2)^2 := by gcongr
      _ = _ := by field_simp; norm_num
  filter_upwards [H.choice_le h hw hC ha hc hK he0, H.loss_le h hw hC hc] with X h1 h2
  have h3 := (hindsight_le (f := f) (c := c) X k).trans (h2 k)
  have hE : n*w*(∫ Y, Z Y ∂sampleLaw f n) ≤ 2*C+2 := by
    have := sampleLaw_prob h n
    obtain ⟨-, -, h4, -⟩ := env_moments H h hC hs
    unfold env at h4
    rw [integral_add ((H.Z_int h).const_mul _) (integrable_const 1), integral_const_mul] at h4
    simp only [integral_const, probReal_univ, one_smul] at h4
    linarith
  rw [hθ] at h1
  have h5 : n*w*hindsight f c X ≤ C*(1 + n*w*Z X + 4*Λ) := by
    calc _ ≤ n*w*(C*(τ + Z X + 4*w^2)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hs0.le
          gcongr
      _ = C*(n*w*τ + n*w*Z X + 4*(n*w*w^2)) := by ring
      _ ≤ _ := by gcongr; exacts [hs.small, hs.bound]
  have hv : 0 ≤ n*w*Z X := mul_nonneg hs0.le (H.nonneg X)
  have h6 := mul_le_mul_of_nonneg_left h1 hs0.le
  have e1 : (C/e+e*C)*(n*w*(∫ Y, Z Y ∂sampleLaw f n)) ≤ (C/e+e*C)*(2*C+2) := by gcongr
  have e2 : e*C*(n*w*τ) ≤ e*C*1 := by gcongr; exact hs.small
  have e3 : e*(n*w*w^2) ≤ e*Λ := by gcongr; exact hs.bound
  have h7 : n*w*listLoss f c (K X) X ≤ 2*(3/2*(C*(1 + n*w*Z X + 4*Λ)) + 4*C/e*(n*w*Z X) +
      4*((C/e+e*C)*(2*C+2)) + 4*(e*C*1) + 8*(e*Λ)) := by nlinarith
  refine h7.trans ?_
  have p1 : 0 ≤ 4*(C/e+e*C)*(2*C+2) + 4*e*C + 8*e*Λ + 8*C*Λ + 1 := by positivity
  have p2 : 0 ≤ 4*C/e := by positivity
  unfold env
  dsimp only
  nlinarith [mul_nonneg p1 hv, mul_nonneg hC.le hv]

end OracleCount.CountCurve
