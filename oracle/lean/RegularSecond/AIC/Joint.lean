module
public import RegularSecond.AIC.Experiment

/-! # Joint conditional second-order theorem for regular histograms
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

open LogScore

variable {f f' : ℝ → ℝ} {S L : Contrast} {R G : ℕ → ℝ} {σ : ℝ}

def logRisk (f : ℝ → ℝ) (n : ℕ) :=
  ⨅ m : {m : ℕ // 0 < m}, ∫ X, kl f m X ∂sampleLaw f n

def logGain (f : ℝ → ℝ) (n : ℕ) :=
  logRisk f n - ∫ X, ⨅ m : {m : ℕ // 0 < m}, kl f m X ∂sampleLaw f n

def meanLoss (f : ℝ → ℝ) (L : Contrast) (p : ∀ n, (Fin n → ℝ) → ℕ) (n : ℕ) :=
  ∫ X, L (p n X) X ∂sampleLaw f n

def CostLaw (f : ℝ → ℝ) (S L : Contrast) (R G : ℕ → ℝ) (c : ℝ) :=
  ∀ p : ∀ n, (Fin n → ℝ) → ℕ,
    (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, Wins S X (p n X)) →
    (∀ᶠ n in atTop, AEStronglyMeasurable (fun X => L (p n X) X) (sampleLaw f n)) →
    (∀ᶠ n in atTop, Integrable (fun X => L (p n X) X) (sampleLaw f n) ∧
      R n < meanLoss f L p n) ∧
    Tendsto (fun n => (meanLoss f L p n - R n) / G n) atTop (𝓝 c) ∧
    Tendsto (fun n => meanLoss f L p n / (R n - G n)) atTop (𝓝 1)

def Separated (R G : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < G n ∧ G n < ε * (R n - G n)

theorem cost_law (hf : UnitH1 f f') (hs : 1 ≤ σ) (hg : Separated R G)
    (hb : TiltBound f S L R G σ) : CostLaw f S L R G (1/σ) := by
  intro p hw hm
  have pos := hg 1 one_pos
  have hσ : 0 < σ := by linarith
  obtain ⟨i,t⟩ := secant_cost hf.isProbability_sample hs (pos.mono fun _ h => h.1) hb p hw hm
  change Tendsto (fun n => (meanLoss f L p n - R n) / G n) atTop (𝓝 (1/σ)) at t
  refine ⟨?_,t,?_⟩
  · filter_upwards [i,pos,t.eventually_const_lt (by positivity : (0:ℝ) < 1/σ)]
      with n hi g h
    exact ⟨hi, sub_pos.mp ((div_pos_iff_of_pos_right g.1).mp h)⟩
  have z : Tendsto (fun n => G n / (R n - G n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hg ε he,pos] with n h a
    have h' : 0 < R n - G n := by linarith [a.1,a.2]
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos h.1 h')]
    exact (div_lt_iff₀ h').mpr h.2
  have u := ((t.add_const 1).mul z).add_const 1
  rw [mul_zero, zero_add] at u
  refine u.congr' ?_
  filter_upwards [pos] with n h
  have a := h.1.ne'
  have b : R n - G n ≠ 0 := by linarith [h.1,h.2]
  field_simp
  ring

theorem squared_separated (hf : UnitDensity f f') : Separated (unitRisk f) (unitGain f) := by
  intro ε he
  have t := (hindsight_unit f f' hf).2
  filter_upwards [t.eventually_const_lt zero_lt_one, t.eventually_lt_const (by norm_num : (1:ℝ)<2),
    unitScale_pos hf.toUnitH1, unitRisk_near hf one_pos,
    scale_small hf.toUnitH1 (show 0 < ε/(3+3*ε) by positivity)]
    with n lo hi s r h
  have l := (div_pos_iff_of_pos_right s).mp lo
  have u := (div_lt_iff₀ s).mp hi
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 3+3*ε)] at h
  exact ⟨l,by nlinarith [(abs_le.mp r).1]⟩

def deviation (f f' : ℝ → ℝ) := √(1 + 3*slopeRatio f f')

def squareTilt (f f' : ℝ → ℝ) (S : Contrast) :=
  TiltBound f S (fun {n} => @lossAt n f) (unitRisk f) (unitGain f) (deviation f f')

def logTilt (f : ℝ → ℝ) (S : Contrast) :=
  TiltBound f S (fun {n} => @kl n f) (logRisk f) (logGain f) 2

def squareCost (f f' : ℝ → ℝ) (S : Contrast) :=
  CostLaw f S (fun {n} => @lossAt n f) (unitRisk f) (unitGain f) (1/deviation f f')

def logCost (f : ℝ → ℝ) (S : Contrast) :=
  CostLaw f S (fun {n} => @kl n f) (logRisk f) (logGain f) (1/2)

theorem joint (hf : UnitDensity f f')
    (hg : Separated (logRisk f) (logGain f))
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 2 / (n-1:ℝ) ≤ ε * logGain f n)
    (ha : logTilt f (@classical)) (hp : logTilt f (fun {n} => @ideal n f false))
    (hc : squareTilt f f' (@lscv)) (he : squareTilt f f' (fun {n} => @exactScore n f)) :
    logCost f (@classical) ∧ (∀ b, logCost f (fun {n} => @ideal n f b)) ∧
    squareCost f f' (@lscv) ∧ squareCost f f' (fun {n} => @exactScore n f) := by
  have hs : 1 ≤ deviation f f' := by
    unfold deviation
    exact one_le_sqrt.mpr (by linarith [slopeRatio_nonneg hf.toUnitH1])
  have h := hf.toUnitH1
  refine ⟨cost_law h (by norm_num : (1:ℝ) ≤ 2) hg ha, ?_,
    cost_law h hs (squared_separated hf) hc, cost_law h hs (squared_separated hf) he⟩
  intro b
  apply cost_law h (by norm_num : (1:ℝ) ≤ 2) hg
  cases b
  · exact hp
  · apply TiltBound.change h.isProbability_sample hp
    intro ε hε
    filter_upwards [hd ε hε, eventually_gt_atTop 1] with n e hn
    exact (ideal_difference h hn).mono fun X hx m hm => (hx m hm).trans e

theorem line_cost (f g : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, f x = 1/2+x)
    (hg : ∀ x ∈ Set.Icc (0:ℝ) 1, g x = 1) :
    1/√(1+3*slopeRatio f g) = √13/7 := by
  have a : (∫ x in (0:ℝ)..1, g x ^ 2 * f x) = 1 := by
    calc
      _ = ∫ x in (0:ℝ)..1, 1/2+x := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        simp [hg x hx, hf x hx]
      _ = 1 := by
        rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
        norm_num [integral_id]
  have b : slopeEnergy g = 1 := by
    calc
      _ = ∫ _ in (0:ℝ)..1, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        simp [hg x hx]
      _ = 1 := by norm_num
  have c : (∫ x in (0:ℝ)..1, f x ^ 2) = 13/12 := by
    calc
      _ = ∫ x in (0:ℝ)..1, 1/4+x+x^2 := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        simp only [hf x hx]
        ring
      _ = 13/12 := by
        rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
        norm_num [integral_id, integral_pow]
  rw [slopeRatio,a,b,c]
  have h : √(1+3*(1/(1*(13/12)))) = 7/√13 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).mpr
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [h]
  field_simp

end OracleCount.RegularSecond.AIC
