module

public import TautString.HistRisk

/-! # The risk of the taut string histogram

`taut_string_risk`: for an H¹ density f on [0,1] that is piecewise monotone, and a radius ε_n of
larger order than n^{-2/3} and at most of order n^{-1/2}, n^{2/3} times the mean integrated squared
error of the taut string histogram tends to G ∫ (f|f'|)^{2/3}, with G = `tautG`. The slope of the
string has the same limit. `taut_string_rule` gives one measurable rule for all densities. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {ε lo hi : ℕ → ℝ}

/-- For large n there are measurable functions of the sample and x that equal the slope and the
histogram of every string, for every sample without ties in (0,1). The radius r n X may depend on
the sample. -/
theorem exists_rule_of {r : (n : ℕ) → (Fin n → ℝ) → ℝ} (hr : ∀ n, Measurable (r n))
    (hr' : ∀ᶠ n : ℕ in atTop, ∀ X, 1/(n:ℝ) ≤ 2*r n X) : ∃ S H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ,
    (∀ n, Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) ∧
    (∀ n, Measurable (fun p : (Fin n → ℝ) × ℝ => H n p.1 p.2)) ∧
    ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Good X → (∃ B v, IsString X (r n X) B v) ∧
      ∀ B v, IsString X (r n X) B v → stepFn B v = S n X ∧ tautHist X B v = H n X := by
  classical
  have h (n : ℕ) : ∃ s H : (Fin n → ℝ) → ℝ → ℝ, Measurable (fun p : (Fin n → ℝ) × ℝ => s p.1 p.2) ∧
      Measurable (fun p : (Fin n → ℝ) × ℝ => H p.1 p.2) ∧ (0 < n → (∀ X, 1/(n:ℝ) ≤ 2*r n X) →
        ∀ X, Good X → ∀ B v, IsString X (r n X) B v →
          (∀ x, stepFn B v x = s X x) ∧ ∀ x, tautHist X B v x = H X x) := by
    by_cases hn : 0 < n ∧ ∀ X, 1/(n:ℝ) ≤ 2*r n X
    · obtain ⟨s, H, h1, h2, h3⟩ := measurable_rule hn.1 (hr n) hn.2
      exact ⟨s, H, h1, h2, fun _ _ => h3⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, measurable_const, measurable_const,
        fun h1 h2 => absurd ⟨h1, h2⟩ hn⟩
  choose S H h1 h2 h3 using h
  refine ⟨S, H, h1, h2, ?_⟩
  filter_upwards [hr', eventually_gt_atTop 0] with n e hn X hX
  exact ⟨string_exists' hn hX.1 hX.2 (e X), fun B v h => ⟨funext (h3 n hn e X hX B v h).1,
    funext (h3 n hn e X hX B v h).2⟩⟩

theorem Radius.enough (hε : Radius ε) : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ 2*ε n := by
  obtain ⟨c, -, -, hεn⟩ := hε.basic
  filter_upwards [hεn] with n ⟨e1, e2, _⟩
  have : 2/(n:ℝ) = 2*(1/n) := by ring
  linarith

theorem exists_rule (hε : Radius ε) : ∃ S H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ,
    (∀ n, Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) ∧
    (∀ n, Measurable (fun p : (Fin n → ℝ) × ℝ => H n p.1 p.2)) ∧
    ∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Good X → (∃ B v, IsString X (ε n) B v) ∧
      ∀ B v, IsString X (ε n) B v → stepFn B v = S n X ∧ tautHist X B v = H n X :=
  exists_rule_of (r := fun n _ => ε n) (fun _ => measurable_const) (hε.enough.mono fun _ h _ => h)

/-- The integrated squared error of T. -/
def lossOf (f : ℝ → ℝ) (T : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (T x - f x)^2

theorem lossOf_eq (f T : ℝ → ℝ) : lossOf f T = ∫ x, (T x - ext f x)^2 ∂unitVol := by
  rw [lossOf, unitVol, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    simp only [ext_eq (Ioc_subset_Icc_self hx)]

theorem cube_sq (n : ℕ) : cube n^2 = (n:ℝ)^(2/3:ℝ) := by
  rw [cube, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

/-- The risk of a rule that equals the slope or the histogram. -/
theorem loss_risk (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi)
    {S H T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hS : HistOf f lo hi S H) (hT : T = S ∨ T = H)
    {U : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hU : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, U n X = T n X) :
    (∀ᶠ n in atTop, Integrable (fun X => lossOf f (U n X)) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lossOf f (U n X) ∂sampleLaw f n) atTop
      (𝓝 (tautG * roughness f)) := by
  have := hf.prob
  obtain ⟨h1, h2⟩ := rule_risk hf hp hl hr hS T hT
  have e : ∀ᶠ n in atTop, (fun X => lossOf f (U n X)) =ᵐ[sampleLaw f n]
      fun X => ∫ x, (T n X x - ext f x)^2 ∂unitVol := by
    filter_upwards [hU] with n h
    filter_upwards [h] with X hX
    rw [hX, lossOf_eq]
  refine ⟨?_, h2.congr' ?_⟩
  · filter_upwards [h1, e] with n h3 h4 using h3.integral_prod_left.congr h4.symm
  · filter_upwards [h1, e] with n h3 h4
    rw [integral_congr_ae h4, ← cube_sq, integral_prod _ h3]

/-- **The risk of the taut string histogram.** Let B n X and v n X be a string of radius ε n for
almost every sample when n is large. Then the losses of the histogram and of the slope are integrable
for large n, and n^{2/3} times each risk tends to `tautG` ∫ (f|f'|)^{2/3}. -/
theorem taut_string_risk (hf : H1Density f) (hp : PiecewiseMonotone f) (hε : Radius ε)
    (B : (n : ℕ) → (Fin n → ℝ) → Bins) (v : (n : ℕ) → (Fin n → ℝ) → ℝ × ℝ → ℝ)
    (hs : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, IsString X (ε n) (B n X) (v n X)) :
    ((∀ᶠ n in atTop, Integrable
        (fun X => ∫ x in (0:ℝ)..1, (tautHist X (B n X) (v n X) x - f x)^2) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (∫ x in (0:ℝ)..1, (tautHist X (B n X) (v n X) x - f x)^2) ∂sampleLaw f n) atTop
        (𝓝 (tautG * roughness f))) ∧
    ((∀ᶠ n in atTop, Integrable
        (fun X => ∫ x in (0:ℝ)..1, (stepFn (B n X) (v n X) x - f x)^2) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (∫ x in (0:ℝ)..1, (stepFn (B n X) (v n X) x - f x)^2) ∂sampleLaw f n) atTop
        (𝓝 (tautG * roughness f))) := by
  obtain ⟨S, H, m1, m2, h⟩ := exists_rule hε
  have h1 : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, IsString X (ε n) (B n X) (v n X) ∧
      stepFn (B n X) (v n X) = S n X ∧ tautHist X (B n X) (v n X) = H n X := by
    filter_upwards [hs, h] with n h2 h3
    filter_upwards [h2, good_ae hf n] with X h4 h5 using ⟨h4, (h3 X h5).2 _ _ h4⟩
  have hS : HistOf f ε ε S H := h1.mono fun n h2 => ⟨m1 n, m2 n, h2.mono fun X h3 =>
    ⟨ε n, ⟨le_rfl, le_rfl⟩, _, _, h3.1, fun x => congrFun h3.2.1 x, fun x => congrFun h3.2.2 x⟩⟩
  exact ⟨loss_risk hf hp hε hε hS (.inr rfl) (U := fun n X => tautHist X (B n X) (v n X))
      (h1.mono fun n h2 => h2.mono fun X h3 => h3.2.2),
    loss_risk hf hp hε hε hS (.inl rfl) (U := fun n X => stepFn (B n X) (v n X))
      (h1.mono fun n h2 => h2.mono fun X h3 => h3.2.1)⟩

/-- **One measurable rule for all densities.** For every ε there are measurable functions S n and
H n of the sample and x that are the slope and the histogram of a string for large n and every
sample without ties in (0,1). Their risks have the limits of `taut_string_risk` for every f. -/
theorem taut_string_rule (hε : Radius ε) : ∃ S H : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ,
    (∀ n, Measurable (fun p : (Fin n → ℝ) × ℝ => S n p.1 p.2)) ∧
    (∀ n, Measurable (fun p : (Fin n → ℝ) × ℝ => H n p.1 p.2)) ∧
    (∀ᶠ n in atTop, ∀ X : Fin n → ℝ, Function.Injective X → (∀ i, X i ∈ Ioo (0:ℝ) 1) →
      ∃ B v, IsString X (ε n) B v ∧ stepFn B v = S n X ∧ tautHist X B v = H n X) ∧
    ∀ f, H1Density f → PiecewiseMonotone f →
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (∫ x in (0:ℝ)..1, (H n X x - f x)^2) ∂sampleLaw f n) atTop
        (𝓝 (tautG * roughness f)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (∫ x in (0:ℝ)..1, (S n X x - f x)^2) ∂sampleLaw f n) atTop
        (𝓝 (tautG * roughness f)) := by
  obtain ⟨S, H, m1, m2, h⟩ := exists_rule hε
  refine ⟨S, H, m1, m2, h.mono fun n h1 X h2 h3 => ?_, fun f hf hp => ?_⟩
  · obtain ⟨⟨B, v, h4⟩, h5⟩ := h1 X ⟨h2, h3⟩
    exact ⟨B, v, h4, h5 B v h4⟩
  have hS : HistOf f ε ε S H := by
    filter_upwards [h] with n h1
    refine ⟨m1 n, m2 n, ?_⟩
    filter_upwards [good_ae hf n] with X hX
    obtain ⟨⟨B, v, h4⟩, h5⟩ := h1 X hX
    obtain ⟨h6, h7⟩ := h5 B v h4
    exact ⟨ε n, ⟨le_rfl, le_rfl⟩, B, v, h4, fun x => congrFun h6 x, fun x => congrFun h7 x⟩
  exact ⟨(loss_risk hf hp hε hε hS (.inr rfl) (U := H) (.of_forall fun n => ae_of_all _ fun X => rfl)).2,
    (loss_risk hf hp hε hε hS (.inl rfl) (U := S) (.of_forall fun n => ae_of_all _ fun X => rfl)).2⟩

end OracleCount.TautString
