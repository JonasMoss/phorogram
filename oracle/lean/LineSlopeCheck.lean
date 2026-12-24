import LineSlope

/-! Audit of the slope rule on the line. Run with `lake env lean oracle/lean/LineSlopeCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.SharpRisk OracleCount.LineRisk OracleCount.LineSlope
open scoped Topology

#print axioms lineLoss_slope
#print axioms crit_sub
#print axioms line_sup
#print axioms gap_norm
#print axioms refine_loss
#print axioms line_slope_oracle
#print axioms line_slope_fits
#print axioms line_slope_cap
#print axioms line_slope_sharp
#print axioms line_slope_sharp_grow
#print axioms exists_cap
#print axioms exists_slope_rule
#print axioms slope_risk
#print axioms slope_consistent
#print axioms sixth_root
#print axioms gauss_slope_sharp

/-! The main statements with the definitions written out. -/

noncomputable section

/-- f is a density on ℝ with f and f' square integrable. -/
example {f : ℝ → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : Integrable f) (h2 : ∫ x, f x = 1)
    (h3 : Integrable fun x => f x ^ 2) (h4 : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (h5 : Integrable fun x => deriv f x ^ 2) : LineH1 f := ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩

/-- The empirical distribution function minus the integral of the histogram. -/
def G {n : ℕ} (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  (∑ i, if X i < x then (1:ℝ) else 0) / n - ∫ t in Iic x, histogram X B t

def K {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) (B : Bins) : ℝ :=
  (∫ x, histogram X B x ^ 2) - 2 * ∫ x, G X B x * s x

/-- The identity. -/
example {f : ℝ → ℝ} (h : LineH1 f) {n : ℕ} {X : Fin n → ℝ} {B : Bins} (hB : LineFit X B) :
    ∫ x, (histogram X B x - f x) ^ 2 =
      K X (deriv f) B + ((∫ x, f x ^ 2) - 2 * ((∑ i, f (X i)) / n)) :=
  lineLoss_slope h hB

/-- A consistent slope is enough. -/
example {f : ℝ → ℝ} (h : LineH1 f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 volume)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => ∫ x, (s n X x - deriv f x) ^ 2)
      (Measure.pi fun _ : Fin n => tailLaw f))
    (hl : Tendsto (fun n => ∫ X, (∫ x, (s n X x - deriv f x) ^ 2)
      ∂(Measure.pi fun _ : Fin n => tailLaw f)) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n, Measurable fun X => ∫ x, (histogram X (B n X) x - f x) ^ 2) →
      (∀ n X, LineFit X (B n X) ∧ (∀ e ∈ B n X, e.2 - e.1 ≤ β / (n:ℝ)^(1/3:ℝ)) ∧
        ∀ C, LineFit X C → (∀ e ∈ C, e.2 - e.1 ≤ β / (n:ℝ)^(1/3:ℝ)) →
          K X (s n X) (B n X) ≤ K X (s n X) C + τ n) →
      ∀ᶠ n : ℕ in atTop, |(n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x, (histogram X (B n X) x - f x) ^ 2)
          ∂(Measure.pi fun _ : Fin n => tailLaw f) -
        sharpC * ∫ x, (f x * |deriv f x|)^(2/3:ℝ)| ≤ η := by
  obtain ⟨β₀, h0, H⟩ := line_slope_sharp h hs
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => le_rfl) hi hl hτ hη
  refine ⟨β₀, h0, fun β hβ B hm hB => (H β hβ B hm ?_).mono fun n hn => hn.2⟩
  exact Eventually.of_forall fun n => ae_of_all _ fun X =>
    ⟨⟨(hB n X).1, (hB n X).2.1⟩, fun C hC _ => (hB n X).2.2 C hC.1 hC.2⟩

/-- The normal kernel with bandwidth (n+1)^{-1/6}. -/
example {f : ℝ → ℝ} (h : LineH1 f) {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :=
  gauss_slope_sharp h (b := fun n => ((n:ℝ) + 1) ^ (-(1/6):ℝ)) (fun n => by positivity)
    sixth_root.1 sixth_root.2 hτ0 hτ
