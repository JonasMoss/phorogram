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
#print axioms energy_error
#print axioms grid_second
#print axioms line_compare_low
#print axioms line_cap_sample
#print axioms line_data_cap
#print axioms exists_line_rule
#print axioms line_rule
#print axioms any_band_sharp
#print axioms scale_transfer
#print axioms median_tight
#print axioms any_rule
#print axioms wide_window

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

/-! The bound from the data, written out. The normal density with standard deviation b has the
derivative k_b. -/

def k (b u : ℝ) : ℝ := -(u / b ^ 2) * (Real.exp (-(u / b) ^ 2 / 2) / (b * √(2 * Real.pi)))

/-- The slope of the kernel estimate. -/
def kerSlope {n : ℕ} (b : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ := (∑ i, k b (x - X i)) / n

/-- The estimate of the energy between the bandwidths p and h, from pairs i ≠ j. -/
def energy {n : ℕ} (p h : ℝ) (X : Fin n → ℝ) : ℝ :=
  (∑ q ∈ (Finset.univ : Finset (Fin n)).offDiag,
    ∫ x, (k p (x - X q.1) - k h (x - X q.1)) * (k p (x - X q.2) - k h (x - X q.2))) /
      ((n:ℝ) * (n - 1))

/-- The score, with T = n^{1/3}. -/
def score {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ :=
  let T : ℝ := (n:ℝ) ^ (1/3:ℝ)
  (∫ x, (s x - kerSlope (1 / √T) X x) ^ 2) + max (energy (1 / √T) (1 / T) X) 0 + 1 / √T

/-- The bound on the length of the bins. -/
def width {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ :=
  1 * 2 ^ Nat.log 2 ⌊score X s ^ (-(1/8):ℝ)⌋₊ * (1 / (n:ℝ) ^ (1/3:ℝ))

/-- Every consistent slope, for every density. -/
example {f : ℝ → ℝ} (h : LineH1 f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 volume)
    (hi : ∀ᶠ n in atTop, Integrable (fun X => ∫ x, (s n X x - deriv f x) ^ 2)
      (Measure.pi fun _ : Fin n => tailLaw f))
    (hl : Tendsto (fun n => ∫ X, (∫ x, (s n X x - deriv f x) ^ 2)
      ∂(Measure.pi fun _ : Fin n => tailLaw f)) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hm : ∀ n, Measurable fun X => ∫ x, (histogram X (B n X) x - f x) ^ 2)
    (hB : ∀ n X, LineFit X (B n X) ∧ (∀ e ∈ B n X, e.2 - e.1 ≤ width X (s n X)) ∧
      ∀ C, LineFit X C → (∀ e ∈ C, e.2 - e.1 ≤ width X (s n X)) →
        K X (s n X) (B n X) ≤ K X (s n X) C + τ n) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x, (histogram X (B n X) x - f x) ^ 2)
      ∂(Measure.pi fun _ : Fin n => tailLaw f)) atTop
      (𝓝 (sharpC * ∫ x, (f x * |deriv f x|)^(2/3:ℝ))) :=
  (line_data_cap (a := 1) le_rfl h hs (Eventually.of_forall fun _ => ae_of_all _ fun _ => le_rfl)
    hi hl hτ hm (Eventually.of_forall fun n => ae_of_all _ fun X =>
      ⟨⟨(hB n X).1, (hB n X).2.1⟩, fun C hC _ => (hB n X).2.2 C hC.1 hC.2⟩)).2

/-- One rule, chosen before f. -/
example {τ : ℕ → ℝ} (hτ0 : ∀ n, 0 < τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n : ℕ, 1 ≤ n → ∀ X, let s := kerSlope (((n:ℝ) + 1) ^ (-(1/6):ℝ)) X
        LineFit X (B n X) ∧ (∀ e ∈ B n X, e.2 - e.1 ≤ width X s) ∧
        ∀ C, LineFit X C → (∀ e ∈ C, e.2 - e.1 ≤ width X s) →
          (∀ e ∈ C, (∃ q : ℚ, (q:ℝ) = e.1) ∧ ∃ q : ℚ, (q:ℝ) = e.2) →
          K X s (B n X) ≤ K X s C + τ n) ∧
      ∀ f : ℝ → ℝ, LineH1 f →
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x, (histogram X (B n X) x - f x) ^ 2)
          ∂(Measure.pi fun _ : Fin n => tailLaw f)) atTop
          (𝓝 (sharpC * ∫ x, (f x * |deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨B, h1, h2⟩ := line_rule (a := 1) le_rfl (b := fun n => ((n:ℝ) + 1) ^ (-(1/6):ℝ))
    (fun n => by positivity) sixth_root.1 sixth_root.2 hτ0 hτ
  exact ⟨B, fun n hn X => ⟨(h1 n hn X).1.1, (h1 n hn X).1.2, fun C hC hw hq =>
    (h1 n hn X).2 C ⟨hC, hw⟩ hq⟩, fun f hf => (h2 f hf).2⟩

/-- The median distance between two observations, rounded up to 2^level. -/
def level {n : ℕ} (X : Fin n → ℝ) : ℤ := open Classical in
  sInf {j : ℤ | n * (n - 1) ≤ 2 * ∑ a, (Finset.univ.filter fun b => b ≠ a ∧ |X a - X b| ≤ 2 ^ j).card}

/-- One rule, chosen before f, with the scale and the bandwidth from the sample. β is any measurable
function of the sample divided by its scale. It is moved into a window that contains n^{-1/5}. -/
example {β : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hβ : ∀ n, Measurable (β n)) {τ : ℕ → ℝ}
    (hτ0 : ∀ n, 0 < τ n) (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n : ℕ, 1 ≤ n → ∀ X, let Y : Fin n → ℝ := fun i => 2 ^ (-level X) * X i
        let b := max (((n:ℝ) + 1) ^ (-(3/10):ℝ) / 10) (min (β n Y) (((n:ℝ) + 1) ^ (-(1/10):ℝ)))
        let s := kerSlope b Y
        ∃ C, (∀ e, e ∈ B n X ↔ ∃ d ∈ C, (2 ^ level X * d.1, 2 ^ level X * d.2) = e) ∧
          LineFit Y C ∧ (∀ e ∈ C, e.2 - e.1 ≤ width Y s) ∧
          ∀ D, LineFit Y D → (∀ e ∈ D, e.2 - e.1 ≤ width Y s) →
            (∀ e ∈ D, (∃ q : ℚ, (q:ℝ) = e.1) ∧ ∃ q : ℚ, (q:ℝ) = e.2) →
            K Y s C ≤ K Y s D + τ n) ∧
      ∀ f : ℝ → ℝ, LineH1 f →
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (∫ x, (histogram X (B n X) x - f x) ^ 2)
          ∂(Measure.pi fun _ : Fin n => tailLaw f)) atTop
          (𝓝 (sharpC * ∫ x, (f x * |deriv f x|)^(2/3:ℝ))) := by
  obtain ⟨w1, w2, w3, w4⟩ := wide_window
  obtain ⟨B, h1, h2⟩ := any_rule (a := 1) le_rfl w1 w2 w3 w4 hβ hτ0 hτ
  refine ⟨B, fun n hn X => ?_, fun f hf => (h2 f hf).2⟩
  obtain ⟨C, hC, hm⟩ := h1 n hn X
  exact ⟨C, fun e => by rw [hC]; exact mem_scaleBins, hm.1.1, hm.1.2, fun D hD hw hq =>
    hm.2 D ⟨hD, hw⟩ hq⟩
