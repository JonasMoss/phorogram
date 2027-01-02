import SlopeNeeded

/-! Audit of the necessity of the slope. Run with `lake env lean oracle/lean/SlopeNeededCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.SharpRisk OracleCount.SlopeRule
open OracleCount.SlopeNeeded
open scoped Topology

#print axioms histLoss_slope_ac
#print axioms Win.gain
#print axioms window_law
#print axioms long_gain
#print axioms local_needed
#print axioms slope_needed
#print axioms needed
#print axioms sharp_of_risk
#print axioms needed_risk
#print axioms hindsight
#print axioms enough
#print axioms compact_measure
#print axioms slope_iff

/-! The theorems with the definitions written out. -/

noncomputable section

/-- The empirical distribution function minus the integral of the histogram. -/
def G {n : ℕ} (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  (∑ i, if X i < x then (1:ℝ) else 0) / n - ∫ t in (0:ℝ)..x, histogram X B t

/-- The criterion for the slope s. For s = f' it is the squared error plus a constant. -/
def K {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) (B : Bins) : ℝ :=
  (∫ x in (0:ℝ)..1, histogram X B x ^ 2) - 2 * ∫ x in (0:ℝ)..1, G X B x * s x

def loss {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∫ x in (0:ℝ)..1, (histogram X B x - f x) ^ 2

/-- B is within τ of the best partition for the slope s, among those with bins of length at most w. -/
def IsFit {n : ℕ} (X : Fin n → ℝ) (w : ℝ) (s : ℝ → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  (FreePartition B ∧ ∀ e ∈ B, e.2 - e.1 ≤ w) ∧
    ∀ C, FreePartition C → (∀ e ∈ C, e.2 - e.1 ≤ w) → K X s B ≤ K X s C + τ

theorem isFit_iff {n : ℕ} {X : Fin n → ℝ} {w : ℝ} {s : ℝ → ℝ} {τ : ℝ} {B : Bins} :
    IsFit X w s τ B ↔ SlopeFit X w s τ B :=
  ⟨fun h => ⟨⟨h.1.1, h.1.2⟩, fun C hC => h.2 C hC.1 hC.2⟩,
    fun h => ⟨⟨h.1.1, h.1.2⟩, fun C hC hC' => h.2 C ⟨hC, hC'⟩⟩⟩

abbrev Sq (s : ℝ → ℝ) : Prop := MemLp s 2 (volume.restrict (Ioc (0:ℝ) 1))

abbrev L2 := Lp ℝ 2 (volume.restrict (Ioc (0:ℝ) 1))

/-- The length of {f' ≠ 0, |s - f'| ≥ δ}. -/
def wrong (f s : ℝ → ℝ) (δ : ℝ) : ℝ :=
  volume.real {x ∈ Ioc (0:ℝ) 1 | deriv f x ≠ 0 ∧ δ ≤ |s x - deriv f x|}

/-- Convergence in probability to zero of a nonnegative Y. -/
def ToZero (f : ℝ → ℝ) (Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ) : Prop :=
  ∀ η > 0, Tendsto (fun n => (sampleLaw f n).real {X | ¬ Y n X < η}) atTop (𝓝 0)

theorem toZero_iff {f : ℝ → ℝ} (h : H1Density f) {Y : ∀ n : ℕ, (Fin n → ℝ) → ℝ} :
    ToZero f Y ↔ ∀ η > 0, Likely f fun n X => Y n X ≤ η :=
  ⟨fun H η hη => Likely.mono (P := fun n X => Y n X < η) h (H η hη)
      (.of_forall fun n => ae_of_all _ fun X hX => le_of_lt hX),
    fun H η hη => Likely.mono h (H (η/2) (half_pos hη))
      (.of_forall fun n => ae_of_all _ fun X hX => by linarith)⟩

/-- The loss minus the loss of the best histogram for this sample, times n^{2/3}. -/
def excessLoss {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ :=
  (n:ℝ)^(2/3:ℝ) * (loss f X B - ⨅ C : {C : Bins // FreePartition C}, loss f X C.1)

/-- **One histogram cannot serve two slopes.** -/
example {f : ℝ → ℝ} (h : H1Density f) {𝒦 : Set L2} (h𝒦 : IsCompact 𝒦) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) : ∃ c > 0, ∃ β > 0, ∀ ν > 0, ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ),
      MeasurableSet E ∧ (sampleLaw f n).real Eᶜ ≤ ν ∧ ∀ X ∈ E, ∀ (s : ℝ → ℝ) (hs : Sq s),
        hs.toLp s ∈ 𝒦 → η ≤ wrong f s δ → ∀ w τ B, β/(n:ℝ)^(1/3:ℝ) ≤ w →
          IsFit X w (deriv f) τ B → IsFit X w s τ B → c/(n:ℝ)^(2/3:ℝ) < τ := by
  obtain ⟨c, hc, β, hβ, H⟩ := slope_needed h h𝒦 hδ hη
  refine ⟨c, hc, β, hβ, fun ν hν => (H ν hν).mono fun n ⟨E, h1, h2, h3⟩ =>
    ⟨E, h1, h2, fun X hX s hs hsK hw w τ B hwB hf hB => ?_⟩⟩
  exact h3 X hX s hs hsK hw w τ B hwB (isFit_iff.mp hf) (isFit_iff.mp hB)

/-- **Necessity.** B is a fit to the slope s, with the bound w on the bins, and attains the constant of
the oracle. Then s → f' in measure on {f' ≠ 0}, in probability. -/
example {f : ℝ → ℝ} (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : ∀ n X, Sq (s n X))
    (ht : ∀ ν > 0, ∃ 𝒦 : Set L2, IsCompact 𝒦 ∧
      ∀ᶠ n in atTop, (sampleLaw f n).real {X | (hs n X).toLp (s n X) ∉ 𝒦} ≤ ν)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop atTop)
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, IsFit X (w n) (s n X) (τ n) (B n X))
    (hi : ∀ᶠ n in atTop, Integrable (fun X => loss f X (B n X)) (sampleLaw f n))
    (hl : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, loss f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)))) {δ : ℝ} (hδ : 0 < δ) :
    ToZero f fun n X => wrong f (s n X) δ := by
  intro η hη
  refine needed_risk (w := fun n _ => w n) h hs ht (fun β => ?_) hτ
    (hB.mono fun n hn => hn.mono fun X hX => isFit_iff.mp hX) hi hl hδ hη
  refine Likely.mono (P := fun _ _ => True) h (by simp [Likely]) ?_
  filter_upwards [hw.eventually_ge_atTop β, eventually_gt_atTop 0] with n hn hn0
  have h1 : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  exact ae_of_all _ fun X _ => (div_le_iff₀' h1).mpr hn

/-- **Equivalence**, for f' ≠ 0 almost everywhere. -/
example {f : ℝ → ℝ} (h : H1Density f) (h0 : volume {x ∈ Ioc (0:ℝ) 1 | deriv f x = 0} = 0)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : ∀ n X, Sq (s n X))
    (ht : ∀ ν > 0, ∃ 𝒦 : Set L2, IsCompact 𝒦 ∧
      ∀ᶠ n in atTop, (sampleLaw f n).real {X | (hs n X).toLp (s n X) ∉ 𝒦} ≤ ν) :
    (ToZero f fun n X => ∫ x in (0:ℝ)..1, (s n X x - deriv f x) ^ 2) ↔
      ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧ ∀ τ : ℕ → ℝ,
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0) → ∀ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
          (∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
            IsFit X (β n/(n:ℝ)^(1/3:ℝ)) (s n X) (τ n) (B n X)) →
          ToZero f fun n X => excessLoss f X (B n X) := by
  simp only [toZero_iff h, isFit_iff]
  exact slope_iff h h0 hs ht

/-- How much better another histogram is for the slope s. -/
def regret {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) (B : Bins) : ℝ :=
  K X s B - ⨅ C : {C : Bins // FreePartition C}, K X s C.1

/-- **Every sharp rule has a pilot.** B is any sharp rule. s in the compact set 𝒦 is a slope for which
the histogram is as good as possible, up to o(n^{-2/3}) in probability. -/
example {f : ℝ → ℝ} (h : H1Density f) (hf : Sq (deriv f)) {𝒦 : Set L2} (h𝒦 : IsCompact 𝒦)
    (hf𝒦 : hf.toLp (deriv f) ∈ 𝒦) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, FreePartition (B n X))
    (hsharp : ToZero f fun n X => excessLoss f X (B n X))
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs : ∀ n X, Sq (s n X))
    (hs𝒦 : ∀ n X, (hs n X).toLp (s n X) ∈ 𝒦)
    (hmin : ∀ η > 0, Tendsto (fun n : ℕ => (sampleLaw f n).real {X | ¬ ∀ (t : ℝ → ℝ) (ht : Sq t),
      ht.toLp t ∈ 𝒦 → regret X (s n X) (B n X) ≤ regret X t (B n X) + η/(n:ℝ)^(2/3:ℝ)}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ToZero f fun n X => wrong f (s n X) δ :=
  fun _ hη => hindsight h hs h𝒦 hf𝒦 hs𝒦 hB ((toZero_iff h).mp hsharp) hmin hδ hη
end
