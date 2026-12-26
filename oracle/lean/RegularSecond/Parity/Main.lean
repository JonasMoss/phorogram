module
public import RegularSecond.Parity.Window
public import RegularSecond.Parity.Rest

/-! # Proposition 3 on the line and half-line

The deterministic part of the score minus loss for even counts exceeds
that for odd counts by a growing multiple of the gap scale. The assertion
concerns the approximation of loss, leaving actual selection open. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

/-- Every even–odd pair in the window outside a common small set has
the indicated separation. Such a pair always exists. -/
def Separated (v : ℝ → ℝ) (n : ℕ) (c : ℝ) (score : ℕ → ℝ) : Prop :=
  ∃ S : Finset ℕ, (S.card:ℝ) ≤ lineCount v n ^ (51/100:ℝ) ∧
    (∃ e o, inside v n e ∧ inside v n o ∧ e ∉ S ∧ o ∉ S ∧ Even e ∧ Odd o) ∧
    ∀ e o : ℕ, inside v n e → inside v n o → e ∉ S → o ∉ S → Even e → Odd o →
      c * log (log n) * LineGap.gapScale v n ≤ score e - score o

variable {Ω U : Set ℝ} {f v : ℝ → ℝ} {c : ℝ} {n : ℕ}

theorem separation (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ t score : ℕ → ℝ,
      (∀ e o : ℕ, near v n e → near v n o → Even e → Odd o →
        c * log (log n) * LineGap.gapScale v n ≤ t e - t o) →
      (∃ (S : Finset ℕ) (a : ℝ), (S.card:ℝ) ≤ lineCount v n ^ (51/100:ℝ) ∧
        ∀ m : ℕ, inside v n m → m ∉ S →
          |score m - 2 * t m - a| ≤ 1 * LineGap.gapScale v n) →
      Separated v n c score := by
  have ht : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [window hΩ hf,ht.eventually_ge_atTop (2/c)]
    with n ⟨hw,hpair⟩ hn t score ht' ⟨S,a,hS,he⟩
  refine ⟨S,hS,hpair S hS,fun e o h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  have h := ht' e o (hw e h₁) (hw o h₂) h₅ h₆
  rw [div_le_iff₀ hc] at hn
  have h0 : 0 ≤ LineGap.gapScale v n := by unfold LineGap.gapScale; positivity
  linarith only [h,(abs_le.mp (he e h₁ h₃)).1,(abs_le.mp (he o h₂ h₄)).2,
    mul_le_mul_of_nonneg_right hn h0]

/-- The same density, subsequence and positive constant work on both
domains and for every version of the spline kernel at this spacing. -/
theorem proposition_three : ∃ f v : ℝ → ℝ,
    (∀ Ω ∈ lineDomains, LineH1 Ω f v ∧ HalfSmooth Ω v) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1/2 → LogMoment f θ) ∧ ¬LogMoment f (1/2) ∧
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ c > (0:ℝ), ∀ Ω ∈ lineDomains,
    ∀ᶠ i in atTop, (∃ k, SplineKernel Ω (gap4 1 (u i)) k) ∧
      ∀ k, SplineKernel Ω (gap4 1 (u i)) k →
        Separated v (u i) c (drift f k (u i)) := by
  obtain ⟨f,v,H,ht,hno,u,hu,c,hc,h⟩ := large_diagonal
  refine ⟨f,v,H,ht,hno,u,hu,c,hc,fun Ω hΩ => ?_⟩
  obtain ⟨U,P⟩ := exists_pair hΩ
  obtain ⟨hf,hs⟩ := H Ω hΩ
  filter_upwards [h Ω hΩ U P,hu.tendsto_atTop.eventually (separation hΩ hf hc),
    hu.tendsto_atTop.eventually (remainder P hf hs one_pos one_pos)]
    with i ⟨hk,hd⟩ sep hr
  exact ⟨hk,fun k K => sep (term U f k (u i)) _ (hd k K) (hr k K)⟩

end OracleCount.RegularSecond.Parity
