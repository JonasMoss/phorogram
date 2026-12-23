module

public import SharpCount.SampleTube
public import SharpCount.SampleSmall

/-! # Lemma 6: the sample scale

Section 3.3 of `oracle/notes/sharp-count-lean.md`. The density f is at least lo > 0 on K = [c,d].
The three statements hold for all histograms whose loss on K is at most Λ n^{1/3}/n. The remainder
R depends on the sample only, and its mean is at most δ n^{2/3}.

* `sample_tube`: up-crossings are tube mass, on finitely many intervals in K.
* `sample_robust`: few up-crossings in K are not β-robust.
* `sample_small`: few up-crossings lie in a small finite union of intervals, which may depend on n.

The constants a₀, β₀ and δ₀ depend on Λ, δ, lo and hi, and not on f. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {a c d l r : ℝ}

/-- The loss on an interval does not see the extension. -/
theorem loss_ext (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    (∫ x in c..d, (histogram X B x - ext f x)^2) = ∫ x in c..d, (histogram X B x - f x)^2 := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hcd] at hx
  rw [ext_eq ⟨hc.trans hx.1, hx.2.trans hd⟩]

theorem histTube_ext (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    histTube a (ext f) X B l r = histTube a f X B l r := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hlr] at hx
  rw [ext_eq ⟨hl.trans hx.1, hx.2.trans hr⟩]

/-- An interval in [0,1] with bounds for f. -/
theorem spot_ext {lo hi : ℝ} (hlo : 0 < lo) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hf : ∀ x ∈ Icc c d, lo ≤ f x) (hf' : ∀ x ∈ Icc c d, f x ≤ hi) : Spot (ext f) lo hi c d := by
  have h (x) (hx : x ∈ Icc c d) : ext f x = f x := ext_eq ⟨hc.trans hx.1, hx.2.trans hd⟩
  exact ⟨hc, hcd, hd, hlo, fun x hx => by rw [h x hx]; exact hf x hx,
    fun x hx => by rw [h x hx]; exact hf' x hx⟩

theorem upper_bound (h : H1Density f) (hc : 0 ≤ c) (hd : d ≤ 1) :
    ∃ hi : ℝ, ∀ x ∈ Icc c d, f x ≤ hi := by
  have h1 := h.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at h1
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (h1.mono (Icc_subset_Icc hc hd))
  exact ⟨M, fun x hx => hM (mem_image_of_mem _ hx)⟩

/-- **Lemma 6, tubes.** The intervals are given by their end points, and each may be taken with or
without them. -/
theorem sample_tube {Λ δ lo : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hlo : 0 < lo) : ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ f : ℝ → ℝ, H1Density f → ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → (∀ x ∈ Icc c d, lo ≤ f x) →
    ∀ a, 0 < a → a ≤ a₀ → ∀ S : Finset (ℝ × ℝ), (∀ q ∈ S, c ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ d) →
    ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (sampleLaw f n) ∧
      (∫ X, R X ∂sampleLaw f n) ≤ δ * (n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B, FreePartition B →
        (n:ℝ) * (∫ x in c..d, (histogram X B x - f x)^2) ≤ Λ * (n:ℝ)^(1/3:ℝ) →
        ∀ q ∈ S, ∀ I, Ioo q.1 q.2 ⊆ I → I ⊆ Icc q.1 q.2 →
          |(ups X B I : ℝ) - (n:ℝ)^(1/3:ℝ) * histTube a f X B q.1 q.2| ≤ R X := by
  obtain ⟨a₀, h0, H⟩ := dens_tube hΛ hδ hlo
  refine ⟨a₀, h0, fun f hf c d hc hcd hd hl a ha haa S hS => ?_⟩
  obtain ⟨hi, hu⟩ := upper_bound hf hc hd
  have h1 := H (ext f) _ hi c d hf.dens (spot_ext hlo hc hcd hd hl hu) a ha haa S hS
  simp only [hf.law_ext, loss_ext hc hcd.le hd] at h1
  filter_upwards [h1] with n h1
  obtain ⟨R, r1, r2, r3, r4⟩ := h1
  refine ⟨R, r1, r2, r3, ?_⟩
  filter_upwards [r4] with X hX B hB hL q hq I h1 h2
  obtain ⟨q1, q2, q3⟩ := hS q hq
  have := hX B hB hL q hq I h1 h2
  rwa [histTube_ext (hc.trans q1) q2 (q3.trans hd)] at this

/-- **Lemma 6, robustness.** One remainder serves all β ≤ β₀. -/
theorem sample_robust {Λ δ lo : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hlo : 0 < lo) : ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ f : ℝ → ℝ, H1Density f → ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → (∀ x ∈ Icc c d, lo ≤ f x) →
    ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (sampleLaw f n) ∧
      (∫ X, R X ∂sampleLaw f n) ≤ δ * (n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B, FreePartition B →
        (n:ℝ) * (∫ x in c..d, (histogram X B x - f x)^2) ≤ Λ * (n:ℝ)^(1/3:ℝ) →
        ∀ β ≤ β₀, (weakUps β X B (Icc c d) : ℝ) ≤ R X := by
  obtain ⟨β₀, h0, H⟩ := dens_robust hΛ hδ hlo
  refine ⟨β₀, h0, fun f hf c d hc hcd hd hl => ?_⟩
  obtain ⟨hi, hu⟩ := upper_bound hf hc hd
  have h1 := H (ext f) _ hi c d hf.dens (spot_ext hlo hc hcd hd hl hu)
  simpa only [hf.law_ext, loss_ext hc hcd.le hd] using h1

/-- **Lemma 6, small sets.** The finite union of intervals is chosen after n. -/
theorem sample_small {Λ δ lo hi : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ f : ℝ → ℝ, H1Density f → ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 →
    (∀ x ∈ Icc c d, lo ≤ f x) → (∀ x ∈ Icc c d, f x ≤ hi) →
    ∀ᶠ n : ℕ in atTop, ∀ s : Finset (ℝ × ℝ),
      volume.real ((⋃ q ∈ s, Icc q.1 q.2) ∩ Icc c d) ≤ δ₀ →
      ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (sampleLaw f n) ∧
      (∫ X, R X ∂sampleLaw f n) ≤ δ * (n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B, FreePartition B →
        (n:ℝ) * (∫ x in c..d, (histogram X B x - f x)^2) ≤ Λ * (n:ℝ)^(1/3:ℝ) →
        (ups X B ((⋃ q ∈ s, Icc q.1 q.2) ∩ Icc c d) : ℝ) ≤ R X := by
  obtain ⟨δ₀, h0, H⟩ := dens_small hΛ hδ hlo hhi
  refine ⟨δ₀, h0, fun f hf c d hc hcd hd hl hu => ?_⟩
  have h1 := H (ext f) _ c d hf.dens (spot_ext hlo hc hcd hd hl hu)
  simpa only [hf.law_ext, loss_ext hc hcd.le hd, pieces] using h1

end OracleCount.SharpCount
