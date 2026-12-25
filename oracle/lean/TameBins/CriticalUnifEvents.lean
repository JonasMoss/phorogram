module

public import TameBins.CriticalUnifSample
public import TameBins.CriticalUnifSmooth
import Mathlib.Tactic

/-!
# Events for one sample size

The events of the uniform law on [0,1] with explicit failure probabilities. Events for φ are
carried to g by the transport S.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount.Unif
open GeneralPilot SharpRisk SharpCount
variable {φ g : ℝ → ℝ} {n : ℕ} {S : ℝ → ℝ} {δ δ' θ Λ lo hi c a l r β : ℝ}

/-- P holds on a measurable event of failure probability at most δ. -/
def Ev (f : ℝ → ℝ) (n : ℕ) (δ : ℝ) (P : (Fin n → ℝ) → Prop) : Prop :=
  ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (GeneralPilot.sampleLaw f n).real Eᶜ ≤ δ ∧ ∀ X ∈ E, P X

theorem Ev.and {P Q : (Fin n → ℝ) → Prop} (hP : Ev g n δ P) (hQ : Ev g n δ' Q) :
    Ev g n (δ+δ') fun X => P X ∧ Q X := by
  obtain ⟨E, hE, pE, hE'⟩ := hP
  obtain ⟨F, hF, pF, hF'⟩ := hQ
  refine ⟨E ∩ F, hE.inter hF, ?_, fun X hX => ⟨hE' X hX.1, hF' X hX.2⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

theorem Ev.of_bad {P : (Fin n → ℝ) → Prop} (h : (GeneralPilot.sampleLaw g n).real {X | ¬ P X} ≤ δ) :
    Ev g n δ P := by
  refine ⟨(toMeasurable (GeneralPilot.sampleLaw g n) {X | ¬ P X})ᶜ,
    (measurableSet_toMeasurable _ _).compl, ?_, fun X hX => ?_⟩
  · rw [compl_compl, measureReal_def, measure_toMeasurable]; exact h
  · by_contra hP
    exact hX (subset_toMeasurable _ _ hP)

/-- An event for φ is an event for g, at the transported sample. -/
theorem Ev.pull {P : (Fin n → ℝ) → Prop} (h : Ev φ n δ P) (hS : Measurable S)
    (hmap : (GeneralPilot.sampleLaw g n).map (fun X i => S (X i)) = GeneralPilot.sampleLaw φ n) :
    Ev g n δ fun X => P fun i => S (X i) := by
  obtain ⟨E, hE, pE, hE'⟩ := h
  have hm : Measurable fun (X : Fin n → ℝ) i => S (X i) :=
    Measurable.of_eval fun i => hS.comp (measurable_pi_apply i)
  refine ⟨_, hm hE, ?_, fun X hX => hE' _ hX⟩
  rwa [← hmap, measureReal_def, Measure.map_apply hm hE.compl] at pE

/-- The sample lies in (0,1) and has no ties. -/
theorem ev_regular (h : H1Density g) (n : ℕ) :
    Ev g n 0 fun X => (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X := by
  refine Ev.of_bad (le_of_eq ?_)
  have h1 : ∀ᵐ X ∂GeneralPilot.sampleLaw g n, (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X := by
    filter_upwards [sample_regular h n] with X hX using ⟨hX.1.mem, reg_injective hX.1⟩
  rw [measureReal_def, ae_iff.mp h1]; rfl

/-- One observation is transported as well. -/
theorem law_one (hg : H1Density g) (hφ : H1Density φ) (hS : Measurable S)
    (hmap : ∀ n : ℕ,
      (GeneralPilot.sampleLaw g n).map (fun X i => S (X i)) = GeneralPilot.sampleLaw φ n) :
    (densLaw g).map S = densLaw φ := by
  have := hg.prob
  have := hφ.prob
  have hm : Measurable fun (X : Fin 1 → ℝ) i => S (X i) :=
    Measurable.of_eval fun i => hS.comp (measurable_pi_apply i)
  have h1 := (measurePreserving_eval (fun _ : Fin 1 => densLaw g) 0).map_eq
  have h2 := (measurePreserving_eval (fun _ : Fin 1 => densLaw φ) 0).map_eq
  have h3 := hmap 1
  change (Measure.pi fun _ => densLaw g).map _ = Measure.pi fun _ => densLaw φ at h3
  rw [← h2, ← h3, Measure.map_map (measurable_pi_apply 0) hm]
  conv_lhs => rw [← h1]
  rw [Measure.map_map hS (measurable_pi_apply 0)]
  rfl

/-- The energy is bounded by the bound for the slope. -/
theorem Nice.energy (h : Nice g lo hi c) : (∫ x in (0:ℝ)..1, deriv g x ^ 2) ≤ hi^2 := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := hi^2) ?_).trans (by simp)
  have h3 : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h3] with x hx1 hx
  rw [uIoc_of_le zero_le_one] at hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.slope x ⟨hx.1, hx.2.lt_of_ne hx1⟩) 2

/-- The event of `tube_unif`, for an open interval. -/
theorem ev_tube (hg : H1Density g) (hN : Nice g lo hi c) (hlo : 0 < lo) (hn : 0 < n) (hθ : 0 < θ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (h : ∀ (f g : ℝ → ℝ) (hi l r : ℝ), Dens f g → Spot f lo hi 0 1 →
      0 ≤ l → l ≤ r → r ≤ 1 → ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ (δ*θ)*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ I, Ioo l r ⊆ I → I ⊆ Icc l r →
          |(ups X B I : ℝ) - (n:ℝ)^(1/3:ℝ)*histTube a f X B l r| ≤ R X) :
    Ev g n δ fun X => ∀ B, FreePartition B → n*histLoss g X B ≤ Λ*cube n →
      cube n*histTube a g X B l r ≤ ups X B (Ioo l r) + θ*cube n^2 := by
  have := sampleLaw_prob hg n
  have hT : 0 < cube n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  obtain ⟨R, r1, r2, r3, r4⟩ := h (ext g) _ hi l r hg.dens
    (spot_ext hlo le_rfl zero_lt_one le_rfl hN.lower hN.upper) hl hlr hr
  rw [hg.law_ext] at r2 r3 r4
  rw [cube_sq] at r3
  refine event_of_mean r1 r2 r3 (M := θ*cube n^2) (by positivity) (by rw [mul_assoc]) ?_
  filter_upwards [r4] with X hX hR B hB hL
  have h1 := hX B hB (by rw [loss_ext le_rfl zero_le_one le_rfl]; exact hL) _ subset_rfl
    Ioo_subset_Icc_self
  rw [histTube_ext hl hlr hr] at h1
  have h2 := (abs_le.mp (h1.trans hR)).1
  change -_ ≤ _ - cube n*_ at h2
  linarith

/-- The event of `robust_unif`. -/
theorem ev_robust (hg : H1Density g) (hN : Nice g lo hi c) (hlo : 0 < lo) (hn : 0 < n)
    (hθ : 0 < θ) (hββ : β ≤ a)
    (h : ∀ (f g : ℝ → ℝ) (hi : ℝ), Dens f g → Spot f lo hi 0 1 →
      ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ (δ*θ)*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ β ≤ a, (weakUps β X B (Icc 0 1) : ℝ) ≤ R X) :
    Ev g n δ fun X => ∀ B, FreePartition B → n*histLoss g X B ≤ Λ*cube n →
      (weakUps β X B (Icc 0 1) : ℝ) ≤ θ*cube n^2 := by
  have := sampleLaw_prob hg n
  have hT : 0 < cube n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  obtain ⟨R, r1, r2, r3, r4⟩ := h (ext g) _ hi hg.dens
    (spot_ext hlo le_rfl zero_lt_one le_rfl hN.lower hN.upper)
  rw [hg.law_ext] at r2 r3 r4
  rw [cube_sq] at r3
  refine event_of_mean r1 r2 r3 (M := θ*cube n^2) (by positivity) (by rw [mul_assoc]) ?_
  filter_upwards [r4] with X hX hR B hB hL
  exact (hX B hB (by rw [loss_ext le_rfl zero_le_one le_rfl]; exact hL) β hββ).trans hR

end OracleCount.LineCount.Unif
