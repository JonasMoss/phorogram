module

public import Information.Rate
import Mathlib.Tactic

/-! Lift an exponentially small fixed-partition success probability on typical
samples to a positive gap for every information-constrained estimator. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {r C δ : ℝ}

/-- The good sample set is common to every partition. Only the probability
estimate on its intersection with a success event is partition-specific. -/
def GoodSets (f : ℝ → ℝ) (r C δ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
    1-δ/(10*(C+δ)) ≤ (sampleLaw f n).real S ∧
    (∀ X ∈ S, ∀ B, FreePartition B → C-δ/4 ≤ widthScale n^2 * lossOf f X B) ∧
    (∀ B, FreePartition B → (sampleLaw f n).real
      (S ∩ {X | widthScale n^2 * lossOf f X B < C+δ}) ≤ Real.exp (-(4*(r+1)*widthScale n)))

theorem measurable_scaledLoss_of_score {n : ℕ} {Y : Type} [MeasurableSpace Y]
    {bins : Y → Bins} (hb : ∀ y, FreePartition (bins y))
    (hs : ∀ M, 0 < M → Measurable (fun z : (Fin n → ℝ) × Y =>
      score f (widthScale n) M z.1 (bins z.2))) :
    Measurable (scaledLoss (n := n) f bins) := by
  refine measurable_of_tendsto_metrizable (fun k : ℕ => hs (k+1) (by positivity))
    (tendsto_pi_nhds.mpr fun z => ?_)
  apply tendsto_const_nhds.congr'
  have h : ∀ᶠ k : ℕ in atTop, ∀ e ∈ bins z.2,
      widthScale n^2 * binLossOf f z.1 e.1 e.2 ≤ ((k:ℝ)+1)*(e.2-e.1) := by
    rw [Filter.eventually_all_finset]
    intro e he
    have hw := sub_pos.mpr ((hb _).proper e he).2.1
    simp only [← div_le_iff₀ hw]
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (widthScale n^2 * binLossOf f z.1 e.1 e.2 / (e.2-e.1)))).mono
      fun _ hk => hk.trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [h] with k hk
  simp only [scaledLoss, score, lossOf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he => (min_eq_left (hk e he)).symm

private theorem eventual_gap_slack (hr : 0 ≤ r) (hC : 0 ≤ C) (hd : 0 < δ)
    (hg : GoodSets f r C δ) {ε : ℝ} (hε : ε ≤ 1/2) (hε' : ε ≤ δ/8) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, fits f n (widthScale n * (r+ε)) (R+ε) → C + δ/4 ≤ R := by
  filter_upwards [hg, scale_top.eventually (eventually_gt_atTop 0),
    scale_top.eventually (eventually_ge_atTop (2 * Real.log 2))] with n h hm hm'
  obtain ⟨S,hS,hs,hlo,ht⟩ := h
  intro R hfit
  obtain ⟨Y,m,ρ,hρ,bins,hx,hk,hp,hscore,hi,hc,he⟩ := hfit
  let U : Set ((Fin n → ℝ) × Y) := Prod.fst ⁻¹' S
  let A := U ∩ {z | scaledLoss f bins z < C+δ}
  have hU : MeasurableSet U := measurable_fst hS
  have hA : MeasurableSet A := hU.inter
    (measurableSet_lt (measurable_scaledLoss_of_score hp hscore) measurable_const)
  have hsmall : ρ.real A ≤ 1/4 := by
    have h := Information.selection_event (ρ := ρ) (t := 4*(r+1)*widthScale n) hA hk (by
      intro y
      rw [hx]
      exact ht _ (hp y))
    apply le_of_mul_le_mul_right _ (show 0 < 4*(r+1)*widthScale n by positivity)
    have hh := mul_le_mul_of_nonneg_left hε hm.le
    linarith
  have hlarge : C+δ-δ/10 ≤ ρ.real U * (C+δ) := by
    have hp' : 0 < C+δ := by positivity
    have hu : ρ.real U = (sampleLaw f n).real S := by
      rw [measureReal_def, measureReal_def, ← hx, Measure.fst_apply hS]
    rw [hu]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hp'.le)
    field_simp
    linarith
  have h1 := (integrable_const (μ := ρ) (C+δ)).indicator hU
  have h2 := (integrable_const (μ := ρ) (5*δ/4)).indicator hA
  have hlow := integral_mono (h1.sub h2) hi (by
    intro z
    simp only [Pi.sub_apply]
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz]
      by_cases ha : z ∈ A
      · rw [indicator_of_mem ha]
        have := hlo z.1 hz _ (hp z.2)
        unfold scaledLoss
        linarith
      · rw [indicator_of_notMem ha, sub_zero]
        exact le_of_not_gt fun h => ha ⟨hz, h⟩
    · have ha : z ∉ A := fun h => hz h.1
      rw [indicator_of_notMem hz, indicator_of_notMem ha, sub_zero]
      exact (score_nonneg (hp z.2) zero_le_one).trans (score_le_loss _ _ _ _ _))
  simp only [Pi.sub_apply] at hlow
  rw [integral_sub h1 h2, integral_indicator_const _ hU, integral_indicator_const _ hA,
    smul_eq_mul, smul_eq_mul] at hlow
  have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 5*δ/4 by positivity)
  linarith

/-- Uniform finite-sample lower bound along any bounded-rate subsequence. -/
theorem eventual_gap (_hf : H1Density f) (hr : 0 ≤ r) (hC : 0 ≤ C) (hd : 0 < δ)
    (hg : GoodSets f r C δ) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℝ, fits f n (widthScale n * r) R → C + δ/4 ≤ R := by
  simpa only [add_zero] using
    eventual_gap_slack hr hC hd hg (ε := 0) (by norm_num) (by positivity)

/-- The joint law may randomize, and its description space need not be finite. -/
theorem profile_gap (hf : H1Density f) (hr : 0 ≤ r) (hC : 0 ≤ C) (hd : 0 < δ)
    (hg : GoodSets f r C δ) : C + δ/4 ≤ D f r := by
  apply le_csInf
  · exact ⟨baseline f, fun e he => (baseline_mem hf hr e he).mono fun _ hn =>
      fits_of_menu hf hn⟩
  intro R hR
  let ε := min (1/2 : ℝ) (δ/8)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨n, hn, hfit⟩ := ((eventual_gap_slack hr hC hd hg (ε := ε)
    (min_le_left _ _) (min_le_right _ _)).and (hR ε hε)).exists
  exact hn R hfit

end OracleCount.HaarRisk
