module
public import GridCounts.StableTollBendSum
public import GridCounts.StableScalePick
public import GridCounts.StableTollArea
import Mathlib.Tactic

/-! # Select a dyadic price with a small drop in a capped statistic

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Cap before taking the expectation. This leaves the change on the good
event controlled without any moment assumptions.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


/-- Pick one price, for a fixed measurable statistic nondecreasing on
doubling, with small change on all but a prescribed fraction of samples.
The statistic only needs a bound on the samples of interest. -/
theorem toll_pick {B T η q h : ℝ} {N : ℕ} (hB : 0 < B) (hT : 0 < T)
    (hη : 0 < η) (hq : 0 < q) (hh : 0 < h) (hN : B < (N:ℝ)*(q*η/2))
    (F : ℝ → Path × Path → ℝ) (hm : ∀ a, Measurable (F a)) (hn : ∀ a, 0 < a → ∀ p, 0 ≤ F a p)
    (hmon : ∀ a, 0 < a → ∀ᵐ p ∂lineLaw, F (a/2) p ≤ F a p) :
    ∃ i < N, let a := h/2^i
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧
        ∀ p ∉ E, F a p ≤ B*T → F a p - F (a/2) p ≤ η*T := by
  let G (a : ℝ) (p : Path × Path) := min (F a p) (B*T)
  have h₀ (a) (ha : 0 < a) (p) : 0 ≤ G a p := le_min (hn a ha p) (by positivity)
  have h₁ (a) (p) : G a p ≤ B*T := min_le_right ..
  have hi (a) (ha : 0 < a) : Integrable (G a) lineLaw := by
    refine (integrable_const (μ:=lineLaw) (B*T)).mono'
      ((hm a).min measurable_const).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (h₀ a ha p)]
    exact h₁ a p
  let f (i : ℕ) := ∫ p, G (h/2^i) p ∂lineLaw
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ B*T := by
    have ha : 0 < h/2^i := by positivity
    refine ⟨integral_nonneg (h₀ _ ha),?_⟩
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono (hi _ ha) (integrable_const _) (h₁ _))
  obtain ⟨i,hi',hs⟩ := scale_pick hT hN (le_refl 0)
    (by rw [zero_mul]; positivity) f hf
  refine ⟨i,hi',?_⟩
  intro a
  have ha : 0 < a := by unfold a; positivity
  have ha' : 0 < a/2 := by positivity
  have he : a/2 = h/2^(i+1) := by unfold a; ring
  have hn' : ∀ᵐ p ∂lineLaw, 0 ≤ G a p - G (a/2) p := by
    filter_upwards [hmon a ha] with p hp
    exact sub_nonneg.mpr (min_le_min hp le_rfl)
  refine ⟨{p | η*T ≤ G a p - G (a/2) p},?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < η*T by positivity)
    refine (mul_meas_ge_le_integral_of_nonneg hn' ((hi a ha).sub (hi _ ha')) _).trans ?_
    rw [integral_sub (hi a ha) (hi _ ha'),he]
    simp only [sub_zero,one_mul] at hs
    exact hs.trans_eq (by ring)
  intro p hp hb
  change ¬ η*T ≤ G a p - G (a/2) p at hp
  have hv := lt_of_not_ge hp
  unfold G at hv
  rw [min_eq_left hb] at hv
  exact (sub_le_sub le_rfl (min_le_left ..)).trans hv.le

end OracleCount.GridCone
