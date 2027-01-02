module
public import GridCounts.JumpTruncate
public import GridCounts.JumpMomentBound
import Mathlib.Tactic

/-! # Charging nearly profitable splits to selected knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A bound for the probability at a single site can be summed against
the actual number of selected knots, including the two endpoints.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {u : ℝ}

def stableGrid (k : ℕ) {u : ℝ} (hu : 0 < u) : Finset ℝ :=
  (sampleSites_finite 0 0 (u*k) hu).toFinset

theorem stableGrid_card (k : ℕ) (hu : 0 < u) :
    ((stableGrid k hu).card:ℝ) ≤ (k:ℝ)+1 := by
  have hl : 0 ≤ u*k := by positivity
  refine (tie_card_interval (a := 0) (one_div_pos.mpr hu) hl ?_).trans_eq ?_
  · intro a ha
    simpa only [one_div,inv_inv] using (sampleSites_finite 0 0 (u*k) hu).mem_toFinset.mp ha
  · field_simp; ring

theorem stable_mean :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      (∫ p, (lineBins k u 0 p : ℝ) ∂lineLaw) + 1 ≤ C*((k:ℝ)*u)*(1/u)^((1:ℝ)/5) := by
  obtain ⟨B,hB,hb⟩ := line_mean
  obtain ⟨D,hD,hd⟩ := latticePsi_bounded
  have hc : Tendsto (fun u : ℝ => u^3) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) from tendsto_id).pow 3).mono_left
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact pow_pos hu _
  refine ⟨B+D+1,by positivity,?_⟩
  filter_upwards [hb,hc.eventually hd,Ioo_mem_nhdsGT one_pos] with u hm hs hu k hk hl
  let t := (1/u)^((1:ℝ)/5)
  have ht : 1 ≤ t := one_le_rpow ((one_le_div hu.1).mpr hu.2.le) (by norm_num)
  have ht' := zero_lt_one.trans_le ht
  have hh := (abs_le.mp (hm 0 (by simp) k hk)).2
  obtain ⟨h5,_,h4⟩ := jump_units hu.1 (show t = _ from rfl)
  have he := mul_le_mul_of_nonneg_left (hs 0 (by simp)) (show 0 ≤ (k:ℝ)*u*t by
    have := hu.1; positivity)
  rw [h4,show ∀ x : ℝ, (k:ℝ)*u*t*(t^4*x) = (k:ℝ)*x from fun x => by
    conv => rhs; rw [← mul_one ((k:ℝ)*x),← h5]
    ring] at he
  have h₁ := le_mul_of_one_le_left ht'.le hl
  have h₂ := mul_le_mul_of_nonneg_left h₁ hB.le
  unfold t at *
  linarith only [hh,he,h₁,h₂,ht]

theorem stable_charge (hk : 0 < k) (hu : 0 < u)
    {F : ℝ → Set (Path × Path)} (hf : ∀ z, MeasurableSet (F z))
    (huse : ∀ z p, p ∈ F z → ∀ (x : ℕ → ℝ) (j : ℕ), x 0 = 0 → x j = u*k →
      BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j → UsesSite x j z) :
    ∑ z ∈ stableGrid k hu, lineLaw.real (F z) ≤
      (∫ p, (lineBins k u 0 p:ℝ) ∂lineLaw) + 1 := by
  let f (z : ℝ) := (F z).indicator (fun _ => (1:ℝ))
  have hi (z : ℝ) (_ : z ∈ stableGrid k hu) : Integrable (f z) lineLaw :=
    (integrable_const _).indicator (hf z)
  have hpoint (p) : ∑ z ∈ stableGrid k hu, f z p ≤ (lineBins k u 0 p:ℝ) + 1 := by
    obtain ⟨x,h₀,hk',hx⟩ := lineBins_attained hk hu 0 p
    rw [show linePrice u 0 = 0 by simp [linePrice]] at hx
    let j := lineBins k u 0 p
    have hsub : (stableGrid k hu).filter (fun z => p ∈ F z) ⊆
        (Finset.range (j+1)).image x := by
      intro z hz
      obtain ⟨i,hi,he⟩ := huse z p (Finset.mem_filter.mp hz).2 x j h₀ hk' hx
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),he⟩
    have hcount := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at hcount
    simp only [f,Set.indicator,Finset.sum_boole]
    exact_mod_cast hcount
  have hb := integral_mono (integrable_finsetSum _ hi)
    ((integrable_lineBins hk hu 0).add (integrable_const (1:ℝ))) hpoint
  rw [integral_finsetSum _ hi,integral_add' (integrable_lineBins hk hu 0) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hb
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun z _ =>
    (integral_indicator_one (μ := lineLaw) (hf z)).symm)) hb

end OracleCount.GridCone
