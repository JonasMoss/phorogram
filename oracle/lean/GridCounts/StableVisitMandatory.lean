module
public import GridCounts.StableVisitAvoid
import Mathlib.Tactic

/-! # A uniform bound on the number of mandatory sites

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A site that cannot be avoided even at the specified excess belongs
to every optimum. Sum against the count at the assigned price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k : ℕ} {u : ℝ}

private theorem visit_signed_mean :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → ∀ β : ℝ, |β| ≤ 1 →
      (∫ p, (lineBins k u β p : ℝ) ∂lineLaw) + 1 ≤ C*((k:ℝ)*u)*(1/u)^((1:ℝ)/5) := by
  obtain ⟨B,hB,hb⟩ := line_mean
  obtain ⟨D,hD,hd⟩ := latticePsi_bounded
  have hc : Tendsto (fun u : ℝ => u^3) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) from tendsto_id).pow 3).mono_left
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact pow_pos hu _
  refine ⟨B+D+1,by positivity,?_⟩
  filter_upwards [hb,hc.eventually hd,Ioo_mem_nhdsGT one_pos] with u hm hs hu k hk hl β hβ
  let t := (1/u)^((1:ℝ)/5)
  have ht : 1 ≤ t := one_le_rpow ((one_le_div hu.1).mpr hu.2.le) (by norm_num)
  have ht' := zero_lt_one.trans_le ht
  have hh := (abs_le.mp (hm β hβ k hk)).2
  obtain ⟨h5,_,h4⟩ := jump_units hu.1 (show t = _ from rfl)
  have he := mul_le_mul_of_nonneg_left (hs β hβ) (show 0 ≤ (k:ℝ)*u*t by
    have := hu.1; positivity)
  rw [h4,show ∀ x : ℝ, (k:ℝ)*u*t*(t^4*x) = (k:ℝ)*x from fun x => by
    conv => rhs; rw [← mul_one ((k:ℝ)*x),← h5]
    ring] at he
  have h₁ := le_mul_of_one_le_left ht'.le hl
  have h₂ := mul_le_mul_of_nonneg_left h₁ hB.le
  unfold t at *
  linarith only [hh,he,h₁,h₂,ht]

private theorem visit_mandatory_charge (β : ℝ) (hk : 0 < k) (hu : 0 < u)
    {F : ℝ → Set (Path × Path)} (hf : ∀ z, MeasurableSet (F z))
    (huse : ∀ z p, p ∈ F z → ∀ (x : ℕ → ℝ) (j : ℕ), x 0 = 0 → x j = u*k →
      BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j → UsesSite x j z) :
    ∑ z ∈ stableGrid k hu, lineLaw.real (F z) ≤
      (∫ p, (lineBins k u β p:ℝ) ∂lineLaw) + 1 := by
  let f (z : ℝ) := (F z).indicator (fun _ => (1:ℝ))
  have hi (z : ℝ) (_ : z ∈ stableGrid k hu) : Integrable (f z) lineLaw :=
    (integrable_const _).indicator (hf z)
  have hpoint (p) : ∑ z ∈ stableGrid k hu, f z p ≤ (lineBins k u β p:ℝ) + 1 := by
    obtain ⟨x,h₀,hk',hx⟩ := lineBins_attained hk hu β p
    let j := lineBins k u β p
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
    ((integrable_lineBins hk hu β).add (integrable_const (1:ℝ))) hpoint
  rw [integral_finsetSum _ hi,integral_add' (integrable_lineBins hk hu β) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hb
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun z _ =>
    (integral_indicator_one (μ := lineLaw) (hf z)).symm)) hb

theorem stable_visit_mandatory :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
      ∀ β : ℝ, |β| ≤ 1 → ∀ γ ≥ (0:ℝ),
      ∑ z ∈ stableGrid k hu, lineLaw.real {p | ¬ visitAvoid (latticeSites 0 u) 0 (u*k) z
        (linePrice u β) γ (linePath p)} ≤ C*((k:ℝ)*u)*(1/u)^((1:ℝ)/5) := by
  obtain ⟨C,hC,h⟩ := visit_signed_mean
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with u h hu k hk hl β hβ γ hg
  have hs := sampleSites_finite 0 0 (u*k) hu
  refine le_trans (visit_mandatory_charge β hk hu ?_ ?_) (h k hk hl β hβ)
  · exact fun z => (measurableSet_visitAvoid (Y:=linePath) hs
      (fun _ _ => by unfold linePath; fun_prop) z (linePrice u β) γ).compl
  intro z p hp x j h₀ h₁ hx
  exact visitAvoid.used hs hp hg (hx.route h₀ h₁) hx

end OracleCount.GridCone
