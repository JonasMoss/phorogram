module
public import GridCounts.StableAnchorMeas
public import GridCounts.StableCharge
public import GridCounts.StableSplice
public import GridCounts.StableWidth
import Mathlib.Tactic

/-! # Counting the anchors of long bins

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Each anchor is one endpoint of a bin longer than T/10 in
a fixed optimum. Summing site probabilities therefore costs at most
twice the expected number of such bins.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Real MeasureTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical

variable {k : ℕ} {T u : ℝ}

private theorem anchor_card (hk : 0 < k) (hu : 0 < u) (p : Path × Path)
    {V : ℝ} (hV : ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
      turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
        ((longBins x j (T/10)).card:ℝ) ≤ V) :
    (((stableGrid k hu).filter (fun z =>
      anchorUsed (latticeSites 0 u) 0 (u*k) z T (linePath p))).card:ℝ) ≤ 2*V := by
  obtain ⟨x,h₀,hk',hx⟩ := lineBins_attained hk hu 0 p
  rw [show linePrice u 0 = 0 by simp [linePrice]] at hx
  let j := lineBins k u 0 p
  let L := longBins x j (T/10)
  have hr := hx.route h₀ hk'
  have hn : turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j :=
    ⟨hr,(hr.optimum_cost (sampleSites_finite _ _ _ hu) hx).trans_le
      (le_add_of_nonneg_right (by norm_num))⟩
  have hsub : (stableGrid k hu).filter (fun z =>
      anchorUsed (latticeSites 0 u) 0 (u*k) z T (linePath p)) ⊆
      L.image x ∪ L.image (fun i => x (i+1)) := by
    intro z hz
    obtain ⟨i,hi,he,hl|hl⟩ := (Finset.mem_filter.mp hz).2 hr hx
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hl⟩,he⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hl⟩,he⟩)
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  rw [two_mul]
  exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add]; exact add_le_add (hV hn) (hV hn))

theorem anchorUsed_sum (R : ℝ) (hR : 1 ≤ R) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R → ∀ T : ℝ, 0 < T → T ≤ 1 →
      ∑ z ∈ stableGrid k hu,
        lineLaw.real {p | anchorUsed (latticeSites 0 u) 0 (u*k) z T (linePath p)} ≤ C/√T := by
  obtain ⟨C,hC,h⟩ := stable_width R hR
  refine ⟨2*C*√10,by positivity,?_⟩
  filter_upwards [h] with u hw hu k hk _ hkR T hT hT'
  obtain ⟨V,hi,hb,ha⟩ := hw k hk hkR (T/10) (by positivity) (by linarith only [hT',hR])
  let F := fun z => {p | anchorUsed (latticeSites 0 u) 0 (u*k) z T (linePath p)}
  let f (z : ℝ) := (F z).indicator (fun _ => (1:ℝ))
  have hf (z : ℝ) : MeasurableSet (F z) := measurableSet_anchorUsed (W := linePath)
    (sampleSites_finite 0 0 (u*k) hu) (fun _ _ => by unfold linePath; fun_prop) z T
  have hj (z : ℝ) (_ : z ∈ stableGrid k hu) : Integrable (f z) lineLaw :=
    (integrable_const _).indicator (hf z)
  have hp : ∀ᵐ p ∂lineLaw, ∑ z ∈ stableGrid k hu, f z p ≤ 2*V p := by
    filter_upwards [ha] with p hp
    simp only [f,F,Set.indicator,Finset.sum_boole]
    exact anchor_card hk hu p hp.2
  have hc := integral_mono_ae (integrable_finsetSum _ hj) (hi.const_mul 2) hp
  rw [integral_finsetSum _ hj,integral_const_mul] at hc
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ =>
    (integral_indicator_one (μ := lineLaw) (hf z)).symm)) (hc.trans ?_)
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sqrt_div hT.le,div_div_eq_mul_div]
  ring

end OracleCount.GridCone
