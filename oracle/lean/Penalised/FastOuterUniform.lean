module
public import Penalised.FastOuterTile
public import Penalised.FastScanExposure
import Mathlib.Tactic

/-! The exterior comparison on the same measurable exception as
the long-spacing estimate. The event is simultaneous over the price
window and all one-unit near maximisers. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterUniform
open Filter Topology Set Real MeasureTheory ShapeSpacing ScanSampleRate
open OuterTile OuterTable OuterCompare ScanWinShift
open OracleCount.Penalised.Local hiding value

variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} {V H W Z : ι → ℝ}
  {f g : ℝ → ℝ} {α b U C T M β R η s : ℝ}

def factor (α b U C : ℝ) := 1/b^α + 2 + OuterDelete.coeff α U C / b^α

theorem loss_le {v L ε : ℝ} (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U)
    (hv : b ≤ v) (hL : 1 ≤ log L) (he : ε ≤ 1) :
    loss α v U C L ε ≤ factor α b U C * log L := by
  have hv' := rpow_le_rpow hb.le hv ha
  have hf : 0 ≤ OuterDelete.coeff α U C := by
    have := hb.trans_le hu
    unfold OuterDelete.coeff
    positivity
  have h₁ := div_le_div_of_nonneg_left zero_le_one (rpow_pos_of_pos hb _) hv'
  have h₂ := div_le_div_of_nonneg_left hf (rpow_pos_of_pos hb _) hv'
  have ht : 0 ≤ log L := zero_le_one.trans hL
  have h₃ := mul_le_mul_of_nonneg_left hL (show 0 ≤ 1/b^α by positivity)
  unfold loss factor
  rw [mul_div_right_comm]
  linarith only [mul_le_mul_of_nonneg_right h₂ ht,h₁,h₃,hL,he]

/-- The interface supplied to the upper shift is observable only
on the original data space. No measurable choice is required here. -/
theorem selector {D : Bins} {d y h K : ℝ} {tab : Table} {path : Path}
    (hc : Compared D d y h tab path R) (hK : R ≤ K) :
    ∃ p, ScanExposure.competitive tab path K p ∧
      (p ≠ none → ∃ t ∈ Ioo 0 tab.τ, Has D d y h t) := by
  by_cases h : ∃ t ∈ Ioo 0 tab.τ, Has D d y h t
  · obtain ⟨t,ht,hh⟩ := h
    obtain ⟨e,he,hb⟩ := hc.cut t (Ioo_subset_Icc_self ht) hh
    exact ⟨some (t,e),⟨Ioo_subset_Icc_self ht,he,fun x hx =>
      (hb x hx).trans (add_le_add_right hK _)⟩,fun _ => ⟨t,ht,hh⟩⟩
  refine ⟨none,?_,fun hn => (hn rfl).elim⟩
  intro t ht e he
  exact (hc.skip (fun t ht hh => h ⟨t,ht,hh⟩) _
    (.inr ⟨t,ht,notMem_empty _,e,he,rfl⟩)).trans (add_le_add_right hK _)

theorem uniform (reg : Regime u N V H W)
    (hz : Tendsto (fun i => Z i/V i) u (𝓝 0))
    (ha : 0 ≤ α) (hb : 0 < b) (hu : b ≤ U) (hs : 0 < s)
    (hf : Dens f g) (hfu : Slopes f b U)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hβ : 0 < β) (hR : 0 < R) (hη : 0 < η) :
    ∃ B, 1 ≤ B ∧ ∃ P > (0:ℝ), ∀ J : ℝ, 0 ≤ J → ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ Q : ℝ,
    ∀ᶠ i in u, ∀ p q : ℝ,
      0 ≤ p → p ≤ q → q ≤ 1 → q-p ≤ J*H i → ShapeSeparation.Steep f p q s →
      (∀ x ∈ Icc p q, ∀ t ∈ Icc p q, |f x-f t| ≤ T*|x-t|) →
      ∃ E : Set (Fin (N i) → ℝ), MeasurableSet E ∧
        (iidLaw (densLaw f) (N i)).real E ≤ C/(V i)^6 ∧
        ∀ X ∉ E, ∀ {z : ℝ} {D : Bins}, z ∈ Icc (V i) (2*V i) → |z - V i| ≤ |Z i| →
          NearMax (W i) 1 (criterion α z X) D →
          ∀ {F : ℝ → ℝ} {y ρ τ : ℝ}, Smooth f F p q y b T M β →
            10*η ≤ ρ → ρ ≤ R → (F y)^2/f y*ρ^3 = 6 → 0 ≤ τ → 10*τ ≤ ρ →
            p ≤ y-32*(B*H i) → y+H i*τ+32*(B*H i) ≤ q →
            p ≤ y-(P+η)*H i → y+τ*H i+(P+η)*H i ≤ q →
            Site f g X D (W i) y (H i) τ ρ α z (f y) (V i) η δ B p q b U Q P C := by
  obtain ⟨B,hB,P,hP,h⟩ := ShapeSpacing.uniform reg hz ha hb hu hs hf hfu hT hM hβ hR hη
  refine ⟨B,hB,P,hP,fun J hJ => ?_⟩
  obtain ⟨δ,hδ,C,hC,hsp⟩ := h J hJ
  obtain ⟨Q,hQ,hset⟩ := OuterDelete.eventually_setup reg ha hb hu hf hfu hδ hJ hT C
  refine ⟨δ,hδ,C,hC,Q,?_⟩
  filter_upwards [hsp,hset,ShapeSpacing.widths reg 0 hη,reg.pos]
    with i hi hprep hw hh p q hp hpq hq hJ' hsteep hlip
  obtain ⟨E,hE,hμ,hgood⟩ := hi.2 p q hp hpq hq hJ' hsteep hlip
  refine ⟨E,hE,hμ,?_⟩
  intro X hX z D hprice hdist hfit F y ρ τ sm hρ hρ' he hτ ht h₁ h₂ h₃ h₄
  obtain ⟨g₁,g₂⟩ := hgood X hX
  obtain ⟨hsh,hwid⟩ := g₂ hdist hfit
  norm_num at hw
  have hscale := mul_le_mul_of_nonneg_right (show η ≤ ρ/2 by linarith only [hρ,hη]) hh.le
  exact ⟨hprep hp hq hJ' hlip hprice g₁,hfit,hprice.1,hsh,
    hwid sm (by linarith only [hρ,hη]) hρ' he,hi.1,hQ,zero_lt_one.trans_le hB,
    hw.1.trans (by linarith only [hscale]),
    hτ,hb.trans_le sm.pos,hη,hρ,ht,hw.2,h₁,h₂,h₃,h₄⟩

end OracleCount.Penalised.Extreme.Fast.OuterUniform
