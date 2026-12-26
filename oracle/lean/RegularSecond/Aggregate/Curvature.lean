module

public import RegularSecond.Aggregate.Remainder

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

/-- Retain curvature on the whole menu, paying for the exceptional samples
with an integrable remainder. -/
theorem menu_curvature (hf : UnitDensity f f') :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∃ Z, Remainder f Z ∧
      ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X → ∀ m ∈ menu n,
        floorRisk f' n + δ * gap f' n m ≤ lossAt f m X + D * unitScale f f' n + Z ⟨n,X⟩ := by
  obtain ⟨c,B,C,D,δ,hd,_,hc,hD,hP,hL⟩ := loss_curvature (noise_facts f f' hf).1 hf
  obtain ⟨Y,hy,h⟩ := rare hf.toUnitH1.isProbability_sample (fun d => ¬ Tame f c B C d.X) hc.le hP
  let A := slopeEnergy f'
  have ha : 0 < A := hf.nonuniform
  let K := (1+δ)*(1+A)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨δ,D,hd,hD,_,hy.scale hk,?_⟩
  filter_upwards [hL, menu_pos, menu_le, eventually_ge_atTop 1, unitScale_pos hf.toUnitH1]
    with n hl hp hn hn1 hs X hx m hm
  have hm1 := hp m hm
  by_cases ht : Tame f c B C X
  · linarith only [hl X hx ht m hm1, mul_nonneg hk (hy.1 ⟨n,X⟩)]
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hu : smoothRisk f' n m ≤ 1+A := by
    unfold smoothRisk
    exact add_le_add ((div_le_one hn0).mpr (by exact_mod_cast hn m hm))
      (div_le_self ha.le (by nlinarith))
  have hg := gap_nonneg ha hn1 (Nat.cast_pos.mpr hm1 : (0:ℝ) < m)
  have hf0 : 0 ≤ floorRisk f' n := by unfold floorRisk bestCount; positivity
  have hv : gap f' n m ≤ 1+A := (sub_le_self _ hf0).trans hu
  have hw := mul_le_mul_of_nonneg_left (h ⟨n,X⟩ ht) hk
  have h0 : floorRisk f' n ≤ 1+A := by unfold gap at hg; linarith
  dsimp only [K] at hw ⊢
  linarith only [hw, h0, mul_le_mul_of_nonneg_left hv hd.le, mul_pos hD hs,
    show 0 ≤ lossAt f m X from loss_nonneg _ _ _ _]

/-- Sufficient control of the score at its minimizer, relative to the rounded
continuous optimum. Only a fixed small fraction of the gap is needed. -/
def Tracks (f f' : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop,
    ∀ᵐ X ∂sampleLaw f n, ∀ m, Wins X m →
      lossAt f m X ≤ lossAt f ⌈bestCount f' n⌉₊ X +
        η * (gap f' n m + gap f' n ⌈bestCount f' n⌉₊) + Y ⟨n,X⟩

theorem tracked_loss (hf : UnitDensity f f') (ht : Tracks f f') :
    ∃ D : ℝ, 0 < D ∧ ∃ Z, Remainder f Z ∧ ∀ᶠ n : ℕ in atTop,
      ∀ᵐ X ∂sampleLaw f n, ∀ m, Wins X m →
        lossAt f m X ≤ 2 * lossAt f ⌈bestCount f' n⌉₊ X - floorRisk f' n +
          D * unitScale f f' n + Z ⟨n,X⟩ := by
  obtain ⟨δ,D,hd,hD,Z,hz,hl⟩ := menu_curvature hf
  obtain ⟨Y,hy,h⟩ := ht (δ/2) (by positivity)
  have ha := hf.nonuniform
  refine ⟨D+1, by positivity, _, hz.add (hy.scale (by norm_num : (0:ℝ) ≤ 2)), ?_⟩
  filter_upwards [hl, h, ceil_facts ha, small_scale hf.toUnitH1 (δ*4) one_pos,
    (tendsto_bestCount ha).eventually_ge_atTop 1, eventually_ge_atTop 1]
    with n h1 h2 hc hs hm hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  let M := bestCount f' n
  have h4 : 4 / (M*n) ≤ 4 * (√M / n) := by
    calc _ ≤ 4 / (1 * (n:ℝ)) := by gcongr
         _ = 4 * (1/(n:ℝ)) := by ring
         _ ≤ _ := by gcongr; exact Real.one_le_sqrt.mpr hm
  have hk : δ * gap f' n ⌈M⌉₊ ≤ unitScale f f' n := by
    exact (mul_le_mul_of_nonneg_left (hc.2.trans h4) hd.le).trans (by
      rw [← mul_assoc]; simpa only [one_mul] using hs)
  filter_upwards [h2, hf.toUnitH1.ae_mem n] with X hx hi m hw
  unfold M at hk
  linarith only [hx m hw, h1 X hi m hw.1, hk]

end OracleCount.RegularSecond.Aggregate
