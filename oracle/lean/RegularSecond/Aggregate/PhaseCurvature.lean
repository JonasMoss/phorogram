module

public import RegularSecond.Aggregate.PhaseKernel

/-! # Risk and loss of shifted grids, near the best count and far from it -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate
open Anchored LineSpline

namespace Phases

variable {f v f' : ℝ → ℝ} {C : ℝ}

open LineFormula

variable (hf : LineH1 univ f f') (hs : HalfSmooth univ f')
  (D : LineSpline.Dens univ f v C) (hv : v =ᵐ[volume] f')

include hf D hv

theorem far_bound (a : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, LowAt a f X → ∀ m ∈ menu n,
      ¬ CloseTo (LineSpline.pr v) n m →
        floorRisk (LineSpline.pr v) n + gap (LineSpline.pr v) n m / 2 ≤
          loss f (1/m) (a m) X := by
  let A := slopeEnergy (LineSpline.pr v)
  have ha : 0 < A := D.energy_pos
  obtain ⟨d,hd,_,hu⟩ := hf.bias_limit domain (by positivity : 0 < A/240)
  filter_upwards [menu_ge (by norm_num : (1/4:ℝ) < 1/3) 1,
    menu_ge (by norm_num : (0:ℝ) < 1/3) (1/d), menu_le, menu_pos,
    eventually_gt_atTop 0] with n h1 h2 h3 hp hn X hx m hm hfar
  have hm' : (0:ℝ) < m := by exact_mod_cast hp m hm
  have hl := hx m (by simpa using h1 m hm) ((h3 m hm).trans (Nat.le_self_pow two_ne_zero n))
  have hmd : 1/(m:ℝ) ≤ d := (div_le_iff₀ hm').mpr (by
    rw [mul_comm]; exact (div_le_iff₀ hd).mp (by simpa using h2 m hm))
  have hb := (abs_le.mp (hu _ (a m) ⟨by positivity, Or.inl rfl⟩ hmd)).1
  rw [← LineSpline.sq_congr hv, ← pr_energy, div_pow, one_pow] at hb
  have hg := gap_far D.energy_pos hn hm' (not_le.mp hfar)
  have ht : 0 ≤ (m:ℝ)/n := by positivity
  unfold A at hb
  unfold gap smoothRisk at hg ⊢
  have hq : 0 ≤ slopeEnergy (LineSpline.pr v) / (m:ℝ)^2 := by
    exact div_nonneg D.energy_pos.le (sq_nonneg _)
  have hu' : slopeEnergy (LineSpline.pr v) / (12 * (m:ℝ)^2) =
      slopeEnergy (LineSpline.pr v) / (m:ℝ)^2 / 12 := by field_simp
  rw [hu'] at hg ⊢
  simp only [mul_one_div, div_right_comm (slopeEnergy (LineSpline.pr v)) (12:ℝ),
    div_right_comm (slopeEnergy (LineSpline.pr v)) (240:ℝ)] at hb
  linarith only [hl,hb,hg,ht,hq]

include hs

theorem near_risk {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m, CloseTo (LineSpline.pr v) n m → ∀ b : ℝ,
      |risk f n (1/m) b - smoothRisk (LineSpline.pr v) n m| ≤ ε * lineScale f v n := by
  obtain ⟨W,_,hw⟩ := hf.risk_half domain hs
  filter_upwards [hw, hf.err_small domain W he, eventually_gt_atTop 0]
    with n h1 h2 hn m hm b
  have hp : (0:ℝ) < m := by exact_mod_cast CloseTo.pos D.energy_pos hn hm
  have h3 := h1 (1/m) b ⟨by positivity,Or.inl rfl⟩
  rw [one_div_one_div] at h3
  rw [CloseTo,pr_count,LineSpline.count_congr hv] at hm
  have he : smooth (lineCount f' n) n m = smoothRisk (LineSpline.pr v) n m := by
    rw [smooth, smoothRisk, hf.count_cube domain, pr_energy, LineSpline.sq_congr hv]
    congr 1
    field_simp
    ring
  rw [he] at h3
  rw [scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv]
  exact (h3 hm).trans h2

omit hs in
theorem near_deviation (a : ℕ → ℝ) :
    ∃ B > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, sampleLaw f n
      {X | ¬ ∀ m, CloseTo (LineSpline.pr v) n m →
        risk f n (1/m) (a m) - loss f (1/m) (a m) X ≤ B * lineScale f v n} ≤
          ENNReal.ofReal (K/n) := by
  obtain ⟨B,hb,K,hk,h⟩ := hf.menu_crude_at domain a
  refine ⟨B,hb,K,hk,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn h0
  apply le_trans _ hn
  apply measure_mono
  intro X hx
  by_contra hbad
  apply hx
  intro m hm
  have hp := CloseTo.pos D.energy_pos h0 hm
  obtain ⟨h1,h2⟩ := abs_le.mp (show |(m:ℝ)-bestCount (LineSpline.pr v) n| ≤ _ from hm)
  rw [pr_count, LineSpline.count_congr hv] at h1 h2
  rw [scale_congr (Filter.EventuallyEq.rfl : f =ᵐ[volume] f) hv]
  by_contra! hlt
  exact hbad ⟨m,hp,by linarith,by linarith,hlt⟩

end Phases
end OracleCount.RegularSecond.Aggregate
