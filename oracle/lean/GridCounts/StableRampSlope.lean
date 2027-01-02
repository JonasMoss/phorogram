module
public import GridCounts.StableRampWindow
import Mathlib.Tactic

/-! # Slope agreement on matched long bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Subtract the two gaps at points a margin inside the long rival bin. Both matched bins are straight there. The resulting slope bound is in the same units as the endpoint tolerance.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r H b D : ℝ} {W : ℝ → ℝ} {x y : ℕ → ℝ} {j m v k c f : ℕ}

theorem Route.ramp_overlap (hx : Route S 0 r x j) (hy : Route S 0 r y m)
    (hv : v < j) (hk : k < m) (hb : 0 < b) (hD : 4*b ≤ D)
    (hw : D ≤ y (k+1)-y k) (hl : |x v-y k| ≤ b) (hr : |x (v+1)-y (k+1)| ≤ b)
    (hh : ∀ p ∈ Icc (y k) (y (k+1)), |rampHeight W x j p - rampHeight W y m p| ≤ H) :
    D*|edgeSlope W (x v) (x (v+1)) - edgeSlope W (y k) (y (k+1))| ≤ 4*H := by
  let p := y k+b
  let q := y (k+1)-b
  have h : D/2 ≤ q-p := by unfold p q; linarith only [hw,hD]
  have hpq : p ≤ q := by linarith only [hb,hD,h]
  have hp : y k ≤ p := le_add_of_nonneg_right hb.le
  have hq : q ≤ y (k+1) := sub_le_self _ hb.le
  have hp' : x v ≤ p := by unfold p; linarith only [(abs_le.mp hl).2]
  have hq' : q ≤ x (v+1) := by unfold q; linarith only [(abs_le.mp hr).1]
  let s := edgeSlope W (x v) (x (v+1)) - edgeSlope W (y k) (y (k+1))
  let g := fun a => rampHeight W x j a - rampHeight W y m a
  have he : (q-p)*s = g q - g p := by
    unfold s g
    linarith only [hx.rampHeight_bin W hv hp' (hpq.trans hq'),
      hx.rampHeight_bin W hv (hp'.trans hpq) hq',
      hy.rampHeight_bin W hk hp (hpq.trans hq),hy.rampHeight_bin W hk (hp.trans hpq) hq]
  have he' : (q-p)*|s| ≤ H+H := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hpq),← abs_mul,he]
    exact (abs_sub _ _).trans (add_le_add (hh q ⟨hp.trans hpq,hq⟩) (hh p ⟨hp,hpq.trans hq⟩))
  change D*|s| ≤ _
  linarith only [he',mul_le_mul_of_nonneg_right h (abs_nonneg s)]

theorem rampFit.slope (hg : rampFit W H D b x j y m c f)
    (hx : Route S 0 r x j) (hy : Route S 0 r y m) (hf : f ≤ m)
    (hb : 0 < b) (hD : 4*b ≤ D) (hH : 8*H ≤ b*D)
    (hc : c ≤ k) (hk : k < f) (hw : D ≤ y (k+1)-y k) :
    ∃ v < j, |x v-y k| ≤ b ∧ |x (v+1)-y (k+1)| ≤ b ∧
      |edgeSlope W (x v) (x (v+1)) - edgeSlope W (y k) (y (k+1))| ≤ b/2 := by
  obtain ⟨v,hv,hl,hr⟩ := hg.2.1 k hc hk hw
  refine ⟨v,hv,hl,hr,?_⟩
  have hkm := hk.trans_le hf
  have he := hx.ramp_overlap hy hv hkm hb hD hw hl hr fun p hp =>
    hg.1 p ⟨(hy.mono.monotoneOn (hc.trans hkm.le) hkm.le hc).trans hp.1,
      hp.2.trans (hy.mono.monotoneOn hkm hf hk)⟩
  apply le_of_mul_le_mul_left _ (by linarith only [hD,hb] : 0 < D)
  linarith only [he,hH]

end OracleCount.GridCone
