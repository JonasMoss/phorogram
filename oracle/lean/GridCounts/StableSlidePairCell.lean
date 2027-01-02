module
public import GridCounts.StableSlideFlag
public import GridCounts.StableSlideGrid
public import GridCounts.StableSlideDrift
import Mathlib.Tactic

/-! # A test interval with room for a group of knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Allow an extra length B for the distance between the two endpoints.
It suffices to keep B below a quarter of the cell length.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def pairGridFlag {u : ℝ} (hu : 0 < u) (r D γ b L g B : ℝ) (n : ℕ)
    (v : (ℝ → ℝ) → ℤ) : Set (Path × Path) :=
  let h := n*g
  slideFlag (latticeSites 0 u) r D γ b (b+L-(4*h+B)) (4*h+B) (b+3*h) (slideOffsets b g n)
    (slideSites hu (b+2*h) (b+3*h+B)) (slideSites hu (b+2*h) (b+4*h+B)) v

variable {u D γ b L r g A B : ℝ} {m n f : ℕ} {v : (ℝ → ℝ) → ℤ}

theorem measurableSet_pairGridFlag (hu : 0 < u) (hD : 0 < D) (hv : Measurable v) :
    MeasurableSet (pairGridFlag hu r D γ b L g B n v) :=
  measurableSet_slideFlag (sampleSites_finite _ _ _ hu) hD hv

theorem pairGridFlag_bound (hu : 0 < u) (hD : 0 < D) (hb : 0 ≤ b) (hr : b+L ≤ r)
    (hg : 0 < g) (hm : g = m*u) (hn : 0 < n)
    (hB : 0 ≤ B) (hL : 16*(n*g)+B ≤ L) (hd : 8*(n*g) ≤ D) (hγ : 32*γ < D^2*g) (hv : Measurable v) :
    n*lineLaw.real (pairGridFlag hu r D γ b L g B n v) ≤
      2*exp 1 * lineLaw.real {w | slideHit (latticeSites 0 u) r b (b+L) γ w} := by
  have h := (slide_grid_pair hu hD hb hr hg hm hn hB hL hd hγ).flag_bound
    (sampleSites_finite _ _ _ hu) hv
  rw [slideOffsets_card hg,sub_add_cancel] at h
  exact h

theorem pairGridFlag_of_conflict (hu : 0 < u) (hD : 0 < D) (hb : 0 ≤ b) (hr : b+L ≤ r)
    (hg : 0 < g) (hm : g = m*u) (hn : 0 < n)
    (hB : B = f*(n*g)) (hB' : B ≤ L/4)
    (hA : 1 ≤ A) (hsmall : 1024*A^2*(n*g) ≤ L) (hd : 8*(n*g) ≤ D) (hγ : 32*γ < D^2*g)
    (hb' : b ∈ latticeSites 0 u) (hL' : b+L ∈ latticeSites 0 u) {w : Path × Path}
    (hv : |slideDir D (v (outsideTrace b (b+L) w))| * √L ≤ 1)
    (hgood : ¬cellOsc u b L A (linePath w))
    (hco : pairConflict (latticeSites 0 u) r D γ b (b+L)
      (slideSites hu (b+2*(n*g)) (b+3*(n*g)+B)) v w) :
    w ∈ pairGridFlag hu r D γ b L g B n v := by
  have hh : 0 < n*g := by positivity
  have hB₀ : 0 ≤ B := by rw [hB]; positivity
  have hL : 16*(n*g)+B ≤ L := by
    linarith only [hB',hsmall,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hA) hh.le,hh]
  refine (slide_grid_pair hu hD hb hr hg hm hn hB₀ hL hd hγ).pair_flag (sampleSites_finite _ _ _ hu)
    (by rw [sub_add_cancel]; exact hco) ?_
  intro a ha
  obtain ⟨ha₁,ha₂,ha₃⟩ := slideOffsets_mem hg ha
  have ha' : a ∈ latticeSites 0 u := by
    obtain ⟨i,rfl⟩ := ha₃
    obtain ⟨j,rfl⟩ := hb'
    refine ⟨j+i*m,?_⟩
    rw [hm]
    push_cast
    ring
  have ha'' : a+(4*(n*g)+B) ∈ latticeSites 0 u := by
    obtain ⟨j,rfl⟩ := ha'
    refine ⟨j+(4+f)*n*(m:ℤ),?_⟩
    rw [hB,hm]
    push_cast
    ring
  refine slide_drift_pair hb (by linarith only [hL,hh,hB₀]) hA hh hsmall ?_ ?_ ?_
    (by positivity) ?_ ?_
    hL' ha' ha'' ?_ hgood
  all_goals first | (rw [sub_add_cancel]; exact hv) | linarith only [ha₁,ha₂,hL,hh,hB',hB₀]

end OracleCount.GridCone
