module
public import GridCounts.RatioCover
public import GridCounts.RatioGlobal
public import GridCounts.RatioWindows
public import GridCounts.RatioNormalize
public import GridCounts.CostGrid
import Mathlib.Tactic

/-! # The two global counts agree on the count scale

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 1.
There are four exceptional events. Two come from the window estimates,
one from Corollary 3, and one from its integrable remainder.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope
open SharpRisk

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ}
  {a : ℝ} {L : ℝ≥0} {G : ℕ → ℕ}

theorem reflected_count_close (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : SampleRegime cubeTime (fun n => G n)) (ha : a < 22/51)
    (hG : ∀ᶠ n : ℕ in atTop, (G n:ℝ) ≤ (n:ℝ)^a) :
    CountClose f (fun n => kernelPilot (b n)) G := by
  intro ε η hε hη
  have hsmall := step_grid_small hg (by linarith : a < 7/11) hG
  obtain ⟨δ,hδ,ζ,hζ,R,hR,hcover⟩ := ratio_cover hf hp hg hsmall
    hb.bandwidth.1 hb.bandwidth.2 (show 0 < ε/4 by positivity) (show 0 < η/4 by positivity)
  have hwin := ratio_windows hf hp hl hb hg ha hG (show 0 < R+1 by positivity)
    (half_pos hδ) hζ (show 0 < ε/12 by positivity) (show 0 < η/12 by positivity)
  filter_upwards [hcover,hwin,hg.root,hg.size] with n hn hw ht hgrid
  obtain ⟨k,m,p,v,w,hcomp,he,hc,hsep,hx,hstrip,hs,hleft⟩ := hn
  obtain ⟨ho,hp'⟩ := hw w hc hsep hx hstrip hs hleft
  obtain ⟨bad,_,hbad,err,hi,heint,hfits⟩ := hcomp
  let J := cubeTime n * ((G n:ℝ)/cubeTime n)^((1:ℝ)/5)
  have hJ : 0 < J := mul_pos ht (rpow_pos_of_pos (div_pos hgrid ht) _)
  let P := iidLaw (densLaw f) n
  have htail : P.real {X | ε/4*J ≤ |err X|} ≤ η/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < ε/4*J by positivity)
    exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun X => abs_nonneg (err X))
      hi.abs _).trans (heint.trans_eq (by unfold J; ring))
  have union {E F : Set (Fin n → ℝ)} {x y : ℝ} (hE : P.real E ≤ x) (hF : P.real F ≤ y) :
      P.real (E ∪ F) ≤ x+y :=
    (measureReal_union_le _ _).trans (add_le_add hE hF)
  refine (measureReal_mono ?_).trans
    ((union (union hbad htail) (union ho hp')).trans_eq (by ring))
  rintro X ⟨B,D,hB,hD,hlarge⟩
  by_contra hu
  simp only [mem_union,mem_ofPred_eq,not_or,not_le,not_not] at hu
  have hb' := hfits X hu.1.1 f (by simp) B hB
  have hd := hfits X hu.1.1 (kernelPilot (b n) X) (by simp) D hD
  have hbound := v.ratio_bound ht hgrid he hb' hd hu.2.1 hu.2.2
  change ε*J < |(occupied X D:ℝ) - occupied X B| at hlarge
  exact hlarge.not_ge (hbound.trans (by
    change 2*(3*(ε/12))*J + 2*|err X| ≤ ε*J
    linarith only [hu.1.2]))

end OracleCount.GridCone
