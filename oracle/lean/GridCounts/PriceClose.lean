module
public import GridCounts.PriceCover
public import GridCounts.PriceGlobal
public import GridCounts.PriceWindows
public import GridCounts.RatioNormalize
import Mathlib.Tactic

/-! # Agreement of global counts under a bound on the reference spread

For oracle/notes/ratio-one-general.md §5, conclusion of Theorem 2.
Allow one fifth of the target error for the spread and two fifths each
for window accuracy and the common cover remainder. Each probability
bound is simultaneous over all minimizers.
-/

open Real Set MeasureTheory Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope SharpRisk

theorem price_count_close {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {b : ℕ → ℝ}
    {a : ℝ} {L : ℝ≥0} {G : ℕ → ℕ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u)
    (hl : LipschitzOnWith L (derivWithin f (Icc 0 1)) (Icc 0 1))
    (hb : FifthRange b) (hg : SampleRegime cubeTime (fun n => G n)) (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, (G n:ℝ) ≤ (n:ℝ)^a)
    (hspread : PriceSpread f (fun n => G n)) :
    CountClose f (fun n => kernelPilot (b n)) G := by
  intro ε η hε hη
  have hε' : 0 < ε/5 := by positivity
  have hη' : 0 < η/4 := by positivity
  obtain ⟨δ,hδ,ζ,hζ,R,hR,h,hh,hcover⟩ := price_cover hf hp hg (step_grid_small hg ha hG)
    hb.bandwidth.1 hb.bandwidth.2 hspread hε' hη'
  have hwin := price_windows hf hp hl hb hg ha hG (show 0 < R+1 by positivity)
    (half_pos hδ) hζ hh hε' hη'
  filter_upwards [hcover,hwin,hg.root,hg.size] with n hn hw ht hgrid
  obtain ⟨⟨k,m,p,v,w,hcomp,he,hc,hsep,hx,hstrip,hs,hleft⟩,hsp⟩ := hn
  obtain ⟨ho,hp'⟩ := hw w hc hsep hx hstrip hs hleft
  have hcard := window_card ht hR v.ordered
    (fun i => (v.W i).lower.trans (v.W i).left)
    (fun i => (v.W i).right.trans (v.W i).upper) (fun i => (v.W i).width)
  have hsum := price_spread_sum (w := w) hR hε' hcard (fun i => hsp (w i)
    ⟨hζ.trans_le (hx i).1,(hx i).2.trans_lt (sub_lt_self _ hζ)⟩ (hs i))
  have hscaled := mul_le_mul_of_nonneg_left hsum (rpow_pos_of_pos (div_pos hgrid ht) ((1:ℝ)/5)).le
  obtain ⟨bad,_,hbad,err,hi,heint,hfits⟩ := hcomp
  let J := cubeTime n * ((G n:ℝ)/cubeTime n)^((1:ℝ)/5)
  have hJ : 0 < J := mul_pos ht (rpow_pos_of_pos (div_pos hgrid ht) _)
  let P := iidLaw (densLaw f) n
  have htail : P.real {X | ε/5*J ≤ |err X|} ≤ η/4 := by
    apply le_of_mul_le_mul_left _ (mul_pos hε' hJ)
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
  have hbound := v.price_bound ht hgrid he hb' hd hu.2.1 hu.2.2
  have herr : |err X| < ε/5*J := hu.1.2
  unfold J at herr
  exact hlarge.not_ge (hbound.trans (by linarith only [hscaled,herr]))

end OracleCount.GridCone
