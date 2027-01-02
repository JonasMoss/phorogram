module
public import GridCounts.ConeSampleBlock
public import GridCounts.ConeHistogramTrial
import Mathlib.Tactic

/-! # Guard cost in physical coordinates

For oracle/notes/ratio-one-general.md, §3, Lemma 1. The guard parameter
depends only on the bounds of the density. There is no dependence on
the number of remote sites or on the position of the local origin.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

namespace SampleBlock
variable {A B m M : ℝ} {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
  {n : ℕ} (v : SampleBlock A B)

theorem guard_bound (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hn : 1/m ≤ (n:ℝ)*v.h) (κ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (poissonSample (densLaw f) n).real (v.trial f n κ R).guardFail ≤
      4*exp (-(m/(2*M))*(31+R/2)) := by
  have htail := density_guard_failure hf hm hl hu (by norm_num : (0:ℝ) < 1) v.pos v.centre
    (by simpa using hn) (a := v.x) (N := n) (S := v.grid)
    (by simpa [affineSite,loc] using v.in_support) v.finite v.anchors hR
    (U := Icc (-256-R) (257+R)) Subset.rfl
  have he : affineSite 0 1 v.x v.h = v.loc := by ext; simp [affineSite,loc]
  rw [he,sub_zero] at htail
  refine (measureReal_mono ?_).trans htail
  rintro b ⟨⟨_,i,_,_,hshape,_⟩,hbad⟩
  exact ⟨⟨_,hshape⟩,hbad⟩

structure Eligible (n : ℕ) (K R : ℝ) : Prop where
  left : A ≤ v.loc (-256-R)
  right : v.loc (257+R) ≤ B
  small : v.u ≤ 1/K
  many : K ≤ (n:ℝ)*v.h*v.u

variable {K R κ p : ℝ}

theorem Eligible.window_count {v : SampleBlock A B} (h : v.Eligible n K R) :
    K ≤ (n:ℝ)*v.h :=
  h.many.trans (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) v.pos.le)
    (v.fine.trans (by norm_num)))

theorem coarse_bound (hc : HistogramCoarse (densLaw f) f p κ K)
    (hK : 0 < K) {J : ℝ} (hj : K ≤ J) (hr : J ≤ R) (he : v.Eligible n J R) :
    let T := v.trial f n κ R
    0 < T.M ∧ 128*T.M ≤ T.N ∧ (poissonSample (densLaw f) n).real T.coarseᶜ ≤ 1-p := by
  have hle := mul_le_mul_of_nonneg_right (hj.trans hr) v.pos.le
  have ha : K*v.h ≤ v.x := by
    have h := he.left
    unfold loc at h
    linarith only [h,v.support.1,hle,v.pos]
  have hb : v.x+K*v.h ≤ 1 := by
    have h := he.right
    unfold loc at h
    linarith only [h,v.support.2,hle,v.pos]
  obtain ⟨h₁,h₂,h₃⟩ := hc v.pos ha hb (hj.trans he.window_count)
    (he.small.trans (one_div_le_one_div_of_le hK hj)) v.finite v.spike v.anchors v.in_support
  exact ⟨h₁,h₂,h₃ (Icc (-256-R) (257+R))⟩

end SampleBlock
end OracleCount.GridCone
