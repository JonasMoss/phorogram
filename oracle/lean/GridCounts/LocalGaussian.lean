module
public import GridCounts.LocalScores
public import GridCounts.LocalGaussianSlide
public import GridCounts.LocalCutoff
public import GridCounts.LocalShift
import Mathlib.Tactic

/-! # A finite error bound for the two cutoff Gaussian slopes

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Windows can be
any measurable subsets of the indicated neighborhoods. The constants
work for all such pairs and for every choice of the two cutoffs.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Half the cutoff parameter suffices as a margin and separation.
This leaves room for an auxiliary empty window even at the midpoint. -/
structure SeparatedWindows (ζ r x y : ℝ) (A B : Set ℝ) : Prop where
  left : x ∈ Icc (ζ/2) (1-ζ/2)
  right : y ∈ Icc (ζ/2) (1-ζ/2)
  apart : ζ/2 ≤ |x-y|
  measA : MeasurableSet A
  measB : MeasurableSet B
  inA : ∀ t ∈ A, |x-t| ≤ r
  inB : ∀ t ∈ B, |y-t| ≤ r

def cutSlope (χ : ℝ → ℝ) (b x : ℝ) {n : ℕ} (X : Fin n → ℝ) :=
  (∑ i, localGaussianScore χ b x (X i)) / (n*b^2)

def cutSlopes (χ ψ : ℝ → ℝ) (b x y : ℝ) {n : ℕ} (X : Fin n → ℝ) : ScorePair :=
  (cutSlope χ b x X, cutSlope ψ b y X)

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]

theorem gaussian_local_bound (hf : ContinuousOn f (Icc 0 1))
    (hf' : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t) :
    ∃ D c d : ℝ, 0 < D ∧ 0 < c ∧ 0 < d ∧ ∀ {n : ℕ} {ζ R T b x y : ℝ} {A B : Set ℝ}
      {χ ψ : ℝ → ℝ}, 0 < n → 0 ≤ R → 0 < T → 0 < b → b < ζ/4 → R/T < b/4 →
      4*D*R/T ≤ 1/2 → SeparatedWindows ζ (R/T) x y A B →
      LocalCutoff ζ x χ → LocalCutoff ζ y ψ →
      idealGap (densLaw f) n A B (cutSlopes χ ψ b x y)
        (localError n (4*D*R/T) (c*b) d (R/(T*b)) (2*D*b)) := by
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf
  obtain ⟨c,d,hc,hd,hslide⟩ := gaussian_score_slides (hf' u hu)
  have hD := hf' v hv
  refine ⟨f v,c,d,hD,hc,hd,?_⟩
  intro n ζ R T b x y A B χ ψ hn hR hT hb hbζ hr hp w hx hy
  obtain ⟨hab,hp',hdom,hsx,hsy,hxB,hyA,hx1,hy0,hy1,hx0⟩ :=
    local_geometry hD.le (fun t ht => hmax ht) w.left w.right w.apart hb hbζ
      (div_nonneg hR hT.le) hr w.inA w.inB hx.near hx.far hy.near hy.far
  have hU := w.measA.union w.measB
  have hhalf := hp'.trans hp
  have hlt : (densLaw f).real (A ∪ B) < 1 := by linarith
  have hs := hslide (χ := χ) (ψ := ψ) hf (fun _ ht => hmin ht) hU hlt hb hsx hsy
    (fun t ht => ⟨hx1 t ht, hy0 t ht⟩) (fun t ht => ⟨hy1 t ht, hx0 t ht⟩)
  obtain ⟨hm1,he1⟩ := localGaussianScore_outside_moment hD.le hdom hU hhalf hb hx.meas hx.bound x
  obtain ⟨hm2,he2⟩ := localGaussianScore_outside_moment hD.le hdom hU hhalf hb hy.meas hy.bound y
  have hm := (measurable_localGaussianScore hx.meas b x).prodMk
    (measurable_localGaussianScore hy.meas b y)
  have h := local_scores hn (mul_pos hc hb) hd w.measA w.measB hab hlt hm hs
    (localGaussianScore_le hR hT hb hx.bound hxB w.inA)
    (fun t ht => localGaussianScore_le hR hT hb hy.bound hyA w.inB t (Or.symm ht))
    hm1 hm2 he1 he2
  let g := fun s : ScorePair => (s.1 / (n*b^2), s.2 / (n*b^2))
  have h' := h.map (measurable_scoreSum hm _) (g := g) (by unfold g; fun_prop)
  have eq : g ∘ scoreSum (fun t => (localGaussianScore χ b x t,localGaussianScore ψ b y t))
      (Finset.univ : Finset (Fin n)) = cutSlopes χ ψ b x y := by
    funext X
    simp [g,cutSlopes,cutSlope,scoreSum,Prod.fst_sum,Prod.snd_sum]
  rw [eq] at h'
  exact fun E hE => (h' E hE).trans (localError_mono hd.le (by positivity) hp')

end OracleCount.GridCone
