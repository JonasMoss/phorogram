module
public import Patterns.WindowMean
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # The old optimum on disjoint intervals

See oracle/notes/split-patterns.md, section 7.1. Affine rescaling
preserves the entire tree menu. For the lower tail we need joint
independence of the child optima, including patterns of arity above two.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open scoped NNReal Topology

variable {ι : Type} {S : ι → Pattern} {l r L : ℝ} {w v : ℝ → ℝ}

def localOpt (S : ι → Pattern) (L l r : ℝ) (w : ℝ → ℝ) :=
  ⨅ t : PTree S, t.fold (bill L w) l r

theorem local_nonneg (hL : 0 < L) : 0 ≤ localOpt S L l r w :=
  le_ciInf fun t => Grouping.cost_nonneg hL t _ _

theorem local_le (hL : 0 < L) (t : PTree S) :
    localOpt S L l r w ≤ t.fold (bill L w) l r :=
  ciInf_le ⟨0,forall_mem_range.mpr fun t => Grouping.cost_nonneg hL t _ _⟩ t

theorem local_measurable [Finite ι] (S : ι → Pattern) (L l r : ℝ) :
    Measurable (localOpt S L l r) := by
  let : Countable (PTree S) := trees_countable
  apply Measurable.iInf
  intro t
  induction t generalizing l r with
  | leaf =>
    change Measurable (fun w : ℝ → ℝ => bill L w l r)
    unfold bill
    fun_prop
  | node i c ih =>
    simp only [PTree.fold]
    exact Finset.measurable_fun_sum _ fun j _ => ih j _ _

theorem affine_knot (Q : Pattern) (a d x y : ℝ) (n : ℕ) :
    Q.knot (a+d*x) (a+d*y) n = a+d*Q.knot x y n := by
  unfold Pattern.knot
  ring

theorem scale_tree (t : PTree S) (L a : ℝ) {d : ℝ} (hd : 0 < d)
    (h : ∀ x ∈ Icc (0:ℝ) 1, w (a+d*x) - w a = √d * v x)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) :
    t.fold (bill L w) (a+d*l) (a+d*r) = d * t.fold (bill (L*d) v) l r := by
  induction t generalizing l r with
  | leaf =>
    have hx : w (a+d*r) - w (a+d*l) = √d * (v r-v l) := by
      rw [mul_sub,← h r ⟨hl.trans hlr.le,hr⟩,← h l ⟨hl,hlr.le.trans hr⟩]
      ring
    simp only [PTree.fold,bill,hx,mul_pow,sq_sqrt hd.le,
      show a+d*r-(a+d*l) = d*(r-l) by ring, abs_mul, abs_of_pos hd]
    by_cases hL : L = 0
    · simp [hL]
    have hh : 0 < |r-l| := abs_pos.mpr (sub_pos.mpr hlr).ne'
    field_simp
  | node i c ih =>
    simp only [PTree.fold,affine_knot,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => ih j (hl.trans ((S i).le_knot hlr.le _))
      (((S i).knot_le hlr.le j.isLt).trans hr) ((S i).knot_lt hlr j)

theorem scale_opt (S : ι → Pattern) (L : ℝ) (hlr : l < r)
    (h : ∀ x ∈ Icc (0:ℝ) 1, w (l+(r-l)*x) - w l = √(r-l) * v x) :
    localOpt S L l r w = (r-l) * optimum S (L*(r-l)) v := by
  unfold localOpt optimum
  rw [Real.mul_iInf_of_nonneg (sub_pos.mpr hlr).le]
  apply iInf_congr
  intro t
  simpa only [mul_zero,add_zero,mul_one,add_sub_cancel] using
    scale_tree t L l (sub_pos.mpr hlr) h le_rfl le_rfl zero_lt_one

def restrictInc (l r : ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  w (min r (max l x)) - w l

theorem local_restrict (S : ι → Pattern) (L : ℝ) (hlr : l < r) (w : ℝ → ℝ) :
    localOpt S L l r (restrictInc l r w) = localOpt S L l r w := by
  apply iInf_congr
  intro t
  have eq (e) (he : e ∈ t.bins l r) :
      bill L (restrictInc l r w) e.1 e.2 = bill L w e.1 e.2 := by
    obtain ⟨h₁,h₂,h₃⟩ := t.inside hlr he
    simp only [bill,restrictInc,max_eq_right h₁,max_eq_right (h₁.trans h₂.le),
      min_eq_right h₃,min_eq_right (h₂.le.trans h₃), sub_sub_sub_cancel_right]
  exact le_antisymm (t.fold_order fun e he => (eq e he).le)
    (t.fold_order fun e he => (eq e he).ge)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure μ]

/-- All the increments within each of a finite collection of disjoint
intervals, with a common left endpoint subtracted within each interval. -/
theorem pieces_indep {J : Type} [LinearOrder J] (hB : IsPreBrownianReal B μ)
    {a b : J → ℝ} (hw : ∀ j, a j < b j) (hs : ∀ i j, i < j → b i ≤ a j) :
    iIndepFun (fun j ω => restrictInc (a j) (b j) (path B ω)) μ := by
  let T := fun j x => (min (b j) (max (a j) x)).toNNReal
  let X := fun j x => B (T j x) - B (a j).toNNReal
  have hg : IsGaussianProcess (fun p : (j : J) × ℝ => X p.1 p.2) μ := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    intro p
    let u := (a p.1).toNNReal
    let v := T p.1 p.2
    exact ⟨{u,v},
      { toFun x := x ⟨v,by simp⟩ - x ⟨u,by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [mul_sub] }, by simp [u,v,X]⟩
  have zero (i j : J) (h : i < j) (x y : ℝ) : cov[X i x, X j y; μ] = 0 := by
    have h₁ : T i x ≤ (a j).toNNReal :=
      Real.toNNReal_mono ((min_le_left _ _).trans (hs i j h))
    have h₂ : (a j).toNNReal ≤ T j y :=
      Real.toNNReal_mono (le_min (hw j).le (le_max_left _ _))
    have h₃ := Real.toNNReal_mono ((hw i).le.trans (hs i j h))
    unfold X
    rw [covariance_sub_sub]
    · simp only [hB.covariance_eval,min_eq_left h₁,min_eq_left h₃,
        min_eq_left (h₁.trans h₂),min_eq_left (h₃.trans h₂)]
      ring
    all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
  apply hg.iIndepFun_of_covariance_eq_zero (X := X)
    (fun _ _ => (hB.aemeasurable _).sub (hB.aemeasurable _))
  intro i j hij x y
  rcases lt_or_gt_of_ne hij with h|h
  · exact zero i j h x y
  · rw [covariance_comm]
    exact zero j i h y x

theorem optima_indep [Finite ι] (S : ι → Pattern) (L : ℝ)
    {J : Type} [LinearOrder J] (hB : IsPreBrownianReal B μ)
    {a b : J → ℝ} (hw : ∀ j, a j < b j) (hs : ∀ i j, i < j → b i ≤ a j) :
    iIndepFun (fun j ω => localOpt S L (a j) (b j) (path B ω)) μ := by
  have h := (pieces_indep hB hw hs).comp
    (fun j => localOpt S L (a j) (b j)) (fun j => local_measurable _ _ _ _)
  simpa only [Function.comp_def,local_restrict S L (hw _)] using h

#print axioms scale_opt
#print axioms optima_indep

end OracleCount.Patterns.Window
