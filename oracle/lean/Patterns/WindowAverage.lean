module
public import Patterns.WindowProfile
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # The Brownian mean profile for an arbitrary menu

See oracle/notes/split-patterns.md, §2, Proposition 6. Work on continuous
paths. Each strict sublevel of the infimum is witnessed by a countable
family of trees, selected jointly in the path and threshold.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Real Grouping HaarRisk
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {η : ℝ}

private theorem rel_cont (t : PTree S) (x : ℝ) (f : Path → ℝ → ℝ)
    (hc : ∀ u, Continuous fun W => f W u) :
    Continuous fun W => rel t x (f W) := by
  induction t generalizing x f with
  | leaf => simp only [rel]; fun_prop
  | node i c ih =>
    simp only [rel]
    apply continuous_finsetSum
    intro j _
    apply continuous_const.mul
    exact ih j _ (fun W => child (S i) j (f W)) fun u =>
      continuous_const.mul ((hc _).sub (hc _))

/-- Countably many trees attain the infimum on every continuous path. -/
theorem countable_trees (S : ι → Pattern) (x : ℝ) :
    ∃ A : Set (PTree S), A.Countable ∧ ∀ (w : ℝ → ℝ), Continuous w → ∀ c, best S x w < c →
      ∃ t ∈ A, rel t x w < c := by
  let U (t : PTree S) := {z : Path × ℝ | rel t x z.1 < z.2}
  have op (t) : IsOpen (U t) := isOpen_lt
    ((rel_cont t x (fun W => W) (fun u => continuous_eval_const u)).comp continuous_fst)
    continuous_snd
  obtain ⟨A,ha,hA⟩ := TopologicalSpace.isOpen_iUnion_countable U op
  refine ⟨A,ha,fun w hw c hc => ?_⟩
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt hc
  have hit : (⟨w,hw⟩,c) ∈ ⋃ i ∈ A, U i := by
    rw [hA]
    exact mem_iUnion.mpr ⟨t,ht⟩
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hit
  exact ⟨i,hi,h⟩

/-- A product-measurable version agreeing on every continuous path.
The index set of the menu need not carry a measurable structure. -/
theorem version (S : ι → Pattern) (x : ℝ) :
    ∃ F : (ℝ → ℝ) → ℝ, Measurable F ∧ Integrable F pathLaw ∧
      ∀ w : ℝ → ℝ, Continuous w → F w = best S x w := by
  obtain ⟨A,ha,hA⟩ := countable_trees S x
  let B := insert PTree.leaf A
  have : Countable B := (ha.insert _).to_subtype
  let t₀ : B := ⟨.leaf,mem_insert _ _⟩
  have : Nonempty B := ⟨t₀⟩
  let F := fun w => ⨅ t : B, rel t.val x w
  have hm : Measurable F := Measurable.iInf fun t => rel_measurable t.val x
  have lb (w) : best S x w ≤ F w := le_ciInf fun t => best_le t.val x w
  have ub (w) (t : B) : F w ≤ rel t.val x w :=
    ciInf_le ⟨0,forall_mem_range.mpr fun i => rel_nonneg i.val x w⟩ t
  refine ⟨F,hm,?_,?_⟩
  · have h := path_clock.gaussian.hasGaussianLaw_eval 1
    have hi : Integrable (fun w : ℝ → ℝ => exp (2*x)/12 + exp (-x) * w 1 ^ 2) pathLaw :=
      (integrable_const _).add (h.memLp_two.integrable_sq.const_mul _)
    exact hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg ((best_nonneg S x w).trans (lb w))]
      exact ub w t₀)
  intro w hw
  refine le_antisymm ?_ (lb w)
  by_contra! lt
  obtain ⟨i,hi,h⟩ := hA w hw _ lt
  exact (ub w ⟨i,Or.inr hi⟩).not_gt h

def average (S : ι → Pattern) (x : ℝ) := ∫ W, best S x (canonical W) ∂wiener

theorem average_eq (S : ι → Pattern) (x : ℝ) :
    average S x = meanCost S motion wiener (exp x) := by
  unfold average meanCost
  simp_rw [fun W => optimum_eq S (path motion W) (exp_pos x),log_exp]
  rfl

theorem zoom_cont {w : ℝ → ℝ} (hw : Continuous w) (l r : ℝ) :
    Continuous (zoom 1 l r w) := by
  unfold zoom atTime whiteEnd
  fun_prop

theorem canonical_cont (W : Path) : Continuous (canonical W) := by
  rw [← canonical_eq]
  exact zoom_cont W.continuous _ _

theorem average_int (S : ι → Pattern) (x : ℝ) :
    Integrable (fun W => best S x (canonical W)) wiener := by
  obtain ⟨F,_,hi,h⟩ := version S x
  exact ((canonical_law.integrable_comp hi.aestronglyMeasurable).mpr hi).congr
    (ae_of_all _ fun W => h _ (canonical_cont W))

theorem child_average (S : ι → Pattern) (x : ℝ) (Q : Pattern) (j : Fin Q.k) :
    Integrable (fun W => best S x (child Q j (canonical W))) wiener ∧
    (∫ W, best S x (child Q j (canonical W)) ∂wiener) = average S x := by
  obtain ⟨F,hm,hi,h⟩ := version S x
  have law := (child_law Q j).comp canonical_law
  have e (W : Path) := h _ (show Continuous (child Q j (canonical W)) from
    zoom_cont (canonical_cont W) _ _)
  refine ⟨((law.integrable_comp hi.aestronglyMeasurable).mpr hi).congr (ae_of_all _ e),?_⟩
  unfold average
  simp_rw [fun W => (e W).symm,fun W => (h _ (canonical_cont W)).symm]
  have aux {f : Path → ℝ → ℝ} (hf : MeasurePreserving f wiener pathLaw) :
      (∫ W, F (f W) ∂wiener) = ∫ w, F w ∂pathLaw := by
    have hmap := integral_map hf.measurable.aemeasurable
      (show AEStronglyMeasurable F (wiener.map f) from hm.aestronglyMeasurable)
    rw [hf.map_eq] at hmap
    exact hmap.symm
  exact (aux law).trans (aux canonical_law).symm

/-- The mean formulation in §2 uses continuous Wiener paths. On finite
menus the stronger concentration statement Profile implies this one. -/
structure MeanProfile (S : ι → Pattern) (P : ℝ → ℝ) : Prop where
  cont : Continuous P
  periods : ∀ a ∈ AddSubgroup.closure (logSteps S), Function.Periodic P a
  limit : Tendsto (fun x => average S x - P x) atTop (𝓝 0)

theorem average_cut (i : ι) (x : ℝ) :
    average S x ≤ ∑ j, (S i).p j * average S (x+log ((S i).p j)) := by
  have hi (j : Fin (S i).k) :=
    (child_average S (x+log ((S i).p j)) (S i) j).1.const_mul ((S i).p j)
  refine (integral_mono (average_int S x) (integrable_finsetSum _ fun j _ => hi j)
    fun W => best_cut i x (canonical W)).trans_eq ?_
  rw [integral_finsetSum _ fun j _ => hi j]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_const_mul,(child_average S _ _ _).2]

theorem average_scale (S : ι → Pattern) (x y : ℝ) :
    average S y ≤ exp (2*|y-x|)*average S x := by
  unfold average
  rw [← integral_const_mul]
  exact integral_mono (average_int S y) ((average_int S x).const_mul _)
    fun W => best_scale S x y (canonical W)

theorem mean_exists [Nonempty ι] (h : Fine S η) : ∃ P, MeanProfile S P := by
  obtain ⟨P,hc,hp,ht,_⟩ := (h.renewal (g := average S) fun x i => average_cut i x).profile
    (fun x => integral_nonneg fun W => best_nonneg S x (canonical W)) (average_scale S)
  exact ⟨P,hc,hp,ht⟩

theorem average_nested (sub : range S ⊆ range T) (x : ℝ) : average T x ≤ average S x := by
  refine integral_mono (average_int T x) (average_int S x) fun W => ?_
  simpa only [optimum_eq _ _ (exp_pos x),log_exp,canonical] using
    (nested (w := path motion W) sub (exp_pos x))

theorem mean_of_profile [Finite ι] {P : ℝ → ℝ} (h : Profile S P) : MeanProfile S P := by
  refine ⟨h.cont,h.periods,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun x => abs_nonneg _) (fun x => ?_) h.limit
  have hi := norm_integral_le_integral_norm (μ := pathLaw)
    (fun w => best S x w-P x)
  rw [integral_sub (best_int S _) (integrable_const _),integral_const,probReal_univ,one_smul] at hi
  rw [average_eq,mean_eq_risk S (exp_pos x),log_exp]
  exact hi

theorem MeanProfile.compare {P Q : ℝ → ℝ} (h : MeanProfile S P) (g : MeanProfile T Q)
    {d : ℝ} (hd : 0 < d) (hp : Function.Periodic P d) (hq : Function.Periodic Q d)
    {c : ℝ} (le : ∀ᶠ x in atTop, average T x ≤ average S x - c) (t : ℝ) :
    Q t ≤ P t - c := by
  have tend : Tendsto (fun n : ℕ => t+n*d) atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
  have diff := (h.limit.sub g.limit).comp tend
  have hb : c - P t + Q t ≤ 0-0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds diff ?_
    filter_upwards [tend.eventually le] with n hn
    simp only [Function.comp_apply,hp.nat_mul n t,hq.nat_mul n t]
    linarith
  linarith

#print axioms mean_exists
#print axioms mean_of_profile

end OracleCount.Patterns.Window
