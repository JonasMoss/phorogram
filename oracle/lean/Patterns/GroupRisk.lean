module
public import Patterns.Group
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # A split missing at the root need not lower the profile

See oracle/notes/split-patterns.md, section 6. Couple all partitions by a
single Brownian motion on the unit interval, scaling the bill by length.
-/

noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Grouping
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

variable {ι : Type} {S : ι → Pattern}

/-- Bounded-depth trees, used only for measurability. -/
private def layer (S : ι → Pattern) : ℕ → Set (PTree S)
  | 0 => {.leaf}
  | n+1 => insert .leaf (⋃ i, PTree.node i '' {c | ∀ j, c j ∈ layer S n})

private theorem trees_countable [Finite ι] : Countable (PTree S) := by
  have hc (n : ℕ) : (layer S n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih =>
      rw [layer]
      exact (countable_iUnion fun i =>
        (countable_pi (s := fun _ : Fin (S i).k => layer S n) fun _ => ih).image _).insert _
  have all (t : PTree S) : ∀ᶠ n in atTop, t ∈ layer S n := by
    induction t with
    | leaf =>
      apply Eventually.of_forall
      rintro (_|n)
      · exact mem_singleton _
      · exact mem_insert _ _
    | node i c ih =>
      apply eventually_atTop.2
      obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_all.2 ih)
      refine ⟨N+1, ?_⟩
      rintro (_|n) h
      · omega
      · rw [layer]
        exact Or.inr (mem_iUnion.2 ⟨i,c,hN n (by omega),rfl⟩)
  exact countable_univ_iff.mp ((countable_iUnion hc).mono fun t _ =>
    mem_iUnion.2 (all t).exists)

def bill (L : ℝ) (w : ℝ → ℝ) : Cost :=
  fun x y => L^2 * |y-x|^3 / 12 + (w y - w x)^2 / |y-x| / L

def optimum (S : ι → Pattern) (L : ℝ) (w : ℝ → ℝ) :=
  ⨅ t : PTree S, t.fold (bill L w) 0 1

variable {L : ℝ} {w : ℝ → ℝ}

theorem cost_nonneg (h : 0 < L) (t : PTree S) (x y : ℝ) :
    0 ≤ t.fold (bill L w) x y := by
  induction t generalizing x y with
  | leaf => change 0 ≤ bill L w x y; unfold bill; positivity
  | node i c ih =>
    rw [PTree.fold]
    exact Finset.sum_nonneg fun j _ => ih j _ _

theorem opt_le (h : 0 < L) (t : PTree S) :
    optimum S L w ≤ t.fold (bill L w) 0 1 := by
  apply ciInf_le
  exact ⟨0, forall_mem_range.2 fun t => cost_nonneg h t _ _⟩

def extra (w : ℝ → ℝ) : ℝ :=
  4 * ((w (1/4) - w 0)^2 + (w (1/2) - w (1/4))^2 +
    (w (3/4) - w (1/2))^2 + (w 1 - w (3/4))^2)

theorem quarter_bound (h : 0 < L) :
    four.fold (bill L w) 0 1 ≤ two.fold (bill L w) 0 1 + extra w / L := by
  rw [four_fold,two_fold]
  norm_num [split,bill,extra]
  have h1 := div_nonneg (sq_nonneg (w (1/2) - w 0)) h.le
  have h2 := div_nonneg (sq_nonneg (w 1 - w (1/2))) h.le
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith [sq_nonneg L]

theorem squeeze_path (h : 0 < L) (w : ℝ → ℝ) :
    0 ≤ optimum old L w - optimum enlarged L w ∧
    optimum old L w - optimum enlarged L w ≤ extra w / L := by
  constructor
  · apply sub_nonneg.mpr
    apply le_ciInf
    intro t
    obtain ⟨u,hu⟩ := inclusion t
    exact (opt_le h u).trans_eq (congrFun (congrFun (hu (bill L w)) 0) 1)
  rw [sub_le_comm]
  apply le_ciInf
  intro t
  rcases repack t with ⟨u,hu⟩|hu
  · rw [← hu (bill L w)]
    exact (sub_le_self _ (div_nonneg (by unfold extra; positivity) h.le)).trans (opt_le h u)
  · rw [hu (bill L w), ← two_fold, sub_le_iff_le_add]
    exact (opt_le h four).trans (quarter_bound h)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def path (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (x : ℝ) := B x.toNNReal ω

def meanCost (S : ι → Pattern) (B : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) (L : ℝ) :=
  ∫ ω, optimum S L (path B ω) ∂μ

private theorem square_int (hB : IsPreBrownianReal B μ) (x y : ℝ) :
    Integrable (fun ω => (path B ω y - path B ω x)^2) μ :=
  (hB.hasLaw_sub y.toNNReal x.toNNReal).hasGaussianLaw.memLp_two.integrable_sq

private theorem opt_int [Finite ι] [IsProbabilityMeasure μ]
    (hB : IsPreBrownianReal B μ) (h : 0 < L) :
    Integrable (fun ω => optimum S L (path B ω)) μ := by
  let : Countable (PTree S) := trees_countable
  have hf (t : PTree S) (x y : ℝ) :
      Integrable (fun ω => t.fold (bill L (path B ω)) x y) μ := by
    induction t generalizing x y with
    | leaf =>
      exact (integrable_const _).add (((square_int hB x y).div_const _).div_const _)
    | node i c ih =>
      simp only [PTree.fold]
      exact integrable_finsetSum _ fun j _ => ih j _ _
  apply (hf .leaf 0 1).mono'
  · exact (AEMeasurable.iInf fun t => (hf t 0 1).aemeasurable).aestronglyMeasurable
  · filter_upwards with ω
    have hn : 0 ≤ optimum S L (path B ω) := le_ciInf fun t => cost_nonneg h t 0 1
    rw [Real.norm_of_nonneg hn]
    exact opt_le h _

private theorem extra_int (hB : IsPreBrownianReal B μ) :
    Integrable (fun ω => extra (path B ω)) μ :=
  ((((square_int hB 0 (1/4)).add (square_int hB (1/4) (1/2))).add
    (square_int hB (1/2) (3/4))).add (square_int hB (3/4) 1)).const_mul 4

/-- The normalized expected advantage tends to zero on the full length axis. -/
theorem mean_gap [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ) :
    Tendsto (fun L => meanCost old B μ L - meanCost enlarged B μ L) atTop (𝓝 0) := by
  have he : Tendsto (fun L : ℝ => (∫ ω, extra (path B ω) ∂μ) / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L h
    exact sub_nonneg.mpr (integral_mono (opt_int hB h) (opt_int hB h)
      fun ω => sub_nonneg.mp (squeeze_path h (path B ω)).1)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L h
    unfold meanCost
    rw [← integral_sub (opt_int hB h) (opt_int hB h), ← integral_div]
    exact integral_mono ((opt_int hB h).sub (opt_int hB h)) ((extra_int hB).div_const _)
      fun ω => (squeeze_path h (path B ω)).2

/-- The two profiles agree wherever their dyadic limits exist. -/
theorem same_phase [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (x p q : ℝ)
    (hp : Tendsto (fun n : ℕ => meanCost old B μ (2^n * Real.exp x)) atTop (𝓝 p))
    (hq : Tendsto (fun n : ℕ => meanCost enlarged B μ (2^n * Real.exp x)) atTop (𝓝 q)) :
    p = q := by
  have hd := (mean_gap hB).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const (Real.exp_pos x))
  exact sub_eq_zero.mp (tendsto_nhds_unique (hp.sub hq) hd)

#print axioms missing
#print axioms repack
#print axioms mean_gap
#print axioms same_phase

end OracleCount.Patterns.Grouping
