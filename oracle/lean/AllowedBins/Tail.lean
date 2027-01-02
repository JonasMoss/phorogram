module
public import PseudoRegular.Window
import Mathlib.Tactic

/-! Poisson noise on disjoint cells is independent, and a truncated exponential moment of the
squared noise of one cell is bounded by an absolute constant. -/
open Set MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open PseudoRegular

/-- The information in the points that fall in [a,b). -/
@[instance_reducible] def zone (a b : ℝ) : MeasurableSpace Batch :=
  MeasurableSpace.comap (fun w (p : ℝ × ℝ) => countIn (Ico p.1 p.2 ∩ Ico a b) w) MeasurableSpace.pi

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b l r m : ℝ} {n : ℕ}

theorem zone_le (a b : ℝ) : zone a b ≤ (inferInstance : MeasurableSpace Batch) :=
  Measurable.comap_le (Measurable.of_eval fun _ =>
    measurable_countIn (measurableSet_Ico.inter measurableSet_Ico))

theorem zone_count (hl : a ≤ l) (hr : r ≤ b) : Measurable[zone a b] (countIn (Ico l r)) := by
  have h1 : countIn (Ico l r) =
      (fun f : ℝ × ℝ → ℕ => f (l,r)) ∘ fun w (p : ℝ × ℝ) => countIn (Ico p.1 p.2 ∩ Ico a b) w := by
    funext w
    simp only [Function.comp_apply]
    rw [inter_eq_left.2 (Ico_subset_Ico hl hr)]
  rw [h1]
  exact (measurable_pi_apply _).comp (comap_measurable _)

omit [IsProbabilityMeasure μ] in
theorem zone_swing (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) :
    Measurable[zone a b] (swing μ n l r) := by
  unfold swing PseudoRegular.residual
  refine Measurable.iSup (mδ := zone a b) fun j => ?_
  have h1 := zone_count hl ((meshEnd_mem hlr j).2.trans hr)
  exact (measurable_from_nat (f := fun k : ℕ =>
    |(k:ℝ) - n * μ.real (Ico l (meshEnd l r j))|)).comp h1

theorem zone_indep (a m b : ℝ) (n : ℝ≥0) :
    Indep (zone a m) (zone m b) (poissonSample μ n) := by
  let A : Bool → Set ℝ := fun i => cond i (Ico a m) (Ico m b)
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    rintro (_|_) (_|_) hij
    · exact absurd rfl hij
    · exact Ico_disjoint_Ico_same.symm
    · exact Ico_disjoint_Ico_same
    · exact absurd rfl hij
  have hA : ∀ i, MeasurableSet (A i) := by
    rintro (_|_) <;> exact measurableSet_Ico
  have h := independent_regions μ n (S := fun i (p : ℝ × ℝ) => Ico p.1 p.2 ∩ A i) hd
    (fun i _ => measurableSet_Ico.inter (hA i)) (fun _ _ => inter_subset_right)
  have h2 := h.indepFun (i := true) (j := false) (by simp)
  simp only [A, Bool.cond_true, Bool.cond_false] at h2
  unfold zone
  rwa [IndepFun_iff_Indep] at h2

theorem trunc_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Ω → ℝ} (hS : Measurable S) (h0 : ∀ w, 0 ≤ S w) (N : ℕ)
    (ht : ∀ x : ℝ, 0 < x → x ≤ N → P.real {w | x ≤ S w} ≤ 2*exp (-x)) :
    ∫ w, exp (min (S w) N/2) ∂P ≤ 2*exp (1/2)/(1-exp (-(1/2))) := by
  have hE (j : ℕ) : MeasurableSet {w | (j:ℝ) ≤ S w} := measurableSet_le measurable_const hS
  have hp (w) : exp (min (S w) N/2) ≤ ∑ j ∈ Finset.range (N+1),
      {w | (j:ℝ) ≤ S w}.indicator (fun _ => exp ((j+1)/2)) w := by
    let j := min ⌊S w⌋₊ N
    have hj : j ∈ Finset.range (N+1) := Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
    have h1 : (j:ℝ) ≤ S w :=
      (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (h0 w))
    have h2 : min (S w) N ≤ j+1 := by
      unfold j
      rcases le_total ⌊S w⌋₊ N with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (Nat.lt_floor_add_one _).le
      · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
    refine le_trans ?_ (Finset.single_le_sum
      (fun i _ => indicator_nonneg (fun _ _ => (exp_pos _).le) w) hj)
    rw [indicator_of_mem (show w ∈ {w | (j:ℝ) ≤ S w} from h1)]
    exact exp_le_exp.2 (by linarith)
  have hi (j : ℕ) : Integrable ({w | (j:ℝ) ≤ S w}.indicator (fun _ => exp ((j+1)/2))) P :=
    (integrable_const _).indicator (hE j)
  have hint := integrable_finsetSum (Finset.range (N+1)) fun j _ => hi j
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le) hint (ae_of_all _ hp)).trans ?_
  rw [integral_finsetSum _ fun j _ => hi j]
  set q := exp (-(1/2)) with hq
  have q0 : 0 < q := exp_pos _
  have q1 : q < 1 := by rw [hq, exp_lt_one_iff]; norm_num
  have h3 (j) (hj : j ∈ Finset.range (N+1)) :
      ∫ w, {w | (j:ℝ) ≤ S w}.indicator (fun _ => exp ((j+1)/2)) w ∂P ≤ 2*exp (1/2)*q^j := by
    rw [integral_indicator_const _ (hE j), smul_eq_mul]
    have h4 : P.real {w | (j:ℝ) ≤ S w} ≤ 2*exp (-j) := by
      rcases Nat.eq_zero_or_pos j with rfl | h5
      · simpa using (measureReal_le_one (μ := P)).trans one_le_two
      · exact ht j (by exact_mod_cast h5) (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    refine (mul_le_mul_of_nonneg_right h4 (exp_pos _).le).trans_eq ?_
    rw [hq, ← exp_natCast_mul, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    congr 2; ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one q0.le q1]
  exact (summable_geometric_of_lt_one q0.le q1).sum_le_tsum _ fun _ _ => by positivity

end OracleCount.AllowedBins
