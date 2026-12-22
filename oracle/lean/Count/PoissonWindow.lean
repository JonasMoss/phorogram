module

public import Count.UniformTime
public import Count.Process
public import Count.Splitting

/-! Restrict a Poisson sample to a time window and stretch that window to (0,1].
The point-set version and the counting version agree away from ties. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

def uniformTime : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance : IsProbabilityMeasure uniformTime where
  measure_univ := by simp [uniformTime, Real.volume_Ioc]

instance : NullSingletonClass uniformTime := by unfold uniformTime; infer_instance

theorem measurableSet_batch_injective : MeasurableSet {w : Batch | Function.Injective w.2} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  change MeasurableSet {x : Fin n → ℝ | Function.Injective x}
  have h : {x : Fin n → ℝ | Function.Injective x} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : Fin n → ℝ | x i ≠ x j} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun hx i j h => fun e => h (hx e), fun hx _ _ e => by_contra fun h => hx _ _ h e⟩
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

theorem poissonSample_injective {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (r : ℝ≥0) :
    ∀ᵐ w ∂poissonSample μ r, Function.Injective w.2 :=
  ae_poissonSample measurableSet_batch_injective (fun n => pi_ae_injective n)

/-- On the null set of samples with ties we use the empty configuration. -/
def windowJumps (a b : ℝ) (w : Batch) : Finset ℝ :=
  if Function.Injective w.2 then
    (Finset.univ.filter fun i => w.2 i ∈ Ioc a (a+b)).image (fun i => (w.2 i - a)/b)
  else ∅

def windowCell (a b : ℝ) (n k : ℕ) : Set ℝ :=
  Ioc (a + (k:ℝ)/n*b) (a + ((k:ℝ)+1)/n*b)

variable {a b ε : ℝ} {n k : ℕ}

theorem windowJumps_mem (hb : 0 < b) {w : Batch} {t : ℝ}
    (ht : t ∈ windowJumps a b w) : t ∈ Ioc (0:ℝ) 1 := by
  unfold windowJumps at ht
  split at ht
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨div_pos (sub_pos.mpr h₁) hb, (div_le_iff₀ hb).mpr (by linarith)⟩
  · simp at ht

theorem windowCell_subset (a : ℝ) (hb : 0 < b) (hk : k < n) :
    windowCell a b n k ⊆ Ioc a (a+b) := by
  refine Ioc_subset_Ioc (le_add_of_nonneg_right (by positivity)) (add_le_add le_rfl ?_)
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  exact mul_le_of_le_one_left hb.le ((div_le_one hn).mpr (by exact_mod_cast hk))

theorem windowCell_pairwise (a : ℝ) (hb : 0 < b) (n : ℕ) :
    Pairwise (fun i j : Fin n => Disjoint (windowCell a b n i) (windowCell a b n j)) := by
  have h {i j : Fin n} (hij : i < j) :
      Disjoint (windowCell a b n i) (windowCell a b n j) := by
    apply Ioc_disjoint_Ioc_of_le
    gcongr
    exact_mod_cast hij
  intro i j hij
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact h hl
  · exact (h hl).symm

theorem window_cellData_eq (a : ℝ) (hb : 0 < b) (hk : k < n) (w : Batch) :
    cellData (windowJumps a b) n k w =
      if Function.Injective w.2 then countIn (windowCell a b n k) w else 0 := by
  let τ := windowJumps a b w
  let F (t : ℝ) := if (k:ℝ)/n < t ∧ t ≤ ((k:ℝ)+1)/n then (1:ℕ) else 0
  have hs : cellData (windowJumps a b) n k w = ∑ t ∈ τ, F t := by
    refine Eq.trans ?_ ((τ.equivFin.symm.sum_comp (fun t : ↥τ => F t)).trans
      (Finset.sum_finset_coe F τ))
    simp only [F, Finset.sum_boole, cellData, meshCounts, jumpTimes, τ, Nat.cast_id]
    rfl
  rw [hs]
  unfold τ windowJumps
  split
  next hi =>
    have hinj : Function.Injective (fun i => (w.2 i - a) / b) := by
      intro i j hij
      exact hi (sub_left_injective ((div_left_inj₀ hb.ne').mp hij))
    rw [Finset.sum_image hinj.injOn, Finset.sum_filter, countIn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have eq : ((k:ℝ)/n < (w.2 i - a)/b ∧ (w.2 i - a)/b ≤ ((k:ℝ)+1)/n) ↔
        w.2 i ∈ windowCell a b n k := by
      rw [lt_div_iff₀ hb, div_le_iff₀ hb, windowCell, mem_Ioc]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    by_cases hx : w.2 i ∈ windowCell a b n k
    · simp [F, hx, eq, windowCell_subset a hb hk hx]
    · simp [F, eq, hx]
  next => simp

theorem window_cellData_ae (r : ℝ≥0) (hb : 0 < b) (hk : k < n) :
    cellData (windowJumps a b) n k =ᵐ[poissonSample uniformTime r] countIn (windowCell a b n k) := by
  filter_upwards [poissonSample_injective (μ := uniformTime) r] with w hw
  rw [window_cellData_eq a hb hk, ite_eq_left hw]

theorem windowCell_rate (r : ℝ≥0) (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ 1)
    (hr : (r:ℝ) * b = 1 / ε ^ 2) (hk : k < n) :
    r * (uniformTime (windowCell a b n k)).toNNReal = cellRate ε n k := by
  have hs := (windowCell_subset a hb hk).trans (Ioc_subset_Ioc ha hab)
  rw [uniformTime, Measure.restrict_apply (show MeasurableSet (windowCell a b n k)
    from measurableSet_Ioc), inter_eq_self_of_subset_left hs, windowCell, Real.volume_Ioc,
    show (a + ((k:ℝ)+1)/n*b) - (a + (k:ℝ)/n*b) = b / n by ring]
  apply NNReal.eq
  simp only [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (by positivity : 0 ≤ b / n),
    cellRate, Real.coe_toNNReal _ (by positivity : 0 ≤ 1 / ((n:ℝ) * ε ^ 2))]
  rw [← mul_div_assoc, hr]
  ring

theorem window_mesh_laws (r : ℝ≥0) (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : (r:ℝ) * b = 1 / ε ^ 2) :
    MeshLaws (poissonSample uniformTime r) ε (windowJumps a b) := by
  have hm (n k : ℕ) : MeasurableSet (windowCell a b n k) := measurableSet_Ioc
  refine ⟨he, he', ?_, ?_, ?_, ae_of_all _ fun _ _ ht => windowJumps_mem hb ht⟩
  · intro n k hk
    rw [funext (window_cellData_eq a hb hk)]
    exact Measurable.ite measurableSet_batch_injective (measurable_countIn (hm n k)) measurable_const
  · intro n k hk
    rw [Measure.map_congr (window_cellData_ae r hb hk),
      countIn_law uniformTime r (hm n k), windowCell_rate r ha hb hab hr hk]
  · intro n
    exact (countIn_independent uniformTime r (fun i : Fin n => hm n i)
      (windowCell_pairwise a hb n)).congr (fun i => (window_cellData_ae r hb i.isLt).symm)

end OracleCount
