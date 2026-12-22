module

public import H1Counts.Density
public import Count.FreeRange

/-! The two extreme oracle counts for a general density, and their
measurability. A strict loss sublevel is tested on grid partitions. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {k : ℕ} {allowed : ℝ → Prop} {v τ : ℝ}

/-- The oracle counts, as a finite set. -/
def countSet (f : ℝ → ℝ) (X : Fin n → ℝ) : Finset ℕ :=
  (Finset.range (n+1)).filter fun k => k ∈ oracleCounts f X

theorem mem_countSet : k ∈ countSet f X ↔ k ∈ oracleCounts f X := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨B, hB, -, rfl⟩ := h 1 one_pos
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB.occupied_le X))

theorem countSet_nonempty (f : ℝ → ℝ) (X : Fin n → ℝ) : (countSet f X).Nonempty := by
  by_contra hbad
  have hw : ∀ m ∈ Finset.range (n+1), ∃ τ : ℝ, 0 < τ ∧ ∀ B, FreePartition B →
      (∀ C, FreePartition C → histLoss f X B ≤ histLoss f X C + τ) → occupied X B ≠ m := by
    intro m _
    have : m ∉ oracleCounts f X := fun h => hbad ⟨m, mem_countSet.mpr h⟩
    simp only [oracleCounts, mem_ofPred_eq] at this
    push Not at this
    exact this
  choose! t ht hbad' using hw
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image (Finset.range (n+1)) t ⟨0, by simp⟩
  obtain ⟨B, hB, hn⟩ := exists_near f X (ht m₀ hm₀)
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le (hB.occupied_le X))
  exact hbad' _ hm B hB (fun D hD => (hn D hD).trans (add_le_add le_rfl (hmin _ hm))) rfl

/-- Least and greatest number of occupied bins in the limit of optimal fits. -/
def loCount (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := countMin (countSet f X)
def hiCount (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := countMax (countSet f X)

theorem loCount_least (f : ℝ → ℝ) (X : Fin n → ℝ) :
    ∃ k : ℕ, IsLeast (oracleCounts f X) k ∧ loCount f X = k := by
  have hs := countSet_nonempty f X
  exact ⟨_, ⟨mem_countSet.mp (Finset.min'_mem _ hs), fun m hm =>
    Finset.min'_le _ m (mem_countSet.mpr hm)⟩, dite_eq_left hs⟩

theorem hiCount_greatest (f : ℝ → ℝ) (X : Fin n → ℝ) :
    ∃ k : ℕ, IsGreatest (oracleCounts f X) k ∧ hiCount f X = k := by
  have hs := countSet_nonempty f X
  exact ⟨_, ⟨mem_countSet.mp (Finset.max'_mem _ hs), fun m hm =>
    Finset.le_max' _ m (mem_countSet.mpr hm)⟩, dite_eq_left hs⟩

theorem counts_range (f : ℝ → ℝ) (X : Fin n → ℝ) :
    0 ≤ loCount f X ∧ loCount f X ≤ hiCount f X ∧ hiCount f X ≤ n := by
  obtain ⟨i, hi, h⟩ := loCount_least f X
  obtain ⟨j, hj, h'⟩ := hiCount_greatest f X
  have : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp (mem_countSet.mpr hj.1)).1)
  rw [h, h']
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hi.2 hj.1), Nat.cast_le.mpr this⟩

/-! ### Measurability -/

private theorem edge_tendsto (hf : Continuous f) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Tendsto (fun G => binLossOf f X (GridApprox.left G x) (GridApprox.left G y)) atTop
      (𝓝 (binLossOf f X x y)) := by
  have hy := hx.trans hxy.le
  have hl := GridApprox.left_tendsto hx
  have hr := GridApprox.left_tendsto hy
  have hw := hr.sub hl
  have hF := prim_cont hf
  have hS : Continuous (prim fun x => f x ^ 2) := prim_cont (hf.pow 2)
  have form {l r : ℝ} (hlr : l < r) : binLossOf f X l r =
      (prim (fun x => f x ^ 2) r - prim (fun x => f x ^ 2) l) -
        2*(leftCDF X r - leftCDF X l)*((prim f r - prim f l)/(r-l)) +
        (leftCDF X r - leftCDF X l)^2/(r-l) := by
    have hw := (sub_pos.mpr hlr).ne'
    have h1 := loss_centered (X := X) hf hlr 0
    simp only [sub_zero, zero_mul] at h1
    rw [h1, prim_sub (f := fun x => f x ^ 2) (hf.pow 2), massErr, sampleMass_eq X hlr.le]
    field_simp; ring
  rw [form hxy]
  have hc := (((hS.continuousAt.tendsto.comp hr).sub (hS.continuousAt.tendsto.comp hl)).sub
    ((((hF.continuousAt.tendsto.comp hr).sub (hF.continuousAt.tendsto.comp hl)).div hw
      (sub_ne_zero.mpr hxy.ne')).const_mul (2*(leftCDF X y - leftCDF X x)))).add
    ((tendsto_const_nhds (x := (leftCDF X y - leftCDF X x)^2)).div hw (sub_ne_zero.mpr hxy.ne'))
  refine Tendsto.congr' ?_ hc
  filter_upwards [hl.eventually_lt hr hxy, GridApprox.leftCDF_eventually X hx,
    GridApprox.leftCDF_eventually X hy] with G h1 h2 h3
  rw [form h1, h2, h3]; rfl

theorem PartitionOn.approx_grid_of (h : PartitionOn allowed B) (hf : Continuous f)
    (X : Fin n → ℝ) (hv : lossOf f X B < v) :
    ∃ i : GridCandidate, occupied X i.2.val = occupied X B ∧ lossOf f X i.2.val < v := by
  have hc : Tendsto (fun G => ∑ e ∈ B, binLossOf f X (GridApprox.left G e.1) (GridApprox.left G e.2))
      atTop (𝓝 (lossOf f X B)) :=
    tendsto_finsetSum _ fun e he => edge_tendsto hf (h.proper _ he).1 (h.proper _ he).2.1
  have hs : ∀ᶠ G : ℕ in atTop, ∀ e ∈ B, GridApprox.left G e.1 < GridApprox.left G e.2 := by
    apply (eventually_all_finset B).mpr
    intro e he
    obtain ⟨hl, hlr, -⟩ := h.proper e he
    exact (GridApprox.left_tendsto hl).eventually_lt (GridApprox.left_tendsto (hl.trans hlr.le)) hlr
  obtain ⟨G, h1, h2, h3⟩ := (hs.and ((GridApprox.rounded_eventually h X).and
    (hc.eventually_lt_const hv))).exists
  have hinj : InjOn (GridApprox.edge G) (↑B : Set (ℝ × ℝ)) := by
    intro e he e' he' hee
    have hee' : GridApprox.left G e.1 = GridApprox.left G e'.1 := congrArg Prod.fst hee
    rcases h.sep e he e' he' with h' | h' | h'
    · exact h'
    · exact ((h1 e he).not_ge ((GridApprox.mono G h').trans_eq hee'.symm)).elim
    · exact ((h1 e' he').not_ge ((GridApprox.mono G h').trans_eq hee')).elim
  refine ⟨⟨G, ⟨GridApprox.rounded B G, mem_gridPartitions.mpr h2.1⟩⟩, h2.2, ?_⟩
  change lossOf f X (GridApprox.rounded B G) < v
  rw [lossOf, GridApprox.rounded, Finset.sum_image hinj]
  exact h3

theorem measurable_lossOf (h : PartitionOn allowed B) (hf : Continuous f) (n : ℕ) :
    Measurable (fun X : Fin n → ℝ => lossOf f X B) := by
  unfold lossOf
  apply Finset.measurable_sum
  intro e he
  simp_rw [fun X : Fin n → ℝ => loss_centered (X := X) hf (h.proper e he).2.1 0]
  exact (measurable_const.add (((measurable_sampleMass n _ _).sub measurable_const).pow_const
    (2:ℕ) |>.div_const _)).sub measurable_const

def infLoss (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := ⨅ C : {C : Bins // FreePartition C}, lossOf f X C.val

theorem infLoss_bdd (hf : Continuous f) (X : Fin n → ℝ) :
    BddBelow (range (fun C : {C : Bins // FreePartition C} => lossOf f X C.val)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨C, rfl⟩
  change 0 ≤ lossOf f X C.val
  rw [← C.property.histLoss_cont X hf]
  exact histLoss_nonneg f X _

theorem infLoss_lt_iff (hf : Continuous f) :
    infLoss f X < v ↔ ∃ i : GridCandidate, lossOf f X i.2.val < v := by
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  rw [infLoss, ciInf_lt_iff (infLoss_bdd hf X)]
  constructor
  · rintro ⟨C, h⟩
    obtain ⟨i, -, hi⟩ := C.property.approx_grid_of hf X h
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨_, (mem_gridPartitions.mp i.2.property).free⟩, hi⟩

theorem mem_oracleCounts_iff (hf : Continuous f) : k ∈ oracleCounts f X ↔
    ∀ j : ℕ, ∃ i : GridCandidate, lossOf f X i.2.val < infLoss f X + 1/((j:ℝ)+1) ∧
      occupied X i.2.val = k := by
  have hne : Nonempty {C : Bins // FreePartition C} :=
    ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  constructor
  · intro h j
    have hj : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
    obtain ⟨B, hB, hb, rfl⟩ := h (1/((j:ℝ)+1)/2) (half_pos hj)
    have : lossOf f X B ≤ infLoss f X + 1/((j:ℝ)+1)/2 := by
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun C => ?_
      have := hb C.val C.property
      rw [hB.histLoss_cont X hf, C.property.histLoss_cont X hf] at this
      linarith
    obtain ⟨i, h1, h2⟩ := hB.approx_grid_of hf X
      (show lossOf f X B < infLoss f X + 1/((j:ℝ)+1) by linarith)
    exact ⟨i, h2, h1⟩
  · intro h τ hτ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hτ
    obtain ⟨i, h1, h2⟩ := h j
    have hi := mem_gridPartitions.mp i.2.property
    refine ⟨_, hi.free, fun C hC => ?_, h2⟩
    rw [hi.histLoss_cont X hf, hC.histLoss_cont X hf]
    have := ciInf_le (infLoss_bdd hf X) ⟨C, hC⟩
    change infLoss f X ≤ lossOf f X C at this
    linarith

theorem countSet_measurable (hf : Continuous f) (n : ℕ) : Measurable (countSet (n := n) f) := by
  have hinf : Measurable (infLoss (n := n) f) := by
    apply measurable_of_Iio
    intro v
    have h : infLoss (n := n) f ⁻¹' Iio v = ⋃ i : GridCandidate, {X | lossOf f X i.2.val < v} := by
      ext X
      simp only [mem_preimage, mem_Iio, infLoss_lt_iff hf, mem_iUnion, mem_ofPred_eq]
    rw [h]
    exact MeasurableSet.iUnion fun i => measurableSet_lt
      (measurable_lossOf (mem_gridPartitions.mp i.2.property) hf n) measurable_const
  apply measurable_finset_iff.mpr
  intro k
  apply measurableSet_setOfPred.mp
  have h : {X : Fin n → ℝ | k ∈ countSet f X} = ⋂ j : ℕ, ⋃ i : GridCandidate,
      {X | lossOf f X i.2.val < infLoss f X + 1/((j:ℝ)+1)} ∩ {X | (occupied X i.2.val:ℝ) = k} := by
    ext X
    simp [mem_countSet, mem_oracleCounts_iff hf]
  rw [h]
  exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun i => (measurableSet_lt
    (measurable_lossOf (mem_gridPartitions.mp i.2.property) hf n)
    (hinf.add measurable_const)).inter
    (measurableSet_eq_fun (measurable_occupied n i.2.val) measurable_const)

theorem counts_measurable (hf : Continuous f) (n : ℕ) :
    Measurable (loCount (n := n) f) ∧ Measurable (hiCount (n := n) f) :=
  ⟨(measurable_of_countable countMin).comp (countSet_measurable hf n),
    (measurable_of_countable countMax).comp (countSet_measurable hf n)⟩

theorem Dens.counts_integrable (h : Dens f g) (n : ℕ) :
    Integrable (loCount f) (iidLaw (densLaw f) n) ∧ Integrable (hiCount f) (iidLaw (densLaw f) n) := by
  have := h.prob
  obtain ⟨h1, h2⟩ := counts_measurable h.cont n
  constructor
  · refine Integrable.of_bound h1.aestronglyMeasurable n (ae_of_all _ fun X => ?_)
    obtain ⟨a, b, c⟩ := counts_range f X
    rw [Real.norm_of_nonneg a]; exact b.trans c
  · refine Integrable.of_bound h2.aestronglyMeasurable n (ae_of_all _ fun X => ?_)
    obtain ⟨a, b, c⟩ := counts_range f X
    rw [Real.norm_of_nonneg (a.trans b)]; exact c

end OracleCount
