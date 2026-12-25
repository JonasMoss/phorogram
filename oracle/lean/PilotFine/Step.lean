module

public import GridH1.VisitCoarse
public import PilotFine.Slope

/-! # Slopes with one free number for each block

`blockFun d a` is the step function with value a i on the dyadic block i of depth d. The random part
of the slope of a pilot is bounded by such a function. The cells that are too coarse for it are
the cells in a set of blocks, and the share of these blocks is small. So a sample dependent step
function needs no union bound in the count of visited cells. -/

open MeasureTheory Set Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open SharpRisk GridH1
variable {f g φ σ : ℝ → ℝ} {lam w R : ℝ} {d N : ℕ} {a : ℕ → ℝ}

/-- The value a i on the block i of depth d. -/
def blockFun (d : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ := a (cellOf d x)

theorem blockFun_eq {i : ℕ} {x : ℝ} (h : x ∈ Ioc (left d i) (right d i)) : blockFun d a x = a i := by
  have hx : 0 < x := (left_nonneg d i).trans_lt h.1
  have h1 := width_mul d
  push_cast at h1
  have hp : (0:ℝ) < 2^d := by positivity
  unfold blockFun
  congr 1
  refine cellOf_unique hx ?_ ?_
  · have := mul_lt_mul_of_pos_right h.1 hp
    rw [left] at this
    calc (i:ℝ) = i*width d*2^d := by rw [mul_assoc, mul_comm (width d), h1, mul_one]
      _ < _ := this
  · have := mul_le_mul_of_nonneg_right h.2 hp.le
    rw [right, left] at this
    refine this.trans_eq ?_
    rw [mul_assoc, mul_comm (width d), h1, mul_one]; push_cast; ring

theorem blockFun_sqInt (d : ℕ) (a : ℕ → ℝ) : SqInt (blockFun d a) := by
  have hm : Measurable (blockFun d a) := by
    have h1 : Measurable fun x : ℝ => cellOf d x := by
      unfold cellOf
      exact (measurable_of_countable (fun k : ℕ => k - 1)).comp
        (Nat.measurable_ceil.comp (measurable_id.mul_const _))
    exact (measurable_of_countable a).comp h1
  have hb (u v : ℝ) : ∃ C, ∀ x ∈ uIoc u v, |blockFun d a x| ≤ C := by
    refine ⟨∑ i ∈ Finset.range (cellOf d (max u v) + 1), |a i|, fun x hx => ?_⟩
    have h1 : cellOf d x ≤ cellOf d (max u v) := cellOf_mono d hx.2
    exact Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range_succ_iff.mpr h1)
  have key (h : ℝ → ℝ) (hh : Measurable h) (u v C : ℝ) (hC : ∀ x ∈ uIoc u v, |h x| ≤ C) :
      IntervalIntegrable h volume u v := by
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (uIoc u v)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact Integrable.of_bound hh.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ hC))
  refine ⟨fun u v => ?_, fun u v => ?_⟩
  · obtain ⟨C, hC⟩ := hb u v
    exact key _ hm u v C hC
  · obtain ⟨C, hC⟩ := hb u v
    refine key _ (hm.pow_const 2) u v (C^2) fun x hx => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x hx) 2

theorem blockFun_cell (d : ℕ) (a : ℕ → ℝ) (i : ℕ) {u v : ℝ} (hu : left d i ≤ u) (huv : u ≤ v)
    (hv : v ≤ right d i) : ∫ x in u..v, blockFun d a x ^ 2 = (v-u)*a i ^ 2 := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
  rw [uIoc_of_le huv] at hx
  rw [blockFun_eq ⟨hu.trans_lt hx.1, hx.2.trans hv⟩]

theorem blockFun_sq (d : ℕ) (a : ℕ → ℝ) :
    ∫ x in (0:ℝ)..1, blockFun d a x ^ 2 = width d*∑ i ∈ Finset.range (2^d), a i ^ 2 := by
  have e := intervalIntegral.sum_integral_adjacent_intervals (n := 2^d) (a := left d)
    (f := fun x => blockFun d a x ^ 2) (μ := volume) fun i _ => (blockFun_sqInt d a).sq _ _
  have e0 : left d 0 = 0 := by simp [left]
  have e1 : left d (2^d) = 1 := width_mul d
  rw [e0, e1] at e
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show left d (i+1) = right d i from rfl,
    blockFun_cell d a i le_rfl (left_lt_right d i).le le_rfl, right_sub_left]

theorem SqInt.add (hφ : SqInt φ) (hσ : SqInt σ) : SqInt (fun x => φ x + σ x) := by
  refine ⟨fun u v => (hφ.int u v).add (hσ.int u v), fun u v => ?_⟩
  refine (((hφ.sq u v).const_mul 2).add ((hσ.sq u v).const_mul 2)).mono_fun
    (((intervalIntegrable_iff.mp ((hφ.int u v).add (hσ.int u v))).aestronglyMeasurable).pow 2)
    (ae_of_all _ fun x => ?_)
  change ‖(φ x + σ x)^2‖ ≤ ‖2*φ x^2 + 2*σ x^2‖
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (φ x - σ x)]

theorem sq_add_le (hφ : SqInt φ) (hσ : SqInt σ) {u v : ℝ} (huv : u ≤ v) :
    ∫ x in u..v, (φ x + σ x)^2 ≤ 2*(∫ x in u..v, φ x ^ 2) + 2*∫ x in u..v, σ x ^ 2 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hφ.sq _ _).const_mul 2) ((hσ.sq _ _).const_mul 2)]
  refine intervalIntegral.integral_mono_on huv ((hφ.add hσ).sq _ _)
    (((hφ.sq _ _).const_mul 2).add ((hσ.sq _ _).const_mul 2)) fun x _ => ?_
  nlinarith [sq_nonneg (φ x - σ x)]

/-- A cell that is too coarse for a sum is too coarse for one of the terms at half the length. -/
theorem coarse_add (hφ : SqInt φ) (hσ : SqInt σ) (hw : 0 < w) (N : ℕ) :
    coarseCells (fun x => φ x + σ x) w N ⊆ coarseCells φ (w/2) N ∪ coarseCells σ (w/2) N := by
  intro j hj
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
  by_contra hn
  simp only [coarseCells, Finset.mem_union, Finset.mem_filter, h1, true_and, not_or, not_not] at hn
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hn
  refine h2 ⟨by linarith, ?_⟩
  have h3 := sq_add_le hφ hσ (left_lt_right N j).le
  have hW := width_pos N
  have h4 : 0 < w^5 := by positivity
  calc _ ≤ width N^4*(2*(∫ x in left N j..right N j, φ x ^ 2) +
        2*∫ x in left N j..right N j, σ x ^ 2) := by gcongr
    _ ≤ 2*(w/2)^5+2*(w/2)^5 := by linarith
    _ = w^5/8 := by ring
    _ ≤ w^5 := by linarith

/-- The blocks whose value is too large for the depth N. -/
def highBlocks (d : ℕ) (a : ℕ → ℝ) (w : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range (2^d)).filter fun i => w^5 < width N^5*(1+a i^2)

theorem cellOf_right (N j : ℕ) : cellOf N (right N j) = j := by
  have h1 := width_mul N
  push_cast at h1
  have e : right N j*2^N = j+1 := by
    rw [right, left, mul_assoc, mul_comm (width N), h1, mul_one]; push_cast; ring
  exact cellOf_unique ((left_nonneg N j).trans_lt (left_lt_right N j)) (by rw [e]; linarith)
    (by rw [e])

/-- A cell lies in its block. -/
theorem cell_block (hdN : d ≤ N) (j : ℕ) :
    left d (j/2^(N-d)) ≤ left N j ∧ right N j ≤ right d (j/2^(N-d)) := by
  have hx : 0 < right N j := (left_nonneg N j).trans_lt (left_lt_right N j)
  have h1 := cellOf_div (N := N) (j := N-d) (by omega) hx
  have h2 := cell_nested hx hdN
  rw [cellOf_right] at h1 h2
  rw [Nat.sub_sub_self hdN] at h1
  rwa [← h1] at h2

theorem coarse_block (hw : 0 < w) (hdN : d ≤ N) {j : ℕ} (hj : j ∈ coarseCells (blockFun d a) w N) :
    j/2^(N-d) ∈ highBlocks d a w N := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
  have hlt : j/2^(N-d) < 2^d := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.sub_add_cancel hdN]; exact Finset.mem_range.mp h1
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
  by_contra! h3
  have hW := width_pos N
  obtain ⟨h4, h5⟩ := cell_block hdN j
  have h6 := sq_nonneg (a (j/2^(N-d)))
  have h7 : 0 < width N^5 := by positivity
  refine h2 ⟨le_of_pow_le_pow_left₀ (n := 5) (by norm_num) hw.le (by nlinarith), ?_⟩
  rw [blockFun_cell d a _ h4 (left_lt_right N j).le h5, right_sub_left]
  calc _ = width N^5*a (j/2^(N-d))^2 := by ring
    _ ≤ width N^5*(1+a (j/2^(N-d))^2) := by gcongr; linarith
    _ ≤ _ := h3

theorem highBlocks_card (hw : 0 < w) (ha : ∑ i ∈ Finset.range (2^d), a i ^ 2 ≤ R*2^d) (N : ℕ) :
    ((highBlocks d a w N).card:ℝ) ≤ (1+R)/w^5/32^N*2^d := by
  have hw32 : width N^5*32^N = 1 := by
    unfold width; rw [← pow_mul, mul_comm N 5, pow_mul, ← mul_pow]; norm_num
  have hW := width_pos N
  have h1 : ((highBlocks d a w N).card:ℝ)*w^5 ≤ width N^5*((1+R)*2^d) := by
    calc _ = ∑ _i ∈ highBlocks d a w N, w^5 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ highBlocks d a w N, width N^5*(1+a i^2) :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i ∈ Finset.range (2^d), width N^5*(1+a i^2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = width N^5*(2^d+∑ i ∈ Finset.range (2^d), a i^2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
      _ ≤ _ := by gcongr; linarith
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc _ = ((highBlocks d a w N).card:ℝ)*w^5*32^N := by ring
    _ ≤ width N^5*((1+R)*2^d)*32^N := by gcongr
    _ = width N^5*32^N*((1+R)*2^d) := by ring
    _ = _ := by rw [hw32, one_mul]

/-- The cells in probability time that meet cells of a set of blocks lie in blocks that meet these
blocks. -/
theorem timeCells_block (hf : PosDens f g lam) (hdN : d ≤ N) {p : ℕ} {A S : Finset ℕ}
    (hA : ∀ j ∈ A, j/2^(N-d) ∈ S) {k : ℕ} (hk : k ∈ timeCells f N p A) :
    k/2^(N+p-d) ∈ timeCells f d 0 S := by
  obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hk
  obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp h1
  obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp hkj
  obtain ⟨h5, h6⟩ := cell_block hdN j
  have hF0 : prim f 0 = 0 := prim_zero ..
  have hdiv (y : ℝ) (hy : 0 ≤ y) : cellOf (N+p) y/2^(N+p-d) = cellOf d y := by
    rcases hy.eq_or_lt with rfl | hy
    · simp [cellOf]
    · rw [cellOf_div (by omega) hy, Nat.sub_sub_self (by omega)]
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ prim f x := by
    rw [← hF0]; exact hf.strict.monotone hx
  have hl := left_nonneg N j
  refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨_, hA j hj, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · refine le_trans ?_ (Nat.div_le_div_right (c := 2^(N+p-d)) h3)
    rw [hdiv _ (hpos _ hl)]
    exact cellOf_mono d (hf.strict.monotone h5)
  · refine (Nat.div_le_div_right (c := 2^(N+p-d)) h4).trans ?_
    rw [hdiv _ (hpos _ (hl.trans (left_lt_right N j).le))]
    exact cellOf_mono d (hf.strict.monotone h6)
  · refine Finset.mem_range.mpr (Nat.div_lt_of_lt_mul ?_)
    rw [add_zero, ← pow_add, Nat.sub_add_cancel (by omega)]
    exact Finset.mem_range.mp h2

end OracleCount.PilotFine
