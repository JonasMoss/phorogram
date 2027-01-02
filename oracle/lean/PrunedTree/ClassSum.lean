import PrunedTree.ClassStep

/-! # The case p ≤ 1: a sum over the finer levels

`cell_gap`: the distance in L¹ of f from the step function of level j, on each interval of level j. It is at most the
sum of the distances of the step functions of neighbouring levels from j on, since they tend to f almost everywhere. For
step functions the distance in L¹ is controlled by the one in L^p. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.PrunedTree.Good
open ClassRisk

variable {f : ℝ → ℝ} {α p L : ℝ} {s : ℕ → ℕ → ℝ}

/-- The step function of level i with the values s i k. -/
def stepAt (s : ℕ → ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ := s i (⌈x*2^i⌉₊ - 1)

theorem stepAt_eq {i k : ℕ} {x : ℝ} (hx : x ∈ cell (i,k)) : stepAt s i x = s i k := by rw [stepAt, number_eq hx]

theorem stepAt_meas (i : ℕ) : Measurable (stepAt s i) :=
  ((measurable_of_countable fun k : ℕ => s i (k-1))).comp (Nat.measurable_ceil.comp (measurable_id.mul_const _))

theorem tsum_rpow_le (hp : 0 < p) (hp1 : p ≤ 1) (a : ℕ → ℝ≥0∞) : (∑' i, a i)^p ≤ ∑' i, a i ^ p := by
  rw [← ENNReal.le_rpow_inv_iff hp]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [ENNReal.le_rpow_inv_iff hp]
  exact (ENNReal.rpow_sum_le_sum_rpow _ _ hp hp1).trans (sum_le_tsum _)

/-- Finer intervals have a larger sum of powers. -/
theorem finer (hp : 0 < p) (hp1 : p ≤ 1) (g : ℝ → ℝ≥0∞) :
    Monotone fun j : ℕ => ∑ k ∈ Finset.range (2^j), (∫⁻ x in cell (j,k), g x)^p := by
  refine monotone_nat_of_le_succ fun j => ?_
  rw [pow_succ', sum_double]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← halves, lintegral_union (cell_meas _) (halves_disj j k)]
  exact ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1

/-- The steps tend to f. -/
theorem steps_tendsto (hp : 0 < p) (hf : Measurable f) {W : ℕ → ℝ≥0∞} (hW : ∑' i, W i ≠ ⊤)
    (h : ∀ i, ∫⁻ x in Ioc 0 1, gap (f x) (stepAt s i x) ^ p ≤ W i) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), Tendsto (fun i => gap (f x) (stepAt s i x)) atTop (𝓝 0) := by
  have hm : ∀ i, Measurable fun x => gap (f x) (stepAt s i x) ^ p := fun i =>
    (gap_meas hf (stepAt_meas i)).pow_const p
  have h1 : ∫⁻ x in Ioc 0 1, ∑' i, gap (f x) (stepAt s i x) ^ p ≠ ⊤ := by
    rw [lintegral_tsum fun i => (hm i).aemeasurable]
    exact ne_top_of_le_ne_top hW (tsum_le_tsum h)
  filter_upwards [ae_lt_top (show Measurable fun x => ∑' i, gap (f x) (stepAt s i x) ^ p by fun_prop) h1] with x hx
  have h2 := ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto _).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  exact h2.congr fun i => ENNReal.rpow_rpow_inv hp.ne' _

theorem telescope {x : ℝ} (h : Tendsto (fun i => gap (f x) (stepAt s i x)) atTop (𝓝 0)) (j : ℕ) :
    gap (f x) (stepAt s j x) ≤ ∑' l, gap (stepAt s (j+l+1) x) (stepAt s (j+l) x) := by
  have h1 : ∀ M, gap (f x) (stepAt s j x) ≤ gap (f x) (stepAt s (j+M) x) +
      ∑ l ∈ Finset.range M, gap (stepAt s (j+l+1) x) (stepAt s (j+l) x) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, add_comm (∑ l ∈ _, _), ← add_assoc]
      exact ih.trans (by gcongr; exact gap_tri _ _ _)
  have h2 : Tendsto (fun M => gap (f x) (stepAt s (j+M) x) +
      ∑' l, gap (stepAt s (j+l+1) x) (stepAt s (j+l) x)) atTop
      (𝓝 (0 + ∑' l, gap (stepAt s (j+l+1) x) (stepAt s (j+l) x))) :=
    (h.comp (tendsto_add_atTop_nat j |>.congr fun M => by rw [add_comm])).add tendsto_const_nhds
  rw [zero_add] at h2
  exact ge_of_tendsto' h2 fun M => (h1 M).trans (by gcongr; exact sum_le_tsum _)

/-- Two step functions of neighbouring levels: from L^p to L¹. -/
theorem step_pair (hp : 0 < p) (i : ℕ) :
    ∑ k ∈ Finset.range (2^(i+1)), (∫⁻ x in cell (i+1,k), gap (stepAt s (i+1) x) (stepAt s i x))^p =
      ENNReal.ofReal ((1/2^(i+1))^(p-1)) * ∫⁻ x in Ioc 0 1, gap (stepAt s (i+1) x) (stepAt s i x) ^ p := by
  rw [lintegral_cells _ (i+1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hv : (0:ℝ) < 1/2^(i+1) := by positivity
  have hsub : cell (i+1,k) ⊆ cell (i,k/2) := by
    rw [← halves i (k/2)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show 2*(k/2) = k by omega]; exact subset_union_left
    · rw [show 2*(k/2)+1 = k by omega]; exact subset_union_right
  have e : ∀ x ∈ cell (i+1,k), gap (stepAt s (i+1) x) (stepAt s i x) = gap (s (i+1) k) (s i (k/2)) := fun x hx => by
    rw [stepAt_eq hx, stepAt_eq (hsub hx)]
  have e1 : ∫⁻ x in cell (i+1,k), gap (stepAt s (i+1) x) (stepAt s i x) =
      ∫⁻ _ in cell (i+1,k), gap (s (i+1) k) (s i (k/2)) := setLIntegral_congr_fun (cell_meas _) e
  have e2 : ∫⁻ x in cell (i+1,k), gap (stepAt s (i+1) x) (stepAt s i x) ^ p =
      ∫⁻ _ in cell (i+1,k), gap (s (i+1) k) (s i (k/2)) ^ p :=
    setLIntegral_congr_fun (cell_meas _) fun x hx => congrArg (· ^ p) (e x hx)
  rw [e1, e2,
    setLIntegral_const, setLIntegral_const, cell_vol, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos hv, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← Real.rpow_add_one hv.ne']; congr 1; ring

theorem cell_gap (hp : 0 < p) (hp1 : p ≤ 1) (hf : Measurable f) {W : ℕ → ℝ≥0∞} (hW : ∑' i, W i ≠ ⊤)
    (hW1 : ∀ i, W (i+1) ≤ W i) (h : ∀ i, ∫⁻ x in Ioc 0 1, gap (f x) (stepAt s i x) ^ p ≤ W i) (j : ℕ) :
    ∑ k ∈ Finset.range (2^j), (∫⁻ x in cell (j,k), gap (f x) (stepAt s j x))^p ≤
      ∑' l, ENNReal.ofReal ((1/2^(j+l+1))^(p-1)) * (2 * W (j+l)) := by
  set g : ℕ → ℝ → ℝ≥0∞ := fun i x => gap (stepAt s (i+1) x) (stepAt s i x) with hg
  have hgm : ∀ i, Measurable (g i) := fun i => gap_meas (stepAt_meas _) (stepAt_meas _)
  have h1 : ∀ k ∈ Finset.range (2^j), (∫⁻ x in cell (j,k), gap (f x) (stepAt s j x))^p ≤
      ∑' l, (∫⁻ x in cell (j,k), g (j+l) x)^p := fun k hk => by
    refine le_trans ?_ (tsum_rpow_le hp hp1 _)
    gcongr
    rw [← lintegral_tsum fun l => (hgm (j+l)).aemeasurable]
    have := ae_restrict_of_ae_restrict_of_subset (cell_sub (Finset.mem_range.mp hk)) (steps_tendsto hp hf hW h)
    exact lintegral_mono_ae (this.mono fun x hx => telescope hx j)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun l => ?_
  refine (finer hp hp1 (g (j+l)) (show j ≤ j+l+1 by omega)).trans ?_
  refine (step_pair hp (j+l)).trans_le ?_
  gcongr
  calc _ ≤ ∫⁻ x in Ioc 0 1, (gap (f x) (stepAt s (j+l+1) x) ^ p + gap (f x) (stepAt s (j+l) x) ^ p) := by
        refine lintegral_mono fun x => ?_
        refine le_trans ?_ (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1)
        gcongr
        rw [gap_comm (f x) (stepAt s (j+l+1) x)]; exact gap_tri _ _ _
    _ = _ := lintegral_add_left ((gap_meas hf (stepAt_meas _)).pow_const p) _
    _ ≤ W (j+l+1) + W (j+l) := add_le_add (h _) (h _)
    _ ≤ _ := by rw [two_mul]; gcongr; exact hW1 _

end OracleCount.PrunedTree.Good
