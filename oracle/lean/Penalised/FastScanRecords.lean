module
public import Penalised.Mean
import Mathlib.Tactic

/-! Deterministic record sums. A continuous path can increase its
running maximum only when it touches that maximum. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanRecords
open MeasureTheory Real Set Filter Topology OracleCount.Penalised.Local

def peak (c t : ℝ) (W : Path) := ⨆ x : Icc (0:ℝ) t, W x + c*x

variable {s t T c : ℝ}

private theorem bdd (W : Path) (c t : ℝ) :
    BddAbove (range (fun x : Icc (0:ℝ) t => W x + c*x)) :=
  (isCompact_range (show Continuous (fun x : Icc (0:ℝ) t => W x + c*x) by fun_prop)).bddAbove

theorem measurable_peak (c t : ℝ) : Measurable (peak c t) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_ciSup (f := fun (x : Icc (0:ℝ) t) (W : Path) =>
    W x + c*x) (fun W => bdd W c t) fun x => (by fun_prop : Continuous _).lowerSemicontinuous

theorem peak_le {z : ℝ} (W : Path) (ht : 0 ≤ t)
    (h : ∀ x ∈ Icc (0:ℝ) t, W x + c*x ≤ z) : peak c t W ≤ z := by
  have : Nonempty (Icc (0:ℝ) t) := ⟨⟨0,le_rfl,ht⟩⟩
  exact ciSup_le fun x => h _ x.2

theorem le_peak (W : Path) (c : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    W s + c*s ≤ peak c t W :=
  le_ciSup (bdd W c t) ⟨s,hs,hst⟩

theorem peak_at (W : Path) (c : ℝ) (ht : 0 ≤ t) :
    ∃ x ∈ Icc (0:ℝ) t, peak c t W = W x + c*x := by
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (show ContinuousOn (fun x => W x + c*x) (Icc 0 t) by fun_prop)
  exact ⟨x,hx,le_antisymm (peak_le W ht (fun _ hy => h hy)) (le_peak W c hx.1 hx.2)⟩

@[simp] theorem peak_zero (W : Path) (c : ℝ) : peak c 0 W = W 0 := by
  obtain ⟨x,hx,e⟩ := peak_at W c (le_refl 0)
  simpa [le_antisymm hx.2 hx.1] using e

theorem peak_mono (W : Path) (c : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    peak c s W ≤ peak c t W :=
  peak_le W hs fun _ h => le_peak W c h.1 (h.2.trans hst)

def grid (T : ℝ) (n i : ℕ) := (i:ℝ)*(T/((n:ℝ)+1))

@[simp] theorem start (T : ℝ) (n : ℕ) : grid T n 0 = 0 := by simp [grid]
@[simp] theorem finish (T : ℝ) (n : ℕ) : grid T n (n+1) = T := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel₀ _ (by positivity)

theorem step {n i : ℕ} (hT : 0 < T) (hi : i ∈ Finset.range (n+1)) :
    0 ≤ grid T n i ∧ grid T n i < grid T n (i+1) ∧ grid T n (i+1) ≤ T := by
  have h : StrictMono (grid T n) := by
    intro a b hab
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) (by positivity)
  exact ⟨by unfold grid; positivity, h (Nat.lt_succ_self _),
    (h.monotone (show i+1 ≤ n+1 from Finset.mem_range.mp hi)).trans_eq (finish T n)⟩

def records (c T : ℝ) (n : ℕ) (W : Path) :=
  ∑ i ∈ Finset.range (n+1), exp (W (grid T n (i+1)) + c * grid T n (i+1)) *
    (peak c (grid T n (i+1)) W - peak c (grid T n i) W)

private theorem sand {x y : ℝ} :
    exp x * (y-x) ≤ exp y - exp x ∧ exp y - exp x ≤ exp y * (y-x) := by
  have aux (u v : ℝ) : exp u * (v-u) ≤ exp v - exp u := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_pos u).le
    rw [← exp_add, add_sub_cancel] at h
    linarith
  exact ⟨aux x y, by linarith [aux y x]⟩

theorem measurable_records (c T : ℝ) (n : ℕ) : Measurable (records c T n) := by
  unfold records
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.mul (measurable_exp.comp ((ContinuousMap.measurable_eval _).add measurable_const)) ((measurable_peak ..).sub (measurable_peak ..))

theorem records_bound (W : Path) (c : ℝ) (hT : 0 < T) (n : ℕ) :
    0 ≤ records c T n W ∧
    records c T n W ≤ exp (peak c T W) * (peak c T W - W 0) := by
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    have h := step hT hi
    exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (peak_mono W c h.1 h.2.1.le))
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), exp (peak c T W) *
        (peak c (grid T n (i+1)) W - peak c (grid T n i) W) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := step hT hi
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (le_peak W c (h.1.trans h.2.1.le) h.2.2))
        (sub_nonneg.mpr (peak_mono W c h.1 h.2.1.le))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => peak c (grid T n i) W)]
      simp

private theorem step_error (W : Path) {ε : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : ∀ x ∈ Icc s t, |exp (W t + c*t) - exp (W x + c*x)| ≤ ε) :
    |exp (W t + c*t) * (peak c t W - peak c s W) -
      (exp (peak c t W) - exp (peak c s W))| ≤ ε * (peak c t W - peak c s W) := by
  rcases (peak_mono W c hs hst).eq_or_lt with he | hl
  · simp [he]
  obtain ⟨x,hx,he⟩ := peak_at W c (hs.trans hst)
  have hxs : s ≤ x := by
    by_contra! hh
    exact hl.not_ge (he.le.trans (le_peak W c hx.1 hh.le))
  have lo := (abs_le.mp (h x ⟨hxs,hx.2⟩)).1
  rw [← he] at lo
  have up := (abs_le.mp (h s ⟨le_rfl,hst⟩)).2
  have hs' := exp_le_exp.mpr (le_peak W c hs le_rfl)
  have hδ := sub_nonneg.mpr hl.le
  obtain ⟨h₁,h₂⟩ := sand (x := peak c s W) (y := peak c t W)
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right lo hδ],
    by linarith [mul_le_mul_of_nonneg_right up hδ, mul_le_mul_of_nonneg_right hs' hδ]⟩

theorem records_limit (W : Path) (c : ℝ) (hT : 0 < T) :
    Tendsto (fun n => records c T n W) atTop (𝓝 (exp (peak c T W) - exp (W 0))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hn : 0 ≤ peak c T W - W 0 := by
    simpa using sub_nonneg.mpr (peak_mono W c le_rfl hT.le)
  let r := ε/(peak c T W - W 0 + 1)
  have hr : 0 < r := by unfold r; positivity
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (show ContinuousOn (fun x => exp (W x + c*x)) (Icc 0 T) by fun_prop)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu r hr
  have hmesh : Tendsto (fun n : ℕ => T/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with n hn'
  rw [Real.dist_eq]
  have htel : exp (peak c T W) - exp (W 0) =
      ∑ i ∈ Finset.range (n+1), (exp (peak c (grid T n (i+1)) W) -
        exp (peak c (grid T n i) W)) := by
    rw [Finset.sum_range_sub (fun i => exp (peak c (grid T n i) W))]
    simp
  rw [htel, records, ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs ..)
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), r *
        (peak c (grid T n (i+1)) W - peak c (grid T n i) W) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨ha,hb,hc⟩ := step hT hi
      refine step_error W ha hb.le fun x hx => ?_
      rw [← Real.dist_eq]
      apply le_of_lt
      apply h _ ⟨ha.trans hb.le,hc⟩ _ ⟨ha.trans hx.1,hx.2.trans hc⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
      have hd : grid T n (i+1) - grid T n i = T/((n:ℝ)+1) := by
        simp only [grid, Nat.cast_add, Nat.cast_one]
        ring
      linarith [hx.1]
    _ = r * (peak c T W - W 0) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => peak c (grid T n i) W)]
      simp
    _ < ε := by
      have he : r * (peak c T W - W 0 + 1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith

end OracleCount.Penalised.Extreme.Fast.ScanRecords
