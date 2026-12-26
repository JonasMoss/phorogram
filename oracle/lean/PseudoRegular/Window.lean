module

public import PseudoRegular.Prefix
public import Count.Blocks
import Mathlib.Tactic

/-! A countable record of each endpoint window controls every real prefix. -/
open MeasureTheory ProbabilityTheory Real Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

def meshEnd (a b : ℝ) (j : ℕ × ℕ) :=
  gridPoint a b (j.1+1) (min j.2 (j.1+1))

theorem meshEnd_mem {a b : ℝ} (hab : a ≤ b) (j : ℕ × ℕ) : meshEnd a b j ∈ Icc a b := by
  constructor
  · simpa [meshEnd] using grid_mono hab (j.1+1) (Nat.zero_le (min j.2 (j.1+1)))
  · simpa [meshEnd,grid_end a b (Nat.succ_pos j.1)] using
      grid_mono hab (j.1+1) (min_le_right j.2 (j.1+1))

def swing (μ : Measure ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : ℝ :=
  ⨆ j : ℕ × ℕ, |residual μ n w a (meshEnd a b j)|

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b v x M : ℝ} {n : ℕ}

theorem residual_le_swing (n : ℕ) (w : Batch)
    (hm : ∀ l r, a ≤ l → l ≤ r → r ≤ b → μ.real (Ico l r) ≤ M*(r-l))
    {t : ℝ} (ht : t ∈ Icc a b) : |residual μ n w a t| ≤ swing μ n a b w := by
  have hbd : BddAbove (range (fun j => |residual μ n w a (meshEnd a b j)|)) := by
    refine ⟨(w.1:ℝ)+n,?_⟩
    rintro _ ⟨j,rfl⟩
    let S := Ico a (meshEnd a b j)
    have hc : countIn S w ≤ w.1 := by
      unfold countIn
      exact (Finset.sum_le_card_nsmul _ _ 1 (by intro _ _; split <;> simp)).trans_eq (by simp)
    have hp : μ.real S ≤ 1 := (measureReal_mono (subset_univ S)).trans_eq probReal_univ
    change |(countIn S w:ℝ) - n*μ.real S| ≤ _
    rw [abs_le]
    constructor <;> linarith [Nat.cast_le (α := ℝ) |>.mpr hc,
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (measureReal_nonneg (μ := μ) (s := S)),
      Nat.cast_nonneg (α := ℝ) w.1, Nat.cast_nonneg (α := ℝ) (countIn S w),Nat.cast_nonneg (α := ℝ) n]
  have hle (j) : |residual μ n w a (meshEnd a b j)| ≤ swing μ n a b w := le_ciSup hbd j
  rcases ht.1.eq_or_lt with h | h
  · subst t; simpa [meshEnd] using hle (0,0)
  by_contra! hh
  obtain ⟨u,hu,hu'⟩ := exists_between hh
  obtain ⟨m,k,hk,hh'⟩ := ((Filter.tendsto_add_atTop_nat 1).eventually
    (prefix_detect hm ⟨h,ht.2⟩ hu')).exists
  exact hu.not_ge (hh'.trans (by simpa [meshEnd,min_eq_left hk] using hle (m,k)))

theorem swing_meas (μ : Measure ℝ) (n : ℕ) (a b : ℝ) : Measurable (swing μ n a b) := by
  unfold swing residual
  apply Measurable.iSup
  intro j
  have := measurable_countIn (measurableSet_Ico (a := a) (b := meshEnd a b j))
  fun_prop

theorem swing_indep {ι : Type*} (n : ℕ) {l r : ι → ℝ} (hl : ∀ i, l i ≤ r i)
    (hd : Pairwise (fun i j => Disjoint (Ico (l i) (r i)) (Ico (l j) (r j)))) :
    iIndepFun (fun i => swing μ n (l i) (r i)) (poissonSample μ n) := by
  let S (i : ι) (j : ℕ × ℕ) := Ico (l i) (meshEnd (l i) (r i) j)
  have hi := independent_regions μ n (S := S) hd (fun _ _ => measurableSet_Ico)
    (fun i j => Ico_subset_Ico le_rfl (meshEnd_mem (hl i) j).2)
  exact hi.comp (fun i (u : ℕ × ℕ → ℕ) => ⨆ j, |(u j:ℝ)-n * μ.real (S i j)|)
    (by intro i; apply Measurable.iSup; intro j; fun_prop)


theorem swing_tail (hab : a ≤ b)
    (hm : ∀ l r, a ≤ l → l ≤ r → r ≤ b → μ.real (Ico l r) ≤ M*(r-l))
    (hx : 0 < x) (hv : x ≤ v) (hμ : n * μ.real (Ico a b) ≤ v) :
    (poissonSample μ n).real {w | x ≤ swing μ n a b w ^ 2 / (16*v)} ≤ 2 * exp (-x) := by
  have hv' := hx.trans_le hv
  refine (measureReal_mono ?_).trans (prefix_real n hab hm hv' hx hμ)
  intro w hw
  by_contra hh
  simp only [mem_ofPred_eq,not_exists,not_and,not_lt] at hh
  have hb : swing μ n a b w ≤ boundary 1 v x :=
    ciSup_le fun j => hh _ (meshEnd_mem hab j)
  have hn : 0 ≤ swing μ n a b w :=
    (abs_nonneg _).trans (residual_le_swing n w hm (left_mem_Icc.mpr hab))
  have hsq := pow_le_pow_left₀ hn hb 2
  have ht := (le_div_iff₀ (show 0 < 16*v by positivity)).mp hw
  unfold boundary at hsq
  nlinarith only [ht,hsq,sq_sqrt (show 0 ≤ 2*v*x by positivity),
    mul_pos hv' hx,mul_le_mul_of_nonneg_right hv hx.le,sq_nonneg (√(2*v*x)-x)]

end OracleCount.PseudoRegular
