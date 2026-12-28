module
public import GridCounts.ConeCountBracket
public import GridCounts.ConePathBracket
import Mathlib.Tactic

/-! # Rounding the Poisson clock

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Finish one tick
beyond the last tested site. An atomless law with one more unit of
expected count to the right suffices, even on a flat part of the clock.
The extra tick is used only in the comparison, never in the trial.
-/

open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)

def meanCount (P : Measure ℝ) (N : ℕ → ℕ) (x : ℕ → unitInterval → ℝ)
    (n : ℕ) (t : unitInterval) : ℝ :=
  N n * P.real (Ioc (x n 0) (x n t))

def ticks (P : Measure ℝ) (N : ℕ → ℕ) (x : ℕ → unitInterval → ℝ) (n : ℕ) :=
  ⌊meanCount P N x n 1⌋₊ + 1

/-- A family of observation windows in coordinates t ∈ [0,1].
The height of a jump is c and total limiting variance is D. -/
structure WindowClock (P : Measure ℝ) (N : ℕ → ℕ) (x : ℕ → unitInterval → ℝ)
    (c : ℕ → ℝ) (D : ℝ) : Prop where
  pos : 0 < D
  jump : Tendsto c atTop (𝓝 0)
  nonneg : ∀ᶠ n in atTop, 0 ≤ c n
  order : ∀ᶠ n in atTop, Monotone (x n)
  room : ∀ᶠ n in atTop, ∃ r ≥ x n 0,
    meanCount P N x n 1 + 1 ≤ N n * P.real (Ioc (x n 0) r)
  approx : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : unitInterval,
    |c n ^ 2 * meanCount P N x n t - D*t.val| ≤ ε

variable {P : Measure ℝ} [IsProbabilityMeasure P] {N : ℕ → ℕ}
    {x : ℕ → unitInterval → ℝ} {c : ℕ → ℝ} {D : ℝ}

theorem ticks_bounds (P : Measure ℝ) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (x : ℕ → unitInterval → ℝ) (n : ℕ) :
    meanCount P N x n 1 < ticks P N x n ∧
    (ticks P N x n : ℝ) ≤ meanCount P N x n 1 + 1 := by
  have hm : 0 ≤ meanCount P N x n 1 := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  rw [ticks,Nat.cast_succ]
  exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le hm) _⟩

namespace WindowClock
variable (h : WindowClock P N x c D)
include h

theorem tick_variance :
    Tendsto (fun n => c n ^ 2 * ticks P N x n) atTop (𝓝 D) := by
  have hv : Tendsto (fun n => c n ^ 2 * meanCount P N x n 1) atTop (𝓝 D) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.approx _ (half_pos hε)] with n hn
    rw [Real.dist_eq]
    simpa using (hn 1).trans_lt (half_lt_self hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hv
    (show Tendsto (fun n => c n ^ 2 * meanCount P N x n 1 + c n ^ 2) atTop (𝓝 D)
      by simpa using hv.add (h.jump.pow 2)) ?_ ?_
  · exact Eventually.of_forall fun n =>
      mul_le_mul_of_nonneg_left (ticks_bounds P N x n).1.le (sq_nonneg _)
  · exact Eventually.of_forall fun n => by
      simpa only [mul_add,mul_one] using
        mul_le_mul_of_nonneg_left (ticks_bounds P N x n).2 (sq_nonneg (c n))

theorem ticks_tendsto : Tendsto (ticks P N x) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have hv : Tendsto (fun n => c n ^ 2 * (b:ℝ)) atTop (𝓝 0) := by
    simpa using (h.jump.pow 2).mul_const (b:ℝ)
  filter_upwards [hv.eventually (gt_mem_nhds (half_pos h.pos)),
    h.tick_variance.eventually (lt_mem_nhds (half_lt_self h.pos))] with n h₁ h₂
  have hn : c n ^ 2 * (b:ℝ) < c n ^ 2 * ticks P N x n := lt_trans h₁ h₂
  exact Nat.le_of_lt (Nat.cast_lt.mp (lt_of_mul_lt_mul_left hn (sq_nonneg _)))

theorem tick_times (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t : unitInterval, ∀ i ≤ ticks P N x n,
      |(i:ℝ) - meanCount P N x n t| ≤ 2 →
      dist (meshPoint (ticks P N x n) i) t ≤ δ := by
  have hD := h.pos
  let e := D*δ/4
  have he : 0 < e := by unfold e; positivity
  have hj : Tendsto (fun n => c n ^ 2) atTop (𝓝 0) := by simpa using h.jump.pow 2
  filter_upwards [h.approx e he, Metric.tendsto_nhds.mp h.tick_variance e he,
    hj.eventually (gt_mem_nhds he)] with n hn hv hc t i hi hi'
  let m := ticks P N x n
  let s := meshPoint m i
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hs : (m:ℝ)*s.val = i := by
    unfold s
    rw [meshPoint_val hi,mul_div_cancel₀ _ hm.ne']
  rw [Real.dist_eq,abs_lt] at hv
  have near : |c n ^ 2 * i - D*s.val| ≤ e := by
    rw [← hs, ← mul_assoc, ← sub_mul, abs_mul,abs_of_nonneg s.property.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) s.property.2).trans (abs_le.mpr
      ⟨hv.1.le,hv.2.le⟩)
  change |s.val-t.val| ≤ δ
  rw [← mul_le_mul_iff_right₀ hD, show D * |s.val-t.val| = |D * (s.val-t.val)| by
    rw [abs_mul,abs_of_pos hD], mul_sub,abs_le]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hi').1 (sq_nonneg (c n))
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hi').2 (sq_nonneg (c n))
  have heq : e = D*δ/4 := rfl
  constructor <;> linarith only [h₁,h₂,abs_le.mp (hn t),abs_le.mp near,hc,heq]

end WindowClock
end OracleCount.GridCone
