module
public import Penalised.DriftAverage
import Mathlib.Tactic

/-! Uniform drift errors for ordered blocks on a positive patch at the
critical width. The sum of their weighted squares tends to zero. -/
open MeasureTheory Filter Topology Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def blockSlope (f : ℝ → ℝ) (n : ℕ) (x w : ℝ) (J : ℕ) : ℝ :=
  √(n*w^3/f x)*cellAverage (deriv f) x (x+w*J)

private theorem ordered_intervals {k J : ℕ} {x : Fin k → ℝ} {w : ℝ}
    (hJ : 0 < J) (hw : 0 < w) (hl : ∀ i, 0 ≤ x i) (hr : ∀ i, x i+w*J ≤ 1)
    (ho : ∀ i j, i<j → x i+w*J ≤ x j) :
    DisjointIntervals 0 1 x (fun i => x i+w*J) := by
  refine ⟨hl,fun i => lt_add_of_pos_right _ (by positivity),hr,?_⟩
  intro i j hij
  exact (lt_or_gt_of_ne hij).imp (ho i j) (ho j i)

theorem block_count {k J : ℕ} {x : Fin k → ℝ} {w : ℝ}
    (hJ : 0 < J) (hw : 0 < w) (hl : ∀ i, 0 ≤ x i) (hr : ∀ i, x i+w*J ≤ 1)
    (ho : ∀ i j, i<j → x i+w*J ≤ x j) : w*k ≤ 1 := by
  have h := (ordered_intervals hJ hw hl hr ho).sum_width_le zero_le_one
  have hb : (k:ℝ)*(w*J) ≤ 1 := by simpa using h
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hw.le hj)
    (by positivity)) hb

theorem clockDrift {f : ℝ → ℝ} {c a ε : ℝ} {J : ℕ}
    {w : ℕ → ℝ} {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}
    (hf : H1Density f) (hc : 0 < c) (ha : 0 < a) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hx : ∀ᶠ n in atTop, (∀ i, 0 ≤ x n i) ∧ (∀ i, x n i+w n*J ≤ 1) ∧
      (∀ i, a ≤ f (x n i)) ∧ (∀ i j, i<j → x n i+w n*J ≤ x n j))
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ S : Fin (k n) → ℝ, w n * (∑ i, (S i)^2) ≤ ε ∧
      ∀ i, ∀ t ∈ Icc (0:ℝ) J,
        |truePath f n (x n i) (w n) (f (x n i)) t - blockSlope f n (x n i) (w n) J*t| ≤ S i := by
  have hp := (width_window hc zero_lt_one hw).mono fun _ h => h.2.1
  have h0 : Tendsto w atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [width_window hc (half_pos hδ) hw] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_pos hn.2.1]
    exact hn.2.2.1.trans_lt (half_lt_self hδ)
  have hd : ∀ᶠ n in atTop, DisjointIntervals 0 1 (x n) (fun i => x n i+w n*J) := by
    filter_upwards [hp,hx] with n hn h
    exact ordered_intervals hJ hn h.1 h.2.1 h.2.2.2
  have hK : ∀ᶠ n in atTop, ∀ i, 0 < f (x n i) ∧
      n*(w n)^3/f (x n i)*J ≤ (2*c)^3/a*J := by
    filter_upwards [hp,hx,hw.eventually_lt_const (by linarith : c < 2*c)] with n hn h h'
    have hn' : (n:ℝ)*(w n)^3 ≤ (2*c)^3 := by
      have he := pow_le_pow_left₀ (by positivity) h'.le 3
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity)] at he
      norm_num at he
      exact he
    intro i
    have hi := h.2.2.1 i
    refine ⟨ha.trans_le hi,?_⟩
    gcongr
  have ht := truePath_sum_tendsto hf (Nat.cast_nonneg J) hp h0 hd hK
  filter_upwards [hp,hd,hK,ht.eventually_lt_const hε] with n hn hD hF hE
  let E := fun i (t : ℝ) =>
    |truePath f n (x n i) (w n) (f (x n i)) t - blockSlope f n (x n i) (w n) J*t|
  let B := fun i => ⨆ y : Icc (0:ℝ) J, w n * E i y ^ 2
  have hb (i) (y : Icc (0:ℝ) J) : w n * E i y ^ 2 ≤ B i := by
    apply le_ciSup (f := fun z : Icc (0:ℝ) J => w n * E i z ^ 2) _ y
    let r := cellAverage (deriv f) (x n i) (x n i+w n*J)
    refine ⟨n*(w n)^3/f (x n i)*J * ∫ t in x n i..(x n i+w n*J), (deriv f t - r)^2, ?_⟩
    rintro _ ⟨z,rfl⟩
    exact truePath_error hf n r (hD.left i) (hD.right i) hn (hF i).1 z.2
  have hb₀ (i) : 0 ≤ B i :=
    le_trans (mul_nonneg hn.le (sq_nonneg _)) (hb i ⟨0,le_rfl,by positivity⟩)
  refine ⟨fun i => √(B i / w n),?_,?_⟩
  · rw [Finset.mul_sum]
    refine le_trans (b := ∑ i, B i) (Finset.sum_le_sum fun i _ => ?_) hE.le
    rw [Real.sq_sqrt (div_nonneg (hb₀ i) hn.le), mul_div_cancel₀ _ hn.ne']
  · intro i t h
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hn,mul_comm]
    exact hb i ⟨t,h⟩

end OracleCount.Penalised.Local
