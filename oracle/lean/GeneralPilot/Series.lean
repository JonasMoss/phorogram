module

public import GeneralPilot.Spline

/-! # Weighted orthogonal series pilots

A finite orthonormal system can use different multipliers at different
frequencies. Each multiplier lies in [0,1]. Only a diagonal bound is
needed in addition to continuity and orthonormality.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GeneralPilot

def seriesKernel (e : ℕ → ℝ → ℝ) (w : ℕ → ℝ) (m : ℕ) (x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m+1), w k * e k x * e k t

namespace Series

variable {e : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {m : ℕ} {u : ℝ → ℝ}

def expand (e : ℕ → ℝ → ℝ) (m : ℕ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ k ∈ Finset.range (m+1), c k * e k x

def coef (e : ℕ → ℝ → ℝ) (u : ℝ → ℝ) (k : ℕ) :=
  ∫ x in (0:ℝ)..1, e k x * u x

def Ortho (e : ℕ → ℝ → ℝ) : Prop :=
  ∀ j k, coef e (e j) k = if j = k then 1 else 0

theorem continuous_expand (he : ∀ i, Continuous (e i)) (m : ℕ) (c : ℕ → ℝ) :
    Continuous (expand e m c) := by
  unfold expand
  fun_prop

theorem pairing (he : ∀ i, Continuous (e i)) (m : ℕ) (c : ℕ → ℝ)
    (hu : IntervalIntegrable u volume 0 1) :
    (∫ x in (0:ℝ)..1, expand e m c x * u x) =
      ∑ k ∈ Finset.range (m+1), c k * coef e u k := by
  simp only [expand, Finset.sum_mul, coef, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro i _
    exact (hu.continuousOn_mul (he i).continuousOn).const_mul _

theorem energy (he : ∀ i, Continuous (e i)) (ho : Ortho e) (m : ℕ) (c : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, expand e m c x ^ 2) = ∑ k ∈ Finset.range (m+1), c k ^ 2 := by
  simp only [sq]
  rw [pairing he m c ((continuous_expand he m c).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : coef e (expand e m c) k = c k := by
    unfold coef
    simp_rw [mul_comm (e k _)]
    rw [pairing he m c ((he k).intervalIntegrable _ _)]
    simp only [ho k, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_eq_left hk]
  rw [h]

theorem apply_eq (he : ∀ i, Continuous (e i)) (hu : MemLp u 2 unitVol) :
    kerOp (seriesKernel e w m) u = expand e m (fun k => w k * coef e u k) := by
  funext x
  have h := pairing he m (fun k => w k * e k x) (memLp_ii hu)
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  ring

theorem contraction (he : ∀ i, Continuous (e i)) (ho : Ortho e)
    (hw : ∀ k, w k ∈ Icc (0:ℝ) 1) (hu : MemLp u 2 unitVol) :
    (∫ x in (0:ℝ)..1, kerOp (seriesKernel e w m) u x ^ 2) ≤
      ∫ x in (0:ℝ)..1, u x ^ 2 := by
  rw [apply_eq he hu]
  let c (k) := w k * coef e u k
  let v := expand e m c
  have hv : MemLp v 2 unitVol := cont_memLp (continuous_expand he m c)
  have hm : (∫ x in (0:ℝ)..1, v x ^ 2) ≤ ∫ x in (0:ℝ)..1, v x * u x := by
    dsimp only [v]
    rw [energy he ho, pairing he m c (memLp_ii hu)]
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only [c]
    rw [mul_pow, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [(hw k).1, (hw k).2]) (sq_nonneg _)
  have h : 2 * (∫ x, v x * u x ∂unitVol) ≤
      (∫ x, v x ^ 2 ∂unitVol) + (∫ x, u x ^ 2 ∂unitVol) := by
    rw [← integral_const_mul, ← integral_add hv.integrable_sq hu.integrable_sq]
    exact integral_mono ((hv.integrable_mul hu).const_mul _) (hv.integrable_sq.add hu.integrable_sq)
      (fun x => by nlinarith [sq_nonneg (v x - u x)])
  change (∫ x in (0:ℝ)..1, v x ^ 2) ≤ _
  simp only [unit_int] at hm ⊢
  linarith

theorem column (he : ∀ i, Continuous (e i)) (w : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    MemLp (fun x => seriesKernel e w m x t) 2 unitVol := by
  apply cont_memLp
  unfold seriesKernel
  fun_prop

theorem good (he : ∀ i, Continuous (e i)) (ho : Ortho e)
    (hw : ∀ k, w k ∈ Icc (0:ℝ) 1) {D : ℝ}
    (hD : ∀ t ∈ Ioc (0:ℝ) 1, ∑ k ∈ Finset.range (m+1), (w k * e k t)^2 ≤ D) :
    GoodKernel 1 D (seriesKernel e w m) where
  meas := by
    apply Continuous.measurable
    unfold Function.uncurry seriesKernel
    fun_prop
  op _ hu := by rw [one_mul]; exact contraction he ho hw hu
  adj _ hu := by
    have sym : (fun x t => seriesKernel e w m t x) = seriesKernel e w m := by
      funext x t
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [sym, one_mul]
    exact contraction he ho hw hu
  col_memLp t _ := column he w m t
  col t ht := by
    have h : (fun x => seriesKernel e w m x t) = expand e m (fun k => w k * e k t) := by
      funext x
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [show ∀ x, seriesKernel e w m x t = _ from congrFun h]
    rw [energy he ho]
    exact hD t ht

end Series
end OracleCount.GeneralPilot
