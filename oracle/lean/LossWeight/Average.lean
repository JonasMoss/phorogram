import Budget.LimitBudget
import EdgePlaces.Share
import Mathlib.Tactic

/-! # A weight in the loss: definitions and the mean of the block values

The loss is ∫ v (H - f)² with v continuous and between two positive numbers. On a short block v is
nearly a constant w, and w times the priced value at the price t/w is the priced value with the
weight w. `sumW_tendsto` is the limit of the sum of the means. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LossWeight
open GeneralPilot SharpRisk Budget

/-- A continuous weight between a > 0 and b. -/
structure Weight (v : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : Continuous v
  pos : 0 < a
  ge : ∀ x, a ≤ v x
  le : ∀ x, v x ≤ b

/-- The loss ∫ v (H - f)² of the histogram with bins B. -/
def lossW {n : ℕ} (v f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∫ x in (0:ℝ)..1, v x * (histogram X B x - f x)^2

/-- The integrand v (f|g|)^(2/3) P(t/(v f)). -/
def dW (v f g : ℝ → ℝ) (t x : ℝ) : ℝ := v x * priceD f g (t / v x) x

variable {v f g : ℝ → ℝ} {a b t x s s' : ℝ} {T k n N m J : ℕ}

theorem Weight.pos' (h : Weight v a b) (x : ℝ) : 0 < v x := h.pos.trans_le (h.ge x)

theorem Weight.b_pos (h : Weight v a b) : 0 < b := (h.pos' 0).trans_le (h.le 0)

theorem Weight.div_le (h : Weight v a b) (ht : 0 ≤ t) (x : ℝ) : t / v x ≤ t / a :=
  div_le_div_of_nonneg_left ht h.pos (h.ge x)

theorem Weight.div_nonneg (h : Weight v a b) (ht : 0 ≤ t) (x : ℝ) : 0 ≤ t / v x :=
  _root_.div_nonneg ht (h.pos' x).le

/-! ### The block value depends continuously on the price -/

/-- Number of steps in a block with m cells. -/
def steps (m : ℕ) : ℝ :=
  (((Finset.range (m+1) ×ˢ Finset.range (m+1)).filter fun p => p.1 < p.2).card : ℝ)

theorem blockP_lip (f : ℝ → ℝ) (X : Fin n → ℝ) (N m J : ℕ) (s s' : ℝ) :
    |blockP s f X N m J - blockP s' f X N m J| ≤ steps m * |s - s'| := by
  refine (opt_lip_lt _ _ m).trans_eq ?_
  simp only [add_sub_add_left_eq_sub, Finset.sum_const, nsmul_eq_mul, steps]

theorem meanP_lip (hs : 0 ≤ s) (hs' : 0 ≤ s') (hD : Dens f g) (hn : 0 < n) (hm : 0 < m)
    (hJ : J < N) : |(∫ X, blockP s f X N m J ∂iidLaw (densLaw f) n) -
      ∫ X, blockP s' f X N m J ∂iidLaw (densLaw f) n| ≤ steps m * |s - s'| := by
  have := hD.prob
  rw [← integral_sub (integrable_blockP hs hD hn hm hJ) (integrable_blockP hs' hD hn hm hJ),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := steps m * |s - s'|)
    (ae_of_all _ fun X => blockP_lip f X N m J s s')).trans_eq (by simp)

/-- The mean of the weighted value of block J, with the weight at its left end. -/
def meanW (v f : ℝ → ℝ) (t : ℝ) (n N m J : ℕ) : ℝ :=
  v ((J:ℝ)/N) * ∫ X, blockP (t / v ((J:ℝ)/N)) f X N m J ∂iidLaw (densLaw f) n

/-- The limit at a point of differentiability. -/
theorem meanW_limit_at (hv : Weight v a b) (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) {q : ℝ} (hd : HasDerivAt f q x) :
    Tendsto (fun n : ℕ => meanW v f t n (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊) atTop
      (𝓝 (v x * priceRisk (t / v x) |q| (f x) (1/k) (T*k))) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hp : Tendsto (fun n : ℕ => (⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n) atTop (𝓝 x) :=
    block_point_tendsto hT hx.1 (Eventually.of_forall fun n => ⟨le_rfl, by gcongr; linarith⟩)
  have hw := (hv.cont.tendsto x).comp hp
  have hs : Tendsto (fun n : ℕ => t / v ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n)) atTop
      (𝓝 (t / v x)) := tendsto_const_nhds.div hw (hv.pos' x).ne'
  refine hw.mul ?_
  have h1 := blockP_limit_at (hv.div_nonneg ht x) hD hT hk hx hd
  have h2 : Tendsto (fun n : ℕ => (∫ X, blockP (t / v ((⌊(blocks T n:ℝ) * x⌋₊:ℝ)/blocks T n)) f X
      (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊ ∂iidLaw (densLaw f) n) -
      ∫ X, blockP (t / v x) f X (blocks T n) (T*k) ⌊(blocks T n:ℝ) * x⌋₊ ∂iidLaw (densLaw f) n)
      atTop (𝓝 0) := by
    have h3 := ((hs.sub_const (t / v x)).abs).const_mul (steps (T*k))
    rw [sub_self, abs_zero, mul_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact meanP_lip (hv.div_nonneg ht _) (hv.div_nonneg ht x) hD hn hm
      (floor_lt hx (blocks_pos hT hn))
  simpa using h2.add h1

/-- The average of the weighted block means converges. -/
theorem averageW_limit (hv : Weight v a b) (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), meanW v f t n (blocks T n) (T*k) J) /
      blocks T n) atTop
        (𝓝 (∫ x in (0:ℝ)..1, v x * priceRisk (t / v x) |g x| (f x) (1/k) (T*k))) := by
  have hm : 0 < T*k := Nat.mul_pos hT hk
  have hb := hv.b_pos.le
  let M := t / a
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  have hf : Integrable f unitVol :=
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  have hG : ∫ x, ((T:ℝ)^3 * g x ^ 2 + f x + M) ∂unitVol =
      (T:ℝ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 + M := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [integral_add (f := fun x => (T:ℝ)^3 * g x ^ 2 + f x) ((hg.const_mul _).add hf)
      (integrable_const M), unit_const,
      integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact congrArg (· + M) (congrArg _ h1)
  have h := pratt (μ := unitVol)
    (φ := fun n x => meanW v f t (n+1) (blocks T (n+1)) (T*k) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => b * (oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊ + M))
    (φ' := fun x => v x * priceRisk (t / v x) |g x| (f x) (1/k) (T*k))
    (G' := fun x => b * ((T:ℝ)^3 * g x ^ 2 + f x + M))
    (fun n => (step_measurable (meanW v f t (n+1) (blocks T (n+1)) (T*k)) _).aestronglyMeasurable)
    (fun n => ((step_integrable _ _).add (integrable_const M)).const_mul b)
    ((((hg.const_mul _).add hf).add (integrable_const M)).const_mul b)
    (fun n => ae_of_all _ fun x => mul_nonneg (hv.pos' _).le (integral_nonneg fun X =>
      blockP_nonneg (hv.div_nonneg ht _) _ _ _ _ _))
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      mul_le_mul (hv.le _) ((integral_blockP_le (hv.div_nonneg ht _) hD n.succ_pos hm
        (floor_lt hx.1 (hN n))).trans (add_le_add le_rfl (hv.div_le ht _)))
        (integral_nonneg fun X => blockP_nonneg (hv.div_nonneg ht _) _ _ _ _ _) hb)
    ((ae_hasDeriv hD).mono fun x hx =>
      (meanW_limit_at hv ht hD hT hk hx.1 hx.2.1).comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      (((oneBin_tendsto hD hT hx.1 hx.2.2).add_const M).const_mul b).comp
        (tendsto_add_atTop_nat 1)) (by
      rw [integral_const_mul, hG]
      simp only [integral_const_mul, fun n => integral_add
        (step_integrable (oneBin f g (blocks T (n+1)) (n+1))
        (blocks T (n+1))) (integrable_const M), unit_const,
        fun n => oneBin_integral hD (hN n) (n+1)]
      exact (((((scale_cube_tendsto hT).mul_const _).add_const 1).add_const M).const_mul b).comp
        (tendsto_add_atTop_nat 1))
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact step_integral (meanW v f t (n+1) (blocks T (n+1)) (T*k)) (hN n)

/-- The scaled sum of the weighted block means converges. -/
theorem sumW_tendsto (hv : Weight v a b) (ht : 0 ≤ t) (hD : Dens f g) (hT : 0 < T) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n), meanW v f t n (blocks T n) (T*k) J) /
      (n:ℝ)^(1/3:ℝ)) atTop
        (𝓝 ((∫ x in (0:ℝ)..1, v x * priceRisk (t / v x) |g x| (f x) (1/k) (T*k)) / T)) := by
  have h := (blocks_ratio T).mul (averageW_limit hv ht hD hT hk)
  rw [one_div_mul_eq_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn).ne'
  field_simp

end OracleCount.LossWeight
