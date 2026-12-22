module

public import Count.Jump
public import Count.Limit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

/-- Left endpoint time sums. Only a.e. left continuity is needed.
The test may have deterministic breaks and discontinuities at jump times. -/
theorem tendsto_time_sum (H : ℝ → ℝ) (hH : ∀ t, |H t| ≤ 1)
    (hlim : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 → Tendsto H (𝓝[<] t) (𝓝 (H t))) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, H ((k : ℝ) / n) / n) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, H t)) := by
  let S (n : ℕ) (t : ℝ) := H ((meshTag n t : ℝ) / n)
  have hS (n : ℕ) : Measurable (S n) := by
    have hm : Measurable (meshTag n) := by
      unfold meshTag
      fun_prop
    exact (measurable_of_countable (fun k : ℕ => H ((k : ℝ) / n))).comp hm
  have ht : Tendsto (fun n => ∫ t in (0:ℝ)..1, S n t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, H t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun n => (hS n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun t _ => by rw [norm_eq_abs]; exact hH _)
      intervalIntegrable_const
    filter_upwards [hlim] with t ht h
    rw [uIoc_of_le zero_le_one] at h
    exact (ht h).comp (tendsto_meshTag t h)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let a (k : ℕ) := (k : ℝ) / n
  have ha (k : ℕ) : a k ≤ a (k+1) := by
    unfold a
    exact div_le_div_of_nonneg_right (by norm_cast; omega) (by positivity)
  have eq (k : ℕ) : ∀ᵐ t ∂volume, t ∈ uIoc (a k) (a (k+1)) → S n t = H (a k) := by
    refine ae_of_all _ fun t ht' => ?_
    rw [uIoc_of_le (ha k)] at ht'
    unfold S
    rw [meshTag_eq (k := k) hn (by simpa [a] using ht')]
  have hint (k : ℕ) (_ : k < n) : IntervalIntegrable (S n) volume (a k) (a (k+1)) :=
    (intervalIntegrable_const (c := H (a k))).congr_ae (by
      filter_upwards [ae_restrict_of_ae (eq k), ae_restrict_mem measurableSet_uIoc] with t h ht'
      exact (h ht').symm)
  have he := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [show a 0 = 0 by simp [a], show a n = 1 by simp [a, (by positivity : (n:ℝ) ≠ 0)]] at he
  rw [← he]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_congr_ae (g := fun _ => H (a k)) (eq k),
    intervalIntegral.integral_const, smul_eq_mul]
  simp only [a, Nat.cast_add, Nat.cast_one]
  ring

def cellRate (ε : ℝ) (n : ℕ) (_ : ℕ) : ℝ≥0 := (1 / ((n : ℝ) * ε ^ 2)).toNNReal

/-- The coefficient is ε times the unit-bounded test at the left endpoint. -/
def meshPolicy (ε : ℝ) (A : ℕ → Policy) (n : ℕ) : Policy :=
  fun k u => ε * A n k u

/-- Deterministic path hypotheses. Count data only use the first n entries
of row n. A test uses the earlier counts from that row. -/
structure MeshPath {Ω : Type*} (X : ℕ → ℕ → Ω → ℕ) (A : ℕ → Policy) (w : Ω)
    (H : ℝ → ℝ) (J : ℝ) : Prop where
  bound : ∀ t, |H t| ≤ 1
  regular : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 → Tendsto H (𝓝[<] t) (𝓝 (H t))
  predictable : ∀ n k, k < n → A n k (past (X n) k w) = H ((k : ℝ) / n)
  jumps : ∃ (m : ℕ) (τ : Fin m → ℝ) (L : ℝ → ℝ),
    (∀ i, τ i ∈ Ioc (0 : ℝ) 1) ∧ (∀ i, Tendsto H (𝓝[<] (τ i)) (𝓝 (L (τ i)))) ∧
    J = ∑ i, L (τ i) ∧ ∀ n k, k < n → X n k w = meshCounts τ n k

variable {Ω : Type*} {X : ℕ → ℕ → Ω → ℕ} {A : ℕ → Policy} {ε : ℝ}

theorem MeshPath.convergence {w : Ω} {H : ℝ → ℝ} {J : ℝ}
    (h : MeshPath X A w H J) (he : 0 < ε) :
    Tendsto (fun n => compensated (cellRate ε n) (meshPolicy ε A n) (X n) n w)
      atTop (𝓝 (ε * J - (∫ t in (0:ℝ)..1, H t) / ε)) ∧
    Tendsto (fun n => varianceSum (cellRate ε n) (meshPolicy ε A n) (X n) n w)
      atTop (𝓝 (∫ t in (0:ℝ)..1, H t ^ 2)) := by
  obtain ⟨m, τ, L, hτ, hL, hJ, hX⟩ := h.jumps
  have hc (n k : ℕ) : (cellRate ε n k : ℝ) = 1 / ((n : ℝ) * ε ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  constructor
  · rw [hJ]
    apply ((tendsto_const_nhds.mul (tendsto_jump_sum τ H L hτ hL)).sub
      ((tendsto_time_sum H h.bound h.regular).div_const ε)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, compensated]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn := Finset.mem_range.mp hk
    rw [meshPolicy, h.predictable n k hkn, hX n k hkn, hc]
    field_simp
  · have hb (t : ℝ) : |H t ^ 2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (h.bound t)
    apply (tendsto_time_sum (fun t => H t ^ 2) hb (by
      filter_upwards [h.regular] with t ht using fun hmem => (ht hmem).pow 2)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [meshPolicy, h.predictable n k (Finset.mem_range.mp hk), hc]
    field_simp

/-- Fixed-list Poisson integral inequality. The random functions H and the
pre-jump sum J are identified pathwise. The inputs are the count laws and
independence within each mesh, plus a bounded predictable representation.
No null sets or independence assumptions relate different resolutions. -/
theorem fixed_list_bernstein [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → ℝ → ℝ} {J : Ω → ℝ} {v x : ℝ}
    (he : 0 < ε) (hv : 0 < v) (hp : 0 < x)
    (hx : ∀ n k, k < n → Measurable (X n k))
    (hlaw : ∀ n k, k < n → P.map (X n k) = poissonMeasure (cellRate ε n k))
    (hi : ∀ n, iIndepFun (fun k : Fin n => X n k.val) P)
    (ha : ∀ n k, k < n → ∀ u, |A n k u| ≤ 1)
    (hpath : ∀ᵐ w ∂P, MeshPath X A w (H w) (J w)) :
    P.real {w | √(2 * v * x) + 2 * ε * x / 3 <
      |ε * J w - (∫ t in (0:ℝ)..1, H w t) / ε| ∧
      (∫ t in (0:ℝ)..1, H w t ^ 2) ≤ v} ≤ 2 * exp (-x) := by
  refine poisson_limit_bernstein (a := meshPolicy ε A) (n := id)
    (M := fun w => ε * J w - (∫ t in (0:ℝ)..1, H w t) / ε)
    (V := fun w => ∫ t in (0:ℝ)..1, H w t ^ 2)
    hx hlaw hi ?_ ?_ he.le hv hp
  · intro n k h u
    rw [meshPolicy, abs_mul, abs_of_pos he]
    exact mul_le_of_le_one_right he.le (ha n k h u)
  · exact hpath.mono fun _ h => h.convergence he

end OracleCount
