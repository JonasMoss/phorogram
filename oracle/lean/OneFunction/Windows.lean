module

public import Rigid.SharedKnots

/-!
# Where to look for shared knots

Let `W` be the integral of `|f'| + |f''|`. Cut [0,1] at places where `W` takes the values
`i W(1) / M`. On each of these cells `W` grows, so `f'` is not zero everywhere there, and there is a
window in the cell where `f` is steep. Take one place in each window. Between two neighbours `W`
grows by at most `2 W(1) / M`, also if `f` is constant on a long interval between them. So no
special care is needed for intervals where `f` is constant.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OneFunction
open FreeCuts Rigid
open OracleCount.CLT (KinkedAt)

variable {f f' f'' : ℝ → ℝ}

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le (M : ℕ) (d : ℕ → ℝ) (h : ∀ i < M, 0 < d i) :
    ∃ a, 0 < a ∧ ∀ i < M, a ≤ d i := by
  induction M with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ M ih =>
    obtain ⟨a, ha, hle⟩ := ih fun i hi => h i (by omega)
    refine ⟨min a (d M), lt_min ha (h M (by omega)), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (min_le_left _ _).trans (hle i hi)
    · exact min_le_right _ _

/-- If `f' = 0` between `a` and `b`, then also `f'' = 0` there. -/
theorem integral_flat (hf : Smooth2 f f' f'') {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ x ∈ Ioo a b, f' x = 0) : ∫ x in a..b, (|f' x| + |f'' x|) = 0 := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have h1 : HasDerivAt f' (f'' x) x := (hf.two x ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩).hasDerivAt
    (Icc_mem_nhds (ha.trans_lt hx.1) (hx.2.trans_le hb))
  have h2 : f' =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using h y hy
  have h3 : f'' x = 0 := h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2)
  simp [h x hx, h3]

/-- **Windows.** There are finitely many steep windows such that, for any choice `τ` of one place in
each, neighbours in the list 0, `τ`, 1 have a distance of at least `a`, and `f` and `f'` vary by at
most `ε` between them. -/
theorem exists_windows (hf : Smooth2 f f' f'') {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (a : ℝ) (u v κ Λ : ℕ → ℝ), 0 < a ∧
      (∀ i < M, 0 ≤ u i ∧ u i < v i ∧ v i ≤ 1 ∧ 0 < κ i ∧ 1 ≤ Λ i ∧
        KinkedAt f (κ i) (Λ i) (Icc (u i) (v i))) ∧
      ∀ τ : ℕ → ℝ, (∀ i < M, τ i ∈ Icc (u i) (v i)) → ∀ i ≤ M,
        knotPlace M τ i + a ≤ knotPlace M τ (i + 1) ∧
        ∫ x in knotPlace M τ i..knotPlace M τ (i + 1), (|f' x| + |f'' x|) ≤ ε := by
  have hc : ContinuousOn (fun x => |f' x| + |f'' x|) (Icc 0 1) :=
    hf.cont_deriv.abs.add hf.cont.abs
  have ii {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      IntervalIntegrable (fun x => |f' x| + |f'' x|) volume a b :=
    (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let W : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, (|f' t| + |f'' t|)
  have W0 : W 0 = 0 := intervalIntegral.integral_same
  have Wsub {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      ∫ x in a..b, (|f' x| + |f'' x|) = W b - W a :=
    (intervalIntegral.integral_interval_sub_left (ii m0 hb) (ii m0 ha)).symm
  have Wmono : MonotoneOn W (Icc 0 1) := fun a ha b hb hab => by
    have := intervalIntegral.integral_nonneg (μ := volume) hab
      fun x _ => add_nonneg (abs_nonneg (f' x)) (abs_nonneg (f'' x))
    rw [Wsub ha hb] at this; linarith
  have Wc : ContinuousOn W (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (ii m0 m1) left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at this
  rcases (W0 ▸ Wmono m0 m1 zero_le_one : 0 ≤ W 1).eq_or_lt with hw | hw
  · -- `f` is constant
    refine ⟨0, 1, 0, 0, 0, 0, one_pos, by simp, fun τ _ i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    have e0 : knotPlace 0 τ 0 = 0 := rfl
    have e1 : knotPlace 0 τ (0 + 1) = 1 := by simp [knotPlace]
    rw [e0, e1]
    exact ⟨by simp, hw.symm.le.trans hε.le⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * W 1 / ε)
  have hM' : (0 : ℝ) < M := (by positivity : 0 < 2 * W 1 / ε).trans hM
  set δ := W 1 / M with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : 2 * δ ≤ ε := by
    rw [div_lt_iff₀ hε] at hM
    rw [hδ, ← mul_div_assoc, div_le_iff₀ hM']; linarith
  have hMδ : M * δ = W 1 := by rw [hδ]; field_simp
  -- the cells
  have hA (i : ℕ) (hi : i ≤ M) : ∃ x ∈ Icc (0 : ℝ) 1, W x = i * δ := by
    refine intermediate_value_Icc zero_le_one Wc ⟨by rw [W0]; positivity, ?_⟩
    rw [← hMδ]; gcongr
  choose! A A1 A2 using hA
  have hx (i : ℕ) (hi : i < M) : ∃ x ∈ Ioo (A i) (A (i + 1)), f' x ≠ 0 := by
    have b1 := A1 i hi.le
    have b2 := A1 (i + 1) hi
    have h1 : W (A i) < W (A (i + 1)) := by
      rw [A2 i hi.le, A2 (i + 1) hi]; push_cast; linarith
    have h2 : A i < A (i + 1) := by
      by_contra! h; exact (Wmono b2 b1 h).not_gt h1
    by_contra! h
    have := integral_flat hf b1.1 h2.le b2.2 h
    rw [Wsub b1 b2] at this; linarith
  choose! x x1 x2 using hx
  have hU (i : ℕ) (hi : i < M) := exists_steep_near (l := (A i + x i) / 2)
    (r := (x i + A (i + 1)) / 2) hf (by linarith [(A1 i hi.le).1, (x1 i hi).1])
    ⟨by linarith [(x1 i hi).1], by linarith [(x1 i hi).2]⟩
    (by linarith [(A1 (i + 1) hi).2, (x1 i hi).2]) (x2 i hi)
  choose! u v κ Λ a1 a2 a3 a4 a5 a6 using hU
  obtain ⟨a, a0, ha⟩ := exists_pos_le M (fun i => min ((x i - A i) / 2) ((A (i + 1) - x i) / 2))
    fun i hi => lt_min (by linarith [(x1 i hi).1]) (by linarith [(x1 i hi).2])
  have hu (i : ℕ) (hi : i < M) : A i + a ≤ u i := by
    linarith [(ha i hi).trans (min_le_left _ _), a1 i hi]
  have hv (i : ℕ) (hi : i < M) : v i + a ≤ A (i + 1) := by
    linarith [(ha i hi).trans (min_le_right _ _), a3 i hi]
  have hwin (i : ℕ) (hi : i < M) : 0 ≤ u i ∧ v i ≤ 1 :=
    ⟨by linarith [(A1 i hi.le).1, hu i hi], by linarith [(A1 (i + 1) hi).2, hv i hi]⟩
  refine ⟨M, a, u, v, κ, Λ, a0, fun i hi => ⟨(hwin i hi).1, a2 i hi, (hwin i hi).2, a4 i hi,
    a5 i hi, a6 i hi⟩, fun τ hτ => ?_⟩
  set z := knotPlace M τ with hz
  have z0 : z 0 = 0 := rfl
  have zM : z (M + 1) = 1 := by simp [z, knotPlace]
  have zi {i : ℕ} (hi : i < M) : z (i + 1) = τ i := by simp [z, knotPlace, Nat.succ_le_of_lt hi]
  have hτ' {i : ℕ} (hi : i < M) : τ i ∈ Icc (0 : ℝ) 1 :=
    ⟨(hwin i hi).1.trans (hτ i hi).1, (hτ i hi).2.trans (hwin i hi).2⟩
  -- the place number `i` and the value of `W` there
  have key : ∀ i ≤ M + 1, z i ∈ Icc (0 : ℝ) 1 ∧ (i - 1) * δ ≤ W (z i) ∧ W (z i) ≤ i * δ := by
    rintro (_ | i) hi
    · rw [z0, W0]; exact ⟨m0, by push_cast; linarith, by simp⟩
    · push_cast
      rcases Nat.lt_or_ge i M with h | h
      · have b1 := Wmono (A1 i h.le) (hτ' h) (by linarith [hu i h, (hτ i h).1])
        have b2 := Wmono (hτ' h) (A1 (i + 1) h) (by linarith [hv i h, (hτ i h).2])
        rw [A2 i h.le] at b1
        rw [A2 (i + 1) h] at b2
        push_cast at b2
        rw [zi h]
        exact ⟨hτ' h, by linarith, b2⟩
      · obtain rfl : i = M := by omega
        rw [zM, ← hMδ]
        exact ⟨m1, by linarith, by linarith⟩
  intro i hi
  obtain ⟨k1, k2, -⟩ := key i (by omega)
  obtain ⟨k3, -, k4⟩ := key (i + 1) (by omega)
  refine ⟨?_, by rw [Wsub k1 k3]; push_cast at k4; linarith⟩
  -- the distance
  have low : z i ≤ A i := by
    rcases i with _ | i
    · rw [z0]; exact (A1 0 hi).1
    · rw [zi (by omega)]; linarith [hv i (by omega), (hτ i (by omega)).2]
  rcases hi.lt_or_eq with h | rfl
  · rw [zi h]; linarith [hu i h, (hτ i h).1]
  · have i0 : i ≠ 0 := by rintro rfl; simp at hM'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0
    rw [zM, zi (by omega)]
    linarith [hv k (by omega), (hτ k (by omega)).2, (A1 (k + 1) le_rfl).2]

end OneFunction
