module

public import RegularSecond.Select.Split
public import RegularSecond.Select.Tail

/-! # The cross part is negligible

For one lag the cross part is a centred sum of a bounded function of the observations. Its
coefficients are second differences of the bin probabilities, except in the l bins at each end. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' v : ℝ → ℝ} {A C : ℝ} {m n j l : ℕ}

/-- $p_{j+l}-p_j$ -/
def jump (f : ℝ → ℝ) (m l j : ℕ) : ℝ := pr f m (j + l) - pr f m j

/-- The coefficient of $\xi_j$ in $\sum_j(p_{j+l}-p_j)(\xi_{j+l}-\xi_j)$. -/
def bend (f : ℝ → ℝ) (m l j : ℕ) : ℝ :=
  (if l ≤ j then jump f m l (j - l) else 0) - if j + l < m then jump f m l j else 0

theorem sum_bend (f : ℝ → ℝ) (hl : l < m) (y : ℕ → ℝ) :
    ∑ j ∈ Finset.range (m - l), jump f m l j * (y (j + l) - y j) =
      ∑ j ∈ Finset.range m, bend f m l j * y j := by
  have h1 : ∑ j ∈ Finset.range m, (if l ≤ j then jump f m l (j - l) else 0) * y j =
      ∑ j ∈ Finset.range (m - l), jump f m l j * y (j + l) := by
    have := Finset.sum_range_add (fun j => (if l ≤ j then jump f m l (j - l) else 0) * y j) l (m - l)
    rw [Nat.add_sub_cancel' hl.le] at this
    rw [this, Finset.sum_eq_zero fun j hj => by
      rw [ite_eq_right (by have := Finset.mem_range.mp hj; omega), zero_mul], zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, add_comm l j]
  have h2 : ∑ j ∈ Finset.range m, (if j + l < m then jump f m l j else 0) * y j =
      ∑ j ∈ Finset.range (m - l), jump f m l j * y j := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le m l), Finset.sum_eq_zero (s := Finset.Ico _ _)
      fun j hj => by
      rw [ite_eq_right (by have := Finset.mem_Ico.mp hj; omega), zero_mul], add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (by have := Finset.mem_range.mp hj; omega)]
  simp only [bend, sub_mul, Finset.sum_sub_distrib, h1, h2, mul_sub]

theorem Slope.jump_sq (h : Slope v A C) (hp : Prim f v) (hm : 0 < m) (hj : j + l < m) :
    jump f m l j ^ 2 ≤ (8 * l ^ 2 * (A + C) + 2 * C * l ^ 3) / (m ^ 3 * √m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr hm'
  have hss : √(m:ℝ) * √m = m := Real.mul_self_sqrt (by linarith)
  have hsm : √(m:ℝ) ≤ m := by nlinarith
  have hC := h.pos
  have h1 := (h.rise_sq hm j).trans
    (mul_le_mul_of_nonneg_left (h.bin_energy hm (by omega : j < m)) (by positivity))
  have h2 : slip f v m l j ^ 2 ≤ C * l ^ 3 / m ^ 4 :=
    (Finset.single_le_sum (f := fun j => slip f v m l j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (by omega : j < m - l))).trans (h.sum_slip hp hm l)
  have e : jump f m l j = l / m * rise v m j + slip f v m l j := by rw [jump, slip]; ring
  rw [e]
  calc _ ≤ 2 * ((l / m) ^ 2 * rise v m j ^ 2) + 2 * slip f v m l j ^ 2 := by
        nlinarith [sq_nonneg (l / m * rise v m j - slip f v m l j)]
    _ ≤ 2 * (((l:ℝ) / m) ^ 2 * (1 / m * (4 * (A + C) / √m))) + 2 * (C * l ^ 3 / (m ^ 3 * √m)) := by
        have : C * (l:ℝ) ^ 3 / m ^ 4 ≤ C * l ^ 3 / (m ^ 3 * √m) := by
          rw [show (m:ℝ) ^ 4 = m ^ 3 * m by ring]; gcongr
        gcongr
        exact h2.trans this
    _ = _ := by field_simp; ring

/-- Bounds for the coefficients: each is $O(h^{7/4})$ and their squares sum to $O(h^{7/2})$. -/
theorem bend_bounds (h : Slope v A C) (hp : Prim f v) (l : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, l < m →
    (∀ j < m, bend f m l j ^ 2 ≤ B / (m ^ 3 * √m)) ∧
    ∑ j ∈ Finset.range m, bend f m l j ^ 2 ≤ B / (m ^ 3 * √m) := by
  have hC := h.pos
  have hA := h.energy_nonneg
  set D := 8 * (l:ℝ) ^ 2 * (A + C) + 2 * C * l ^ 3
  have hD : 0 ≤ D := by positivity
  refine ⟨4 * D * (1 + 2 * l) + 9 * C * l ^ 3 + 1, by positivity, fun m hl => ?_⟩
  have hm : 0 < m := by omega
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr hm'
  have hss : √(m:ℝ) * √m = m := Real.mul_self_sqrt (by linarith)
  have hsm : √(m:ℝ) ≤ m := by nlinarith
  set Y := (m:ℝ) ^ 3 * √m
  have hY : 0 < Y := by positivity
  have h1 (j : ℕ) (hj : j < m) : bend f m l j ^ 2 ≤ 4 * D / Y := by
    have a1 : (if l ≤ j then jump f m l (j - l) else 0) ^ 2 ≤ D / Y := by
      split
      · exact h.jump_sq hp hm (by omega)
      · rw [zero_pow two_ne_zero]; positivity
    have a2 : (if j + l < m then jump f m l j else 0) ^ 2 ≤ D / Y := by
      split
      · exact h.jump_sq hp hm (by omega)
      · rw [zero_pow two_ne_zero]; positivity
    have e : 4 * D / Y = 4 * (D / Y) := by ring
    rw [bend, e]
    nlinarith [sq_nonneg ((if l ≤ j then jump f m l (j - l) else 0) +
      if j + l < m then jump f m l j else 0)]
  refine ⟨fun j hj => (h1 j hj).trans ?_, ?_⟩
  · gcongr
    have : 0 ≤ 4 * D * (2 * l) + 9 * C * (l:ℝ) ^ 3 + 1 := by positivity
    linarith
  -- inside, bend is a second difference
  let g : ℕ → ℝ := fun i => 3 * ((l / m) ^ 2 * (rise v m (i + l) - rise v m i) ^ 2)
  let u : ℕ → ℝ := fun i => 3 * slip f v m l i ^ 2
  have g0 (i : ℕ) : 0 ≤ g i := by positivity
  have u0 (i : ℕ) : 0 ≤ u i := by positivity
  have h2 (j : ℕ) (hj : j ∈ Finset.range m) : bend f m l j ^ 2 ≤
      (if j < l then 4 * D / Y else 0) + (if m - l ≤ j then 4 * D / Y else 0) +
      (if l ≤ j ∧ j < m - l then g (j - l) + u (j - l) + u j else 0) := by
    have hj' := Finset.mem_range.mp hj
    have hDY : 0 ≤ 4 * D / Y := by positivity
    by_cases c1 : j < l
    · rw [ite_eq_left c1, ite_eq_right (by omega : ¬ (l ≤ j ∧ j < m - l))]
      have := h1 j hj'
      split <;> linarith
    by_cases c2 : m - l ≤ j
    · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega : ¬ (l ≤ j ∧ j < m - l))]
      have := h1 j hj'
      linarith
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left (by omega : l ≤ j ∧ j < m - l), bend,
      ite_eq_left (by omega : l ≤ j), ite_eq_left (by omega : j + l < m)]
    have e1 : jump f m l (j - l) = l / m * rise v m (j - l) + slip f v m l (j - l) := by
      rw [jump, slip]; ring
    have e2 : jump f m l j = l / m * rise v m j + slip f v m l j := by rw [jump, slip]; ring
    rw [e1, e2]
    simp only [g, u]
    rw [Nat.sub_add_cancel (by omega)]
    set x := (l:ℝ) / m * (rise v m j - rise v m (j - l))
    set y := slip f v m l (j - l)
    set z := slip f v m l j
    have : (l:ℝ) / m * rise v m (j - l) + y - (l / m * rise v m j + z) = -x + y - z := by
      simp only [x]; ring
    rw [this, ← mul_pow]
    nlinarith [sq_nonneg (x + y), sq_nonneg (x - z), sq_nonneg (y + z)]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
  have k1 : ((Finset.range m).filter fun j => j < l).card ≤ l := by
    refine (Finset.card_le_card (t := Finset.range l) fun j hj => ?_).trans (by simp)
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  have k2 : ((Finset.range m).filter fun j => m - l ≤ j).card ≤ l := by
    refine (Finset.card_le_card (t := Finset.Ico (m - l) m) fun j hj => ?_).trans (by simp; omega)
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Ico.mpr ⟨a2, Finset.mem_range.mp a1⟩
  have k3 : ∑ j ∈ (Finset.range m).filter (fun j => l ≤ j ∧ j < m - l),
      (g (j - l) + u (j - l) + u j) ≤ (∑ i ∈ Finset.range (m - l), g i) +
        (∑ i ∈ Finset.range (m - l), u i) + ∑ i ∈ Finset.range (m - l), u i := by
    have hinj (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
        ∑ j ∈ (Finset.range m).filter (fun j => l ≤ j ∧ j < m - l), w (j - l) ≤
          ∑ i ∈ Finset.range (m - l), w i := by
      rw [← Finset.sum_image (f := w) (g := fun j => j - l) fun a ha b hb hab => by
        have a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have b1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at hab; omega]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hw i
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add (hinj g g0) (hinj u u0)) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun i _ _ => u0 i
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.2
  have k4 : ∑ i ∈ Finset.range (m - l), g i ≤ 3 * C * l ^ 3 / m ^ 4 := by
    simp only [g]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc _ ≤ 3 * (((l:ℝ) / m) ^ 2 * (C * l / m ^ 2)) := by gcongr; exact h.sum_rise hm l
      _ = _ := by field_simp
  have k5 : ∑ i ∈ Finset.range (m - l), u i ≤ 3 * C * l ^ 3 / m ^ 4 := by
    simp only [u]
    rw [← Finset.mul_sum]
    calc _ ≤ 3 * (C * l ^ 3 / (m:ℝ) ^ 4) := by gcongr; exact h.sum_slip hp hm l
      _ = _ := by ring
  have k6 : 3 * C * l ^ 3 / (m:ℝ) ^ 4 ≤ 3 * C * l ^ 3 / Y := by
    simp only [Y]; rw [show (m:ℝ) ^ 4 = m ^ 3 * m by ring]; gcongr
  have k7 : (((Finset.range m).filter fun j => j < l).card : ℝ) * (4 * D / Y) ≤ l * (4 * D / Y) := by
    gcongr
  have k8 : (((Finset.range m).filter fun j => m - l ≤ j).card : ℝ) * (4 * D / Y) ≤
      l * (4 * D / Y) := by gcongr
  rw [nsmul_eq_mul, nsmul_eq_mul]
  have e : (4 * D * (1 + 2 * l) + 9 * C * l ^ 3 + 1) / Y = l * (4 * D / Y) + l * (4 * D / Y) +
      3 * (3 * C * l ^ 3 / Y) + (4 * D + 1) / Y := by ring
  have : 0 ≤ (4 * D + 1) / Y := by positivity
  rw [e]
  linarith

end OracleCount.RegularSecond
