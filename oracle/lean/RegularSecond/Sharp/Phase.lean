module

public import RegularSecond.Sharp.Layout
public import RegularSecond.Sharp.Gain

/-! # Free phases for a layout

The grid 1/h + Σ 1/(2 x k), over a set F of bumps, moves the phase by one half on the bumps in F
and by an integer elsewhere, up to a tiny error. -/

open MeasureTheory Set
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- Points whose bin changes when the phase moves by at most η. -/
def edge (h a η : ℝ) : Set ℝ := {y | ⌈(y - a) / h⌉ ≠ ⌈(y - a) / h + η⌉}

theorem measurableSet_edge (h a η : ℝ) : MeasurableSet (edge h a η) :=
  (measurableSet_eq_fun ((measurable_id.sub_const a).div_const h).ceil
    (((measurable_id.sub_const a).div_const h).add_const η).ceil).compl

theorem ceil_eq_of_not_edge {h a η y t : ℝ} (hy : y ∉ edge h a η) (h0 : 0 ≤ t) (h1 : t ≤ η) :
    ⌈(y - a) / h + t⌉ = ⌈(y - a) / h⌉ := by
  have h2 : ⌈(y - a) / h⌉ = ⌈(y - a) / h + η⌉ := not_not.mp hy
  have h3 : ⌈(y - a) / h⌉ ≤ ⌈(y - a) / h + t⌉ := Int.ceil_mono (by linarith)
  have h4 : ⌈(y - a) / h + t⌉ ≤ ⌈(y - a) / h + η⌉ := Int.ceil_mono (by linarith)
  omega

/-- Few points lie near an edge. -/
theorem volume_edge_le {h : ℝ} (hh : 0 < h) (a : ℝ) {η c d : ℝ} (h0 : 0 ≤ η) (h2 : η ≤ 2)
    (hcd : c ≤ d) : volume.real (Icc c d ∩ edge h a η) ≤ η * (d - c + 3 * h) := by
  let φ : ℝ → ℝ := fun y => ⌈(y - a) / h⌉
  have hφ : Monotone φ := fun x y hxy => by
    have : (x - a) / h ≤ (y - a) / h := by gcongr
    exact Int.cast_le.mpr (Int.ceil_mono this)
  have hi (u v : ℝ) : IntervalIntegrable φ volume u v := hφ.intervalIntegrable
  have hs (y : ℝ) : φ (y + η * h) = ⌈(y - a) / h + η⌉ := by
    simp only [φ]; congr 2; field_simp; ring
  have hi2 (u v : ℝ) : IntervalIntegrable (fun y => φ (y + η * h)) volume u v :=
    (hφ.comp fun x y hxy => by simpa using hxy : Monotone fun y => φ (y + η * h)).intervalIntegrable
  have e1 : volume.real (Icc c d ∩ edge h a η) ≤ ∫ y in c..d, (φ (y + η * h) - φ y) := by
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc, inter_comm,
      ← measureReal_restrict_apply (measurableSet_edge h a η),
      ← integral_indicator_one (measurableSet_edge h a η)]
    refine integral_mono_of_nonneg (.of_forall fun y => indicator_nonneg (fun _ _ => zero_le_one) _)
      ?_ (.of_forall fun y => ?_)
    · have := (hi2 c d).sub (hi c d)
      rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hcd] at this
    · simp only [hs]
      have h3 : ⌈(y - a) / h⌉ ≤ ⌈(y - a) / h + η⌉ := Int.ceil_mono (by linarith)
      by_cases hy : y ∈ edge h a η
      · rw [indicator_of_mem hy]
        have h4 : ⌈(y - a) / h⌉ + 1 ≤ ⌈(y - a) / h + η⌉ := lt_of_le_of_ne h3 hy
        have : (⌈(y - a) / h⌉ : ℝ) + 1 ≤ ⌈(y - a) / h + η⌉ := by exact_mod_cast h4
        simp only [Pi.one_apply, φ]; linarith
      · rw [indicator_of_notMem hy]
        simp only [φ, sub_nonneg]; exact_mod_cast h3
  refine e1.trans ?_
  have hηh : 0 ≤ η * h := by positivity
  rw [intervalIntegral.integral_sub (hi2 c d) (hi c d),
    intervalIntegral.integral_comp_add_right (fun y => φ y)]
  have e2 : (∫ y in c + η * h..d + η * h, φ y) - ∫ y in c..d, φ y =
      (∫ y in d..d + η * h, φ y) - ∫ y in c..c + η * h, φ y := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals (hi c (c + η * h))
      (hi (c + η * h) (d + η * h))
    have a2 := intervalIntegral.integral_add_adjacent_intervals (hi c d) (hi d (d + η * h))
    linarith
  rw [e2]
  have e3 : ∫ y in d..d + η * h, φ y ≤ η * h * φ (d + η * h) := by
    have := intervalIntegral.integral_mono_on (by linarith : d ≤ d + η * h) (hi _ _)
      (intervalIntegrable_const (c := φ (d + η * h))) fun y hy => hφ hy.2
    simpa using this
  have e4 : η * h * φ c ≤ ∫ y in c..c + η * h, φ y := by
    have := intervalIntegral.integral_mono_on (by linarith : c ≤ c + η * h)
      (intervalIntegrable_const (c := φ c)) (hi _ _) fun y hy => hφ hy.1
    simpa using this
  have e5 : φ (d + η * h) ≤ (d - a) / h + η + 1 := by
    rw [hs]; exact (Int.ceil_lt_add_one _).le
  have e6 : (c - a) / h ≤ φ c := Int.le_ceil _
  have e7 : h * (φ (d + η * h) - φ c) ≤ d - c + 3 * h := by
    have : φ (d + η * h) - φ c ≤ (d - c) / h + 3 := by
      have : (d - c) / h = (d - a) / h - (c - a) / h := by ring
      linarith
    calc _ ≤ h * ((d - c) / h + 3) := by gcongr
      _ = _ := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left e7 h0]

namespace Layout
variable (L : Layout)

/-- One term of the phase shift at the left end of bump j. -/
theorem shift_term {K g : ℕ} (hg : ∀ i j, K ≤ j → i < j → L.e i + g ≤ L.e j) {k : ℕ}
    (hk : k ∈ Finset.Ico K (2 * K)) (j : ℕ) : ∃ N : ℤ, ∃ t : ℝ,
      L.x j / (2 * L.x k) = N + (if j = k then 1 / 2 else 0) + t ∧ 0 ≤ t ∧
        t ≤ if j < 2 * K then (1 / 2 : ℝ) ^ g else 0 := by
  rw [Finset.mem_Ico] at hk
  have hx : 0 < L.x k := by linarith [L.two_le_x k]
  have hxj : 0 < L.x j := by linarith [L.two_le_x j]
  rcases lt_trichotomy j k with h | h | h
  · refine ⟨0, L.x j / (2 * L.x k), by simp [h.ne], by positivity, ?_⟩
    rw [ite_eq_left (by omega), div_le_iff₀ (by positivity)]
    have h1 := hg j k hk.1 h
    have h2 : L.x j * 2 ^ g ≤ L.x k := by
      rw [x, x, ← pow_add]; exact pow_le_pow_right₀ one_le_two h1
    have h3 : (1 / 2 : ℝ) ^ g * 2 ^ g = 1 := by rw [← mul_pow]; norm_num
    have h4 : (0:ℝ) < (1 / 2) ^ g := by positivity
    calc L.x j = (1/2) ^ g * (L.x j * 2 ^ g) := by linear_combination (-L.x j) * h3
      _ ≤ (1/2) ^ g * (2 * L.x k) := mul_le_mul_of_nonneg_left (by linarith) h4.le
  · subst h
    refine ⟨0, 0, by simp; field_simp, le_rfl, by split <;> positivity⟩
  · refine ⟨2 ^ (L.e j - L.e k - 1), 0, ?_, le_rfl, by split <;> positivity⟩
    have h1 := L.e_mono h
    rw [ite_eq_right h.ne', x, x, div_eq_iff (by positivity)]
    push_cast
    rw [add_zero, add_zero, ← pow_succ', ← pow_add]
    congr 1; omega

/-- The tiny part of the phase on bump j. -/
def eta (K g j : ℕ) : ℝ := K * (1 / 2) ^ g * (L.w j + if j < 2 * K then 1 else 0)

theorem shift_sum {K g : ℕ} (hK : 0 < K) (hg : ∀ i j, K ≤ j → i < j → L.e i + g ≤ L.e j)
    {F : Finset ℕ} (hF : F ⊆ Finset.Ico K (2 * K)) (j : ℕ) : ∃ N : ℤ, ∀ y ∈ L.S j,
      ∃ t : ℝ, (∑ k ∈ F, 1 / (2 * L.x k)) * y = N + (if j ∈ F then 1 / 2 else 0) + t ∧ 0 ≤ t ∧
        t ≤ L.eta K g j := by
  classical
  have hF' : (F.card : ℝ) ≤ K := by
    have := Finset.card_le_card hF
    simp at this
    exact_mod_cast (by omega : F.card ≤ K)
  have h1 (k : ℕ) (hk : k ∈ F) := L.shift_term hg (hF hk) j
  choose! N t h2 h3 h4 using h1
  refine ⟨∑ k ∈ F, N k, fun y hy => ⟨∑ k ∈ F, t k + (∑ k ∈ F, 1 / (2 * L.x k)) * (y - L.x j),
    ?_, ?_, ?_⟩⟩
  · have e1 : (∑ k ∈ F, 1 / (2 * L.x k)) * L.x j = ∑ k ∈ F, L.x j / (2 * L.x k) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    have e2 := Finset.sum_congr rfl h2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq] at e2
    push_cast
    rw [mul_sub, e1, e2]; ring
  · refine add_nonneg (Finset.sum_nonneg h3) (mul_nonneg (Finset.sum_nonneg fun k _ => ?_)
      (by linarith [hy.1]))
    have := L.two_le_x k
    positivity
  · have r0 : (0:ℝ) < (1/2) ^ g := by positivity
    have e3 : ∑ k ∈ F, t k ≤ K * (1/2) ^ g * if j < 2 * K then 1 else 0 := by
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      split
      · rw [mul_one]; gcongr
      · simp
    have e4 : ∑ k ∈ F, 1 / (2 * L.x k) ≤ K * (1/2) ^ g := by
      refine (Finset.sum_le_sum (g := fun _ => (1/2 : ℝ) ^ g) fun k hk => ?_).trans ?_
      · have hk' := Finset.mem_Ico.mp (hF hk)
        have h5 : g ≤ L.e k := le_trans (Nat.le_add_left g _) (hg 0 k hk'.1 (by omega))
        rw [one_div_pow]
        have : (2:ℝ) ^ g ≤ L.x k := pow_le_pow_right₀ one_le_two h5
        exact one_div_le_one_div_of_le (by positivity) (by linarith [L.two_le_x k])
      · rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    have e5 : (∑ k ∈ F, 1 / (2 * L.x k)) * (y - L.x j) ≤ K * (1/2) ^ g * L.w j :=
      mul_le_mul e4 (by linarith [hy.2]) (by linarith [hy.1]) (by positivity)
    rw [eta, mul_add]; linarith

/-- The points where the plan fails. -/
def bad (K g : ℕ) (h a : ℝ) : Set ℝ :=
  ⋃ j, L.S j ∩ (edge h a (L.eta K g j) ∪ edge h (a - h / 2) (L.eta K g j))

theorem grid_shift {K g : ℕ} (hK : 0 < K) (hg : ∀ i j, K ≤ j → i < j → L.e i + g ≤ L.e j)
    {h : ℝ} (hh : 0 < h) (a : ℝ) {F : Finset ℕ} (hF : F ⊆ Finset.Ico K (2 * K)) :
    ∃ t, 0 ≤ t ∧ t ≤ K * (1 / 2 : ℝ) ^ g ∧ ∀ j, ∃ N : ℤ, ∀ y ∈ L.S j, y ∉ L.bad K g h a →
      bin (h / (1 + t * h)) (a / (1 + t * h)) y = N + bin h (if j ∈ F then a - h / 2 else a) y := by
  refine ⟨∑ k ∈ F, 1 / (2 * L.x k), ?_, ?_, fun j => ?_⟩
  · refine Finset.sum_nonneg fun k _ => ?_
    have := L.two_le_x k
    positivity
  · have hF' : (F.card : ℝ) ≤ K := by
      have := Finset.card_le_card hF
      simp at this
      exact_mod_cast (by omega : F.card ≤ K)
    refine (Finset.sum_le_sum (g := fun _ => (1/2 : ℝ) ^ g) fun k hk => ?_).trans ?_
    · have hk' := Finset.mem_Ico.mp (hF hk)
      have h5 : g ≤ L.e k := le_trans (Nat.le_add_left g _) (hg 0 k hk'.1 (by omega))
      rw [one_div_pow]
      have : (2:ℝ) ^ g ≤ L.x k := pow_le_pow_right₀ one_le_two h5
      exact one_div_le_one_div_of_le (by positivity) (by linarith [L.two_le_x k])
    · rw [Finset.sum_const, nsmul_eq_mul]; gcongr
  · obtain ⟨N, hN⟩ := L.shift_sum hK hg hF j
    refine ⟨N, fun y hy hb => ?_⟩
    obtain ⟨t, e1, h0, h1⟩ := hN y hy
    set T := ∑ k ∈ F, 1 / (2 * L.x k)
    have hT : 0 < 1 + T * h := by
      have : 0 ≤ T := Finset.sum_nonneg fun k _ => by
        have := L.two_le_x k
        positivity
      positivity
    have hb' : y ∉ edge h a (L.eta K g j) ∧ y ∉ edge h (a - h / 2) (L.eta K g j) := by
      constructor <;> intro h' <;> refine hb (mem_iUnion.mpr ⟨j, hy, ?_⟩)
      · exact Or.inl h'
      · exact Or.inr h'
    have e2 : (y - a / (1 + T * h)) / (h / (1 + T * h)) = (y - a) / h + T * y := by
      field_simp; ring
    rw [bin, bin, e2, e1]
    split
    · have e3 : (y - a) / h + (N + 1 / 2 + t) = (y - (a - h / 2)) / h + t + N := by
        field_simp; ring
      rw [e3, Int.ceil_add_intCast, ceil_eq_of_not_edge hb'.2 h0 h1]; ring
    · rw [show (y - a) / h + (N + 0 + t) = (y - a) / h + t + N by ring, Int.ceil_add_intCast,
        ceil_eq_of_not_edge hb'.1 h0 h1]; ring

end Layout
end OracleCount.RegularSecond
