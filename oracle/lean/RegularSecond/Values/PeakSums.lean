module

public import RegularSecond.Values.Steps
public import RegularSecond.Values.Lens

/-! # A peak around j/N: its bin averages

$ρ=Φ'$ with $Φ(y)=κθ(jNy-j^2)$. A grid near N has at most one edge i/m in the support of Φ, so
$m\sum(\int_Iρ)^2=2m\,Φ(i/m)^2$. With $κ^2=A/(24N^3j^4)$ this is at most `lead` minus a constant, with
equality if i = j and $|N/m-1|\le j^{-2}$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

variable {m N j : ℕ} {A κ : ℝ} {θ θ₁ : ℝ → ℝ}

/-- The local variable. -/
def loc (j N : ℕ) (y : ℝ) : ℝ := j * N * y - j ^ 2

/-- The level that the peak produces. -/
def level (A : ℝ) (j N : ℕ) : ℝ := A / (4 * N ^ 2) - A / (12 * N ^ 2 * j ^ 4)

/-- Everything assumed about j, N. -/
structure Dims (j N : ℕ) : Prop where
  six : 6 ≤ j
  big : j ^ 3 ≤ N

theorem Dims.pos (H : Dims j N) : (0:ℝ) < j ∧ (0:ℝ) < N ∧ (6:ℝ) ≤ j := by
  have h1 := H.six
  have h2 : 0 < j ^ 3 := by positivity
  have h3 := H.big
  exact ⟨by exact_mod_cast (by omega : 0 < j), by exact_mod_cast (by omega : 0 < N),
    by exact_mod_cast h1⟩

/-- Two edges of one grid are far apart. -/
theorem Dims.apart (H : Dims j N) (hw : Win N m) {i i' : ℕ} (h : i < i') :
    4 < loc j N (i' / m) - loc j N (i / m) := by
  obtain ⟨p1, p2, p3⟩ := H.pos
  obtain ⟨w1, w2⟩ := hw.bounds
  have hm' : (0:ℝ) < m := by exact_mod_cast hw.1
  have h1 : (1:ℝ) ≤ i' - i := by
    have : (i:ℝ) + 1 ≤ i' := by exact_mod_cast h
    linarith
  have e : loc j N (i' / m) - loc j N (i / m) = j * N * (i' - i) / m := by rw [loc, loc]; ring
  rw [e, lt_div_iff₀ hm']
  nlinarith [mul_pos p1 p2, mul_le_mul_of_nonneg_right p3 p2.le,
    mul_le_mul_of_nonneg_left h1 (mul_pos p1 p2).le]

theorem Dims.not_both (H : Dims j N) (hw : Win N m) (hθ : ∀ w, 2 ≤ |w| → θ w = 0) {i i' : ℕ}
    (h : i ≠ i') : θ (loc j N (i / m)) = 0 ∨ θ (loc j N (i' / m)) = 0 := by
  by_contra hc
  push Not at hc
  have h1 : |loc j N (i / m)| < 2 := by by_contra h; exact hc.1 (hθ _ (not_lt.mp h))
  have h2 : |loc j N (i' / m)| < 2 := by by_contra h; exact hc.2 (hθ _ (not_lt.mp h))
  rw [abs_lt] at h1 h2
  rcases lt_or_gt_of_ne h with h | h
  · have := H.apart hw h; linarith [h1.1, h2.2]
  · have := H.apart hw h; linarith [h1.2, h2.1]

theorem Dims.ends (H : Dims j N) (hθ : ∀ w, 2 ≤ |w| → θ w = 0) :
    θ (loc j N 0) = 0 ∧ θ (loc j N 1) = 0 := by
  obtain ⟨p1, p2, p3⟩ := H.pos
  have h3 : (j:ℝ) ^ 3 ≤ N := by exact_mod_cast H.big
  constructor <;> apply hθ <;> rw [loc]
  · rw [mul_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]; nlinarith
  · have h5 : (36:ℝ) ≤ j ^ 2 := by nlinarith
    have h4 : (j:ℝ) * 6 ≤ N := by nlinarith [mul_le_mul_of_nonneg_left h5 p1.le]
    rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- The derivative of Φ. -/
def peak (κ : ℝ) (θ₁ : ℝ → ℝ) (j N : ℕ) (y : ℝ) : ℝ := κ * (j * N) * θ₁ (loc j N y)

theorem hasDerivAt_loc (j N : ℕ) (y : ℝ) : HasDerivAt (loc j N) (j * N) y := by
  have h := ((hasDerivAt_id' y).const_mul ((j:ℝ) * N)).sub_const ((j:ℝ) ^ 2)
  rw [mul_one] at h
  exact h

theorem hasDerivAt_scaled (hd : ∀ w, HasDerivAt θ (θ₁ w) w) (κ : ℝ) (j N : ℕ) (y : ℝ) :
    HasDerivAt (fun y => κ * θ (loc j N y)) (peak κ θ₁ j N y) y :=
  (((hd _).comp y (hasDerivAt_loc j N y)).const_mul κ).congr_deriv (by rw [peak]; ring)

/-- The sum over the bins. -/
theorem Dims.proj_peak (H : Dims j N) (hw : Win N m) (hd : ∀ w, HasDerivAt θ (θ₁ w) w)
    (hc : Continuous θ₁) (hθ : ∀ w, 2 ≤ |w| → θ w = 0) : proj (peak κ θ₁ j N) m =
      2 * m * κ ^ 2 * ∑ i ∈ Finset.range m, θ (loc j N (i / m)) ^ 2 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hw.1
  obtain ⟨e0, e1⟩ := H.ends hθ
  let t : ℕ → ℝ := fun i => θ (loc j N (i / m)) ^ 2
  have hcp : Continuous (peak κ θ₁ j N) := by unfold peak loc; fun_prop
  have one (i : ℕ) : (∫ x in ucell m i, peak κ θ₁ j N x) ^ 2 = κ ^ 2 * (t (i + 1) + t i) := by
    have hle : (i:ℝ) / m ≤ (i + 1) / m := by gcongr; linarith
    rw [ucell_eq, ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_scaled hd κ j N y) (hcp.intervalIntegrable _ _)]
    have h0 : θ (loc j N (i / m)) * θ (loc j N ((i + 1 : ℕ) / m)) = 0 :=
      mul_eq_zero.mpr (H.not_both hw hθ (Nat.lt_succ_self i).ne)
    simp only [t]
    push_cast at h0 ⊢
    linear_combination (-2 * κ ^ 2) * h0
  have hs : ∑ i ∈ Finset.range m, t (i + 1) = ∑ i ∈ Finset.range m, t i := by
    have h1 := Finset.sum_range_sub t m
    rw [Finset.sum_sub_distrib] at h1
    have h2 : t m = 0 := by simp only [t]; rw [div_self hm'.ne', e1]; norm_num
    have h3 : t 0 = 0 := by simp only [t]; rw [Nat.cast_zero, zero_div, e0]; norm_num
    linarith
  rw [proj, Finset.sum_congr rfl fun i _ => one i, ← Finset.mul_sum, Finset.sum_add_distrib, hs]
  ring

/-- The gap at the edge j/m. -/
theorem Dims.level_eq (H : Dims j N) (hm : 0 < m) : lead A N m - level A j N =
    2 * m * (A / (24 * N ^ 3 * j ^ 4)) * shape (1 / j ^ 2) (loc j N (j / m)) := by
  obtain ⟨p1, p2, p3⟩ := H.pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [lead, level, shape, loc]
  field_simp
  ring

/-- Each edge gains at most the difference. -/
theorem Dims.edge_le (H : Dims j N) (hA : 0 < A) (hw : Win N m) (hθ : ∀ w, 2 ≤ |w| → θ w = 0)
    (hle : ∀ w, |w| ≤ 2 → θ w ^ 2 ≤ shape (1 / (j:ℝ) ^ 2) w) (i : ℕ) :
    2 * m * (A / (24 * N ^ 3 * j ^ 4)) * θ (loc j N (i / m)) ^ 2 ≤ lead A N m - level A j N := by
  obtain ⟨p1, p2, p3⟩ := H.pos
  obtain ⟨w1, w2⟩ := hw.bounds
  have hm' : (0:ℝ) < m := by exact_mod_cast hw.1
  have hlead := lead_ge hA (Nat.cast_pos.mp p2) hm'
  rcases le_or_gt 2 |loc j N (i / m)| with h1 | h1
  · rw [hθ _ h1]
    have : 0 ≤ A / (12 * (N:ℝ) ^ 2 * j ^ 4) := by positivity
    rw [level]; simp; linarith
  rcases eq_or_ne i j with rfl | hij
  · rw [H.level_eq hw.1]
    gcongr
    exact hle _ h1.le
  have h2 := hle _ h1.le
  set w := loc j N (i / m) with hwd
  obtain ⟨a1, a2⟩ := abs_lt.mp h1
  have h3 : shape (1 / (j:ℝ) ^ 2) w ≤ 31 / 2 := by
    have u1 : 1 / (j:ℝ) ^ 2 ≤ 1 / 4 := by gcongr; nlinarith
    have u0 : 0 ≤ 1 / (j:ℝ) ^ 2 := by positivity
    have u2 : 1 / (j:ℝ) ^ 2 * w ≤ 1 / 2 := by nlinarith
    have u3 : w ^ 2 ≤ 4 := by nlinarith
    rw [shape]; nlinarith [sq_nonneg w]
  -- the distance of m from N
  set v := (m:ℝ) / N with hv
  have v0 : 0 < v := by positivity
  have v1 : 9 / 10 ≤ v := by rw [hv, le_div_iff₀ p2]; exact w1
  have v2 : v ≤ 11 / 10 := by rw [hv, div_le_iff₀ p2]; exact w2
  have h4 : j * (i - j * v) = w * v := by rw [hwd, loc, hv]; field_simp
  have h5 : |(i:ℝ) - j * v| ≤ 11 / 30 := by
    have : |(j:ℝ) * (i - j * v)| ≤ 11 / 5 := by
      rw [h4, abs_mul, abs_of_pos v0]; nlinarith [abs_nonneg w]
    rw [abs_mul, abs_of_pos p1] at this
    nlinarith [abs_nonneg ((i:ℝ) - j * v)]
  have h6 : 1 ≤ |(i:ℝ) - j| := by
    have : (1:ℤ) ≤ |(i:ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hij))
    exact_mod_cast this
  have h7 : 1 / 2 ≤ j * |v - 1| := by
    have e : (i:ℝ) - j = (i - j * v) + j * (v - 1) := by ring
    have := abs_add_le ((i:ℝ) - j * v) (j * (v - 1))
    rw [← e, abs_mul, abs_of_pos p1] at this
    linarith
  have h8 : 1 / 4 ≤ (j:ℝ) ^ 2 * (v - 1) ^ 2 := by
    rw [← sq_abs (v - 1), ← mul_pow]; nlinarith
  have h9 : 31 / 2 * v ≤ j ^ 4 * ((v - 1) ^ 2 * (2 * v + 1) / v ^ 2) := by
    have k1 : 2 ≤ (2 * v + 1) / v ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have k2 : (36:ℝ) ≤ j ^ 2 := by nlinarith
    have k3 : 9 ≤ (j:ℝ) ^ 2 * (j ^ 2 * (v - 1) ^ 2) := by nlinarith
    calc _ ≤ 9 * (2:ℝ) := by linarith
      _ ≤ (j:ℝ) ^ 2 * (j ^ 2 * (v - 1) ^ 2) * ((2 * v + 1) / v ^ 2) := by gcongr
      _ = _ := by ring
  have h10 := lead_sub (A := A) (Nat.cast_pos.mp p2) hm'
  rw [← hv] at h10
  calc _ ≤ 2 * m * (A / (24 * N ^ 3 * j ^ 4)) * (31 / 2) := by gcongr; exact h2.trans h3
    _ = A / (12 * N ^ 2 * j ^ 4) * (31 / 2 * v) := by rw [hv]; field_simp; norm_num
    _ ≤ A / (12 * N ^ 2 * j ^ 4) * (j ^ 4 * ((v - 1) ^ 2 * (2 * v + 1) / v ^ 2)) := by gcongr
    _ = lead A N m - A / (4 * N ^ 2) := by rw [h10]; field_simp
    _ ≤ _ := by
      have : 0 ≤ A / (12 * (N:ℝ) ^ 2 * j ^ 4) := by positivity
      rw [level]; linarith

theorem Dims.proj_le (H : Dims j N) (hA : 0 < A) (hκ : κ ^ 2 = A / (24 * N ^ 3 * j ^ 4))
    (hw : Win N m) (hd : ∀ w, HasDerivAt θ (θ₁ w) w)
    (hc : Continuous θ₁) (hθ : ∀ w, 2 ≤ |w| → θ w = 0)
    (hle : ∀ w, |w| ≤ 2 → θ w ^ 2 ≤ shape (1 / (j:ℝ) ^ 2) w) :
    level A j N ≤ lead A N m - proj (peak κ θ₁ j N) m := by
  rw [H.proj_peak hw hd hc hθ, hκ]
  by_cases h : ∃ i ∈ Finset.range m, θ (loc j N (i / m)) ≠ 0
  · obtain ⟨i, hi, h0⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun i' _ hne => by
      rw [(H.not_both hw hθ hne).resolve_right h0]; norm_num]
    linarith [H.edge_le hA hw hθ hle i]
  · push Not at h
    rw [Finset.sum_eq_zero fun i hi => by rw [h i hi]; norm_num]
    have h1 := H.edge_le hA hw hθ hle 0
    have : 0 ≤ 2 * m * (A / (24 * (N:ℝ) ^ 3 * j ^ 4)) * θ (loc j N ((0:ℕ) / m)) ^ 2 := by positivity
    linarith

/-- Equality for N ≤ m ≤ N+N/j². -/
theorem Dims.proj_eq (H : Dims j N) (hA : 0 < A) (hκ : κ ^ 2 = A / (24 * N ^ 3 * j ^ 4))
    (hw : Win N m) (hd : ∀ w, HasDerivAt θ (θ₁ w) w)
    (hc : Continuous θ₁) (hθ : ∀ w, 2 ≤ |w| → θ w = 0)
    (he : ∀ w, |w| ≤ 1 → θ w ^ 2 = shape (1 / (j:ℝ) ^ 2) w)
    (h1 : N ≤ m) (h2 : j ^ 2 * (m - N) ≤ N) :
    lead A N m - proj (peak κ θ₁ j N) m ≤ level A j N := by
  obtain ⟨p1, p2, p3⟩ := H.pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hw.1
  have hjm : j < m := by
    have := H.big
    have := H.six
    have : j < j ^ 3 := by nlinarith [sq_nonneg j]
    omega
  have h3 : |loc j N (j / m)| ≤ 1 := by
    have e : loc j N (j / m) = -(j ^ 2 * (m - N) / m) := by rw [loc]; field_simp; ring
    have k1 : (N:ℝ) ≤ m := by exact_mod_cast h1
    have k2 : (j:ℝ) ^ 2 * (m - N) ≤ N := by
      have : ((j ^ 2 * (m - N) : ℕ) : ℝ) ≤ N := by exact_mod_cast h2
      rwa [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow] at this
    rw [e, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith)) hm'.le),
      div_le_one hm']
    linarith
  rw [H.proj_peak hw hd hc hθ, hκ]
  have h4 : θ (loc j N (j / m)) ^ 2 ≤ ∑ i ∈ Finset.range m, θ (loc j N (i / m)) ^ 2 :=
    Finset.single_le_sum (f := fun i : ℕ => θ (loc j N (i / m)) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr hjm)
  have h5 := H.level_eq (A := A) hw.1
  rw [← he _ h3] at h5
  have h6 : 2 * m * (A / (24 * (N:ℝ) ^ 3 * j ^ 4)) * θ (loc j N (j / m)) ^ 2 ≤
    2 * m * (A / (24 * (N:ℝ) ^ 3 * j ^ 4)) * ∑ i ∈ Finset.range m, θ (loc j N (i / m)) ^ 2 := by gcongr
  linarith

end OracleCount.RegularSecond.Values
