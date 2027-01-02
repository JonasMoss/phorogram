import FlatPrice.Path
import PrunedTree.RoughCell

/-! # The roots of the clusters are cheap

`fresh_le`: the heights of all new roots have together at most 8/(K log n) times the number of levels times the squared
distance of f from its average. At a new root the height differs from the one at the old root by at least half of itself,
and the interval has mass at least K log n / (2n). So the lower limit for the mass pays for the number of levels. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.PrunedTree.Flat
open PrunedTree.Good (rest)
open GeneralPilot hiding bias
variable {n : ℕ} {K : ℝ} {f : ℝ → ℝ} {i J : ℕ × ℕ} {T : Finset (ℕ × ℕ)}

theorem rest_nonneg (hf : MemLp f 2 unitVol) (hi : Inside i) : 0 ≤ rest f i := by
  have h1 : IntegrableOn f (cell i) := by rw [IntegrableOn, ← unit_bin hi]; exact (hf.integrable one_le_two).restrict
  have h2 : IntegrableOn (fun x => f x ^ 2) (cell i) := by rw [IntegrableOn, ← unit_bin hi]; exact hf.integrable_sq.restrict
  have hv : volume (cell i) ≠ ⊤ := by simp [cell]
  set c := 2^i.1 * mass f i with hc
  have h3 : 0 ≤ ∫ x in cell i, (f x ^ 2 - 2 * c * f x + c^2) :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => by nlinarith [sq_nonneg (f x - c)]
  have h4 : ∫ x in cell i, (f x ^ 2 - 2 * c * f x + c^2) = (∫ x in cell i, f x ^ 2) - 2 * c * mass f i + (2^i.1)⁻¹ * c^2 := by
    have a1 : ∫ x in cell i, (f x ^ 2 - 2 * c * f x) = (∫ x in cell i, f x ^ 2) - 2 * c * mass f i :=
      (integral_sub h2 (h1.const_mul (2*c))).trans (by rw [integral_const_mul]; rfl)
    have a2 : ∫ _ in cell i, c^2 = (2^i.1)⁻¹ * c^2 := by rw [setIntegral_const, cell_real, smul_eq_mul]
    rw [← a1, ← a2]
    exact integral_add (h2.sub (h1.const_mul (2*c))) (integrableOn_const hv)
  have h5 : (2^i.1)⁻¹ * c^2 = 2^i.1 * mass f i ^ 2 := by rw [hc]; field_simp
  rw [h4, h5] at h3
  rw [rest]; rw [hc] at h3; linarith

theorem rest_halves (hf : MemLp f 2 unitVol) (hi : Inside i) :
    rest f i = coef f i ^ 2 + (rest f (low i) + rest f (high i)) := by
  have e1 := mass_adds (hf.integrable one_le_two) i hi
  have e2 : ∫ x in cell i, f x ^ 2 = (∫ x in cell (low i), f x ^ 2) + ∫ x in cell (high i), f x ^ 2 :=
    mass_adds (f := fun x => f x ^ 2) hf.integrable_sq i hi
  simp only [rest]
  rw [e1, e2, coef_eq, haar, mul_pow, Real.sq_sqrt (by positivity)]
  have a : (low i).1 = i.1+1 := rfl
  have b : (high i).1 = i.1+1 := rfl
  rw [a, b, pow_succ]; ring

theorem rest_top (h1 : ∫ x in (0:ℝ)..1, f x = 1) : rest f (0,0) = (∫ x in (0:ℝ)..1, f x ^ 2) - 1 := by
  rw [rest, mass_top h1, intervalIntegral.integral_of_le zero_le_one]; simp [cell]

/-- **The bias of a tree** is the sum over its leaves. -/
theorem bias_leaves (hT : IsTree n T) (hf : MemLp f 2 unitVol) (h1 : ∫ x in (0:ℝ)..1, f x = 1) :
    bias f T = ∑ q ∈ leaves T, rest f q := by
  rw [hT.sum_leaves, rest_top h1, bias, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [rest_halves hf (hT i hi).1.1]; ring

/-- The leaves cost 1/n more than the cuts. -/
theorem noise_leaves (hT : IsTree n T) (hf : Integrable f unitVol) (h1 : ∫ x in (0:ℝ)..1, f x = 1) :
    ∑ q ∈ leaves T, noise f n q = 1/n + ∑ i ∈ T, noise f n i := by
  rw [hT.sum_leaves]
  congr 1
  · simp [noise, mass_top h1]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have a : (low i).1 = i.1+1 := rfl
    have b : (high i).1 = i.1+1 := rfl
    simp only [noise]; rw [a, b, mass_adds hf i (hT i hi).1.1, pow_succ]; ring

/-- The squared distance of the height at i from the one at J, times the length of i. -/
def jump (f : ℝ → ℝ) (J i : ℕ × ℕ) : ℝ := (2^i.1)⁻¹ * (2^i.1 * mass f i - 2^J.1 * mass f J)^2

theorem jump_nonneg (J i : ℕ × ℕ) : 0 ≤ jump f J i := by unfold jump; positivity

theorem jump_halves (hf : Integrable f unitVol) (hi : Inside i) :
    jump f J (low i) + jump f J (high i) = jump f J i + coef f i ^ 2 := by
  have a : (low i).1 = i.1+1 := rfl
  have b : (high i).1 = i.1+1 := rfl
  have h : (2:ℝ)^i.1 ≠ 0 := by positivity
  simp only [jump]
  rw [a, b, mass_adds hf i hi, coef_eq, haar, mul_pow, Real.sq_sqrt (by positivity), pow_succ]
  field_simp; ring

/-- The height at a new root. -/
theorem noise_jump (hn : 2 ≤ n) (hK : 0 < K) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hJ : Inside J) (hi : Heavy K f n i)
    (h : ¬ Near f n J i) : noise f n i ≤ 8/(K * Real.log n) * jump f J i := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hb : K * Real.log n ≤ 2 * (n * mass f i) := hi.2
  have hKl : 0 < K * Real.log n := by positivity
  have hm : 0 < mass f i := by by_contra hc; nlinarith
  have h2 : (0:ℝ) < 2^i.1 := by positivity
  set a := 2^i.1 * mass f i with ha
  set b := 2^J.1 * mass f J with hb'
  have ha0 : 0 < a := by positivity
  have hb0 : 0 ≤ b := mul_nonneg (by positivity) (mass_nonneg h0 hJ)
  have h3 : a^2 ≤ 4 * (a-b)^2 := by
    have h4 : ¬ (b ≤ 2*a ∧ a ≤ 2*b) := fun ⟨u, v⟩ => h (by
      constructor <;> simp only [noise] <;> rw [← ha, ← hb', ← mul_div_assoc] <;> gcongr)
    rcases not_and_or.mp h4 with h4 | h4 <;> nlinarith
  rw [noise, jump, ← ha, ← hb', div_mul_eq_mul_div, div_le_div_iff₀ hn0 hKl]
  calc a * (K * Real.log n) ≤ a * (2 * (n * mass f i)) := by gcongr
    _ = 2 * ((2^i.1)⁻¹ * a^2) * n := by rw [ha]; field_simp
    _ ≤ 2 * ((2^i.1)⁻¹ * (4 * (a-b)^2)) * n := by gcongr
    _ = _ := by ring

/-- **The heights of all new roots.** -/
theorem fresh_le (hn : 2 ≤ n) (hK : 0 < K) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hf : MemLp f 2 unitVol) (d : ℕ)
    (J i : ℕ × ℕ) (hJ : Inside J) (hi : Inside i) :
    fresh K f n (fun _ => noise f n) d J i ≤ 8/(K * Real.log n) * (jump f J i + d * rest f i) := by
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set c := 8/(K * Real.log n) with hc
  have hc0 : 0 < c := by positivity
  induction d generalizing J i with
  | zero => simpa [fresh] using mul_nonneg hc0.le (jump_nonneg J i)
  | succ d ih =>
    have hr := rest_halves hf hi
    have r0 := rest_nonneg hf hi
    have r1 := rest_nonneg hf hi.low
    have r2 := rest_nonneg hf hi.high
    have hcf := sq_nonneg (coef f i)
    have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have key (J) : jump f J (low i) + d * rest f (low i) + (jump f J (high i) + d * rest f (high i)) ≤
        jump f J i + (d+1) * rest f i := by
      have := jump_halves (J := J) (hf.integrable one_le_two) hi
      nlinarith [mul_nonneg hd hcf]
    simp only [fresh]
    split_ifs with h1 h2
    · refine (add_le_add (ih J _ hJ hi.low) (ih J _ hJ hi.high)).trans ?_
      rw [← mul_add]; push_cast
      exact mul_le_mul_of_nonneg_left (key J) hc0.le
    · have h3 := noise_jump hn hK h0 hJ h1 h2
      have h4 := add_le_add (ih i _ hi hi.low) (ih i _ hi hi.high)
      have h5 := mul_le_mul_of_nonneg_left (key i) hc0.le
      have h6 : jump f i i = 0 := by simp [jump]
      rw [← mul_add] at h4
      rw [h6, zero_add] at h5
      push_cast
      rw [mul_add]; linarith
    · exact mul_nonneg hc0.le (add_nonneg (jump_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) r0))

end OracleCount.PrunedTree.Flat
