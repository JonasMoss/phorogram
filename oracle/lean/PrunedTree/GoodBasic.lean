import PrunedTree.Defs

/-! # Masses and coefficients on the dyadic levels

The halves of a dyadic interval, and the energy of the averages: it grows from one level to the next by the sum of the
squared Haar coefficients. -/

open Set MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace OracleCount.PrunedTree.Good

variable {f : ℝ → ℝ} {j k : ℕ}

theorem cell_meas (i : ℕ × ℕ) : MeasurableSet (cell i) := measurableSet_Ioc

theorem cell_sub (hk : k < 2^j) : cell (j,k) ⊆ Set.Ioc 0 1 := by
  intro x hx
  have h2 : (0:ℝ) < 2^j := by positivity
  have h3 : ((k:ℝ)+1) ≤ 2^j := by exact_mod_cast hk
  exact ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ((div_le_one h2).mpr h3)⟩

theorem cell_vol (i : ℕ × ℕ) : volume (cell i) = ENNReal.ofReal (1/2^i.1) := by
  rw [cell, Real.volume_Ioc]; congr 1; ring

theorem left_eq (j k : ℕ) : cell (j+1, 2*k) = Set.Ioc ((k:ℝ)/2^j) (((k:ℝ)+1/2)/2^j) := by
  simp only [cell]; push_cast; congr 1 <;> rw [pow_succ] <;> field_simp

theorem right_eq (j k : ℕ) : cell (j+1, 2*k+1) = Set.Ioc (((k:ℝ)+1/2)/2^j) (((k:ℝ)+1)/2^j) := by
  simp only [cell]; push_cast; congr 1 <;> rw [pow_succ] <;> field_simp; ring

theorem halves (j k : ℕ) : cell (j+1, 2*k) ∪ cell (j+1, 2*k+1) = cell (j,k) := by
  rw [left_eq, right_eq, cell]
  exact Set.Ioc_union_Ioc_eq_Ioc (by gcongr; linarith) (by gcongr; linarith)

theorem left_sub (j k : ℕ) : cell (j+1, 2*k) ⊆ cell (j,k) := by rw [← halves j k]; exact Set.subset_union_left

theorem right_sub (j k : ℕ) : cell (j+1, 2*k+1) ⊆ cell (j,k) := by rw [← halves j k]; exact Set.subset_union_right

theorem halves_disj (j k : ℕ) : Disjoint (cell (j+1, 2*k)) (cell (j+1, 2*k+1)) := by
  rw [left_eq, right_eq]; exact Set.Ioc_disjoint_Ioc_of_le le_rfl

theorem mass_split (hf : IntegrableOn f (Set.Ioc 0 1)) (hk : k < 2^j) :
    mass f (j,k) = mass f (j+1, 2*k) + mass f (j+1, 2*k+1) := by
  have h := hf.mono_set (cell_sub hk)
  rw [← halves] at h
  rw [mass, ← halves, setIntegral_union (halves_disj j k) (cell_meas _) (h.mono_set subset_union_left)
    (h.mono_set subset_union_right)]
  rfl

/-- The masses of the halves from the mass and the coefficient. -/
theorem mass_halves (hf : IntegrableOn f (Set.Ioc 0 1)) (hk : k < 2^j) :
    mass f (j+1, 2*k) = (mass f (j,k) - coef f (j,k) / √(2^j)) / 2 ∧
    mass f (j+1, 2*k+1) = (mass f (j,k) + coef f (j,k) / √(2^j)) / 2 := by
  have h2 : √((2:ℝ)^j) ≠ 0 := by positivity
  have h3 : coef f (j,k) / √(2^j) = mass f (j+1, 2*k+1) - mass f (j+1, 2*k) := by rw [coef]; field_simp
  rw [h3, mass_split hf hk]; constructor <;> ring

theorem mass_nonneg (h0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x) (hk : k < 2^j) : 0 ≤ mass f (j,k) :=
  setIntegral_nonneg (cell_meas _) fun _ hx => h0 _ (Set.Ioc_subset_Icc_self (cell_sub hk hx))

theorem sum_double {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ k ∈ range (2*m), g k = ∑ k ∈ range m, (g (2*k) + g (2*k+1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- The sum of the squared coefficients of a level. -/
def level (f : ℝ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ range (2^j), coef f (j,k) ^ 2

/-- The integral of the squared averages of level j. -/
def energy (f : ℝ → ℝ) (j : ℕ) : ℝ := 2^j * ∑ k ∈ range (2^j), mass f (j,k) ^ 2

theorem level_nonneg (f : ℝ → ℝ) (j : ℕ) : 0 ≤ level f j := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_succ (hf : IntegrableOn f (Set.Ioc 0 1)) (j : ℕ) : energy f (j+1) = energy f j + level f j := by
  rw [energy, energy, level, pow_succ' (2:ℝ) j, pow_succ' (2:ℕ) j, sum_double, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨h1, h2⟩ := mass_halves hf (mem_range.mp hk)
  have h3 : √((2:ℝ)^j)^2 = 2^j := Real.sq_sqrt (by positivity)
  have h4 : √((2:ℝ)^j) ≠ 0 := by positivity
  generalize √((2:ℝ)^j) = q at h1 h2 h3 h4
  rw [h1, h2, ← h3]; field_simp; ring

theorem energy_zero : energy f 0 = (∫ x in (0:ℝ)..1, f x)^2 := by
  simp [energy, mass, cell, intervalIntegral.integral_of_le]

theorem energy_eq (hf : IntegrableOn f (Set.Ioc 0 1)) (h1 : ∫ x in (0:ℝ)..1, f x = 1) (j : ℕ) :
    energy f j = 1 + ∑ i ∈ range j, level f i := by
  induction j with
  | zero => simp [energy_zero, h1]
  | succ j ih => rw [energy_succ hf, ih, sum_range_succ, add_assoc]

/-- The unit interval is made of the dyadic intervals of a level. -/
theorem lintegral_cells (g : ℝ → ℝ≥0∞) (j : ℕ) :
    ∫⁻ x in Set.Ioc 0 1, g x = ∑ k ∈ range (2^j), ∫⁻ x in cell (j,k), g x := by
  have h : ∀ m : ℕ, ∫⁻ x in Set.Ioc 0 ((m:ℝ)/2^j), g x = ∑ k ∈ range m, ∫⁻ x in cell (j,k), g x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hd : Disjoint (Set.Ioc (0:ℝ) ((m:ℝ)/2^j)) (cell (j,m)) := Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hu : Set.Ioc (0:ℝ) ((m:ℝ)/2^j) ∪ cell (j,m) = Set.Ioc 0 (((m+1:ℕ):ℝ)/2^j) := by
        rw [cell, Set.Ioc_union_Ioc_eq_Ioc (by positivity) (by gcongr; linarith)]
        push_cast; rfl
      rw [sum_range_succ, ← ih, ← hu, lintegral_union (cell_meas _) hd]
  rw [← h (2^j)]; congr 2; push_cast; rw [div_self (by positivity)]

/-- Every point of (0,1] is in an interval of level j. -/
theorem exists_cell (j : ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) 1) : ∃ k < 2^j, x ∈ cell (j,k) := by
  have h2 : (0:ℝ) < 2^j := by positivity
  have h3 : 0 < ⌈x*2^j⌉₊ := Nat.ceil_pos.mpr (mul_pos hx.1 h2)
  have h4 : ⌈x*2^j⌉₊ ≤ 2^j := Nat.ceil_le.mpr (by push_cast; nlinarith [hx.2])
  refine ⟨⌈x*2^j⌉₊ - 1, by omega, ?_⟩
  have h5 : ((⌈x*2^j⌉₊ - 1 : ℕ):ℝ) = ⌈x*2^j⌉₊ - 1 := by rw [Nat.cast_sub h3]; simp
  simp only [cell, h5]
  constructor
  · rw [div_lt_iff₀ h2]; linarith [Nat.ceil_lt_add_one (mul_pos hx.1 h2).le]
  · rw [le_div_iff₀ h2]; linarith [Nat.le_ceil (x*2^j)]

end OracleCount.PrunedTree.Good
