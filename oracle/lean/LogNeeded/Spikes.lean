import ClassRisk.Many

/-! # Spikes that do not change the mass

Cut [0,1] into m cells. `bump m k` is 1 on the left half of the cell k, -1 on its right half, and 0 elsewhere.
`spikes m a S` is 1 plus a times these functions for the cells in S. It is a density if 0 ≤ a ≤ 1. -/

open Set MeasureTheory Function
noncomputable section
namespace OracleCount.LogNeeded

/-- The cell k of m. -/
def box (m k : ℕ) : Set ℝ := Ioc ((k:ℝ)/m) ((k+1)/m)

/-- A spike: 1 on the left half of the cell and -1 on the right half. -/
def bump (m k : ℕ) (x : ℝ) : ℝ :=
  (Ioc ((k:ℝ)/m) ((k+1/2)/m)).indicator 1 x - (Ioc ((k+1/2:ℝ)/m) ((k+1)/m)).indicator 1 x

/-- The density 1 with a spike of height a in each cell of S. -/
def spikes (m : ℕ) (a : ℝ) (S : Finset ℕ) (x : ℝ) : ℝ := 1 + a * ∑ k ∈ S, bump m k x

variable {m k j : ℕ} {a x : ℝ} {S : Finset ℕ}

theorem bump_meas : Measurable (bump m k) :=
  (measurable_one.indicator measurableSet_Ioc).sub (measurable_one.indicator measurableSet_Ioc)

theorem spikes_meas : Measurable (spikes m a S) :=
  ((Finset.measurable_fun_sum _ fun _ _ => bump_meas).const_mul a).const_add 1

theorem half_lt (hm : 0 < m) (k : ℕ) : (k:ℝ)/m < (k+1/2)/m ∧ (k+1/2:ℝ)/m < (k+1)/m := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  constructor <;> gcongr <;> linarith

theorem bump_left (hx : x ∈ Ioc ((k:ℝ)/m) ((k+1/2)/m)) : bump m k x = 1 := by
  rw [bump, indicator_of_mem hx, indicator_of_notMem fun h : x ∈ Ioc _ _ => absurd h.1 (not_lt.mpr hx.2)]; simp

theorem bump_right (hx : x ∈ Ioc ((k+1/2:ℝ)/m) ((k+1)/m)) : bump m k x = -1 := by
  rw [bump, indicator_of_mem hx, indicator_of_notMem fun h : x ∈ Ioc _ _ => absurd hx.1 (not_lt.mpr h.2)]; simp

theorem box_cases (hx : x ∈ box m k) : x ∈ Ioc ((k:ℝ)/m) ((k+1/2)/m) ∨ x ∈ Ioc ((k+1/2:ℝ)/m) ((k+1)/m) :=
  (le_or_gt x ((k+1/2)/m)).imp (fun h => ⟨hx.1, h⟩) fun h => ⟨h, hx.2⟩

theorem bump_out (hm : 0 < m) (hx : x ∉ box m k) : bump m k x = 0 := by
  obtain ⟨h1, h2⟩ := half_lt hm k
  rw [bump, indicator_of_notMem fun h : x ∈ Ioc _ _ => hx ⟨h.1, h.2.trans h2.le⟩,
    indicator_of_notMem fun h : x ∈ Ioc _ _ => hx ⟨h1.trans h.1, h.2⟩, sub_zero]

theorem bump_sq (hm : 0 < m) (k : ℕ) (x : ℝ) : bump m k x ^ 2 = (box m k).indicator 1 x := by
  by_cases h : x ∈ box m k
  · rw [indicator_of_mem h]
    rcases box_cases h with h | h
    · rw [bump_left h]; simp
    · rw [bump_right h]; simp
  · rw [indicator_of_notMem h, bump_out hm h]; simp

theorem box_unique (hm : 0 < m) (h : x ∈ box m k) (h' : x ∈ box m j) : k = j := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := h.1.trans_le h'.2
  have h2 := h'.1.trans_le h.2
  rw [div_lt_div_iff_of_pos_right hm0] at h1 h2
  have h3 : k < j + 1 := by exact_mod_cast h1
  have h4 : j < k + 1 := by exact_mod_cast h2
  omega

theorem bump_mul (hm : 0 < m) (h : k ≠ j) (x : ℝ) : bump m k x * bump m j x = 0 := by
  by_cases h1 : x ∈ box m k
  · rw [bump_out hm fun h2 => h (box_unique hm h1 h2), mul_zero]
  · rw [bump_out hm h1, zero_mul]

theorem spikes_mem (hm : 0 < m) (hk : k ∈ S) (hx : x ∈ box m k) : spikes m a S x = 1 + a * bump m k x := by
  rw [spikes, Finset.sum_eq_single_of_mem k hk fun j _ hj => bump_out hm fun h => hj (box_unique hm h hx)]

theorem spikes_out (hm : 0 < m) (hx : ∀ k ∈ S, x ∉ box m k) : spikes m a S x = 1 := by
  rw [spikes, Finset.sum_eq_zero fun k hk => bump_out hm (hx k hk)]; simp

theorem spikes_insert (hk : k ∉ S) (x : ℝ) : spikes m a (insert k S) x = spikes m a S x + a * bump m k x := by
  rw [spikes, spikes, Finset.sum_insert hk]; ring

theorem spikes_near (hm : 0 < m) (ha : 0 ≤ a) (x : ℝ) : |spikes m a S x - 1| ≤ a := by
  by_cases h : ∃ k ∈ S, x ∈ box m k
  · obtain ⟨k, hk, hx⟩ := h
    rw [spikes_mem hm hk hx]
    rcases box_cases hx with h | h
    · rw [bump_left h]; simp [abs_of_nonneg ha]
    · rw [bump_right h]; simp [abs_of_nonneg ha]
  · push Not at h
    rw [spikes_out hm h]; simpa

theorem box_sub (hm : 0 < m) (hk : k < m) : box m k ⊆ Ioc 0 1 := fun x hx => by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  exact ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ((div_le_one hm0).mpr (by exact_mod_cast hk))⟩

theorem box_vol (hm : 0 < m) : volume.real (box m k) = 1/m := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [box, Real.volume_real_Ioc_of_le (by gcongr; linarith)]; ring

theorem bump_bdd (hm : 0 < m) (x : ℝ) : |bump m k x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, bump_sq hm]
  exact indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) x

theorem bump_zero (hm : 0 < m) (hk : k < m) : ∫ x in Ioc (0:ℝ) 1, bump m k x = 0 := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨h1, h2⟩ := half_lt hm k
  have hi (u v : ℝ) : Integrable ((Ioc u v).indicator (1 : ℝ → ℝ)) (volume.restrict (Ioc 0 1)) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ioc
  have hs := box_sub hm hk
  have e {u v : ℝ} (huv : u ≤ v) (h : Ioc u v ⊆ Ioc 0 1) :
      ∫ x in Ioc (0:ℝ) 1, (Ioc u v).indicator (1 : ℝ → ℝ) x = v - u := by
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr h]
    simp [huv]
  simp only [bump]
  rw [integral_sub (hi _ _) (hi _ _), e h1.le fun x h => hs ⟨h.1, h.2.trans h2.le⟩,
    e h2.le fun x h => hs ⟨h1.trans h.1, h.2⟩]
  ring

theorem bump_int (hm : 0 < m) : Integrable (bump m k) (volume.restrict (Ioc 0 1)) :=
  (integrable_const (1:ℝ)).mono' bump_meas.aestronglyMeasurable (ae_of_all _ fun x => bump_bdd hm x)

theorem spikes_mass (hm : 0 < m) (hS : ∀ k ∈ S, k < m) : ∫ x in (0:ℝ)..1, spikes m a S x = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  simp only [spikes]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun k _ => bump_int hm).const_mul a),
    integral_const_mul, integral_finsetSum _ fun k _ => bump_int hm, Finset.sum_eq_zero fun k hk => bump_zero hm (hS k hk)]
  simp

end OracleCount.LogNeeded
