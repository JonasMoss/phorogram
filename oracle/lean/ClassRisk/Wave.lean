import ClassRisk.Basic

/-! # Many small waves

`wave m a s` is 1 + a s(i) sin(2πmx) on the cell [i/m, (i+1)/m). With |s| ≤ 1 and a small multiple of m^(-α) for a it
satisfies |f(x+h) - f(x)| ≤ L h^α, so it is in the class for every p. -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.ClassRisk

variable {s : ℕ → ℝ} {m : ℕ} {a : ℝ}

/-- The signed sine. -/
def signed (s : ℕ → ℝ) (u : ℝ) : ℝ := s ⌊u⌋₊ * Real.sin (2*Real.pi*u)

theorem sin_lip (u v : ℝ) : |Real.sin u - Real.sin v| ≤ |u - v| := by
  have := Real.lipschitzWith_sin.dist_le_mul u v
  simpa [Real.dist_eq] using this

theorem sin_nat (k : ℕ) : Real.sin (2*Real.pi*k) = 0 := by
  have := Real.sin_nat_mul_pi (2*k)
  rw [← this]; congr 1; push_cast; ring

theorem signed_lip (hs : ∀ k, |s k| ≤ 1) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) :
    |signed s u - signed s v| ≤ 2*Real.pi*(v-u) := by
  have hpi := Real.pi_pos
  have key (k : ℕ) (x y : ℝ) (hxy : x ≤ y) : |s k| * |Real.sin (2*Real.pi*x) - Real.sin (2*Real.pi*y)| ≤ 2*Real.pi*(y-x) := by
    refine (mul_le_of_le_one_left (abs_nonneg _) (hs k)).trans ((sin_lip _ _).trans_eq ?_)
    rw [abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  by_cases h : ⌊u⌋₊ = ⌊v⌋₊
  · rw [signed, signed, h, ← mul_sub, abs_mul]
    exact key _ _ _ huv
  · have h1 : ⌊u⌋₊ < ⌊v⌋₊ := (Nat.floor_le_floor huv).lt_of_ne h
    have h2 : u ≤ ⌊v⌋₊ := (Nat.lt_of_floor_lt h1).le
    have h3 : (⌊v⌋₊:ℝ) ≤ v := Nat.floor_le (h0.trans huv)
    have k1 := key ⌊u⌋₊ _ _ h2
    have k2 := key ⌊v⌋₊ _ _ h3
    rw [sin_nat, sub_zero, ← abs_mul] at k1
    rw [sin_nat, zero_sub, abs_neg, ← abs_mul] at k2
    refine (abs_sub _ _).trans ?_
    unfold signed
    linarith

theorem signed_bdd (hs : ∀ k, |s k| ≤ 1) (u : ℝ) : |signed s u| ≤ 1 := by
  rw [signed, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans (Real.abs_sin_le_one _)

theorem signed_holder (hs : ∀ k, |s k| ≤ 1) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {u t : ℝ} (h0 : 0 ≤ u) (ht : 0 < t) :
    |signed s (u+t) - signed s u| ≤ 2*Real.pi*t^α := by
  have hpi := Real.pi_gt_three
  rcases le_total t 1 with h1 | h1
  · have := signed_lip hs h0 (by linarith : u ≤ u+t)
    rw [abs_sub_comm, add_sub_cancel_left] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa using Real.rpow_le_rpow_of_exponent_ge ht h1 hα1
  · have h2 : 1 ≤ t^α := Real.one_le_rpow h1 hα.le
    have := (abs_sub _ _).trans (add_le_add (signed_bdd hs (u+t)) (signed_bdd hs u))
    nlinarith

theorem signed_meas : Measurable (signed s) :=
  ((measurable_from_nat (f := s)).comp Nat.measurable_floor).mul
    (Real.measurable_sin.comp (measurable_const.mul measurable_id))

/-- The density with waves. -/
def wave (m : ℕ) (a : ℝ) (s : ℕ → ℝ) (x : ℝ) : ℝ := 1 + a * signed s (m*x)

theorem wave_meas : Measurable (wave m a s) :=
  measurable_const.add (measurable_const.mul (signed_meas.comp (measurable_const.mul measurable_id)))

theorem wave_near (hs : ∀ k, |s k| ≤ 1) (ha : 0 ≤ a) (x : ℝ) : |wave m a s x - 1| ≤ a := by
  rw [wave, add_sub_cancel_left, abs_mul, abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha (signed_bdd hs _)

/-- The i-th cell. -/
def cell (m i : ℕ) : Set ℝ := Ioc ((i:ℝ)/m) ((i+1:ℕ)/m)

theorem cell_len (m i : ℕ) : ((i+1:ℕ):ℝ)/m - (i:ℝ)/m = 1/m := by push_cast; ring

theorem signed_cell (hm : 0 < m) {i : ℕ} {x : ℝ} (hx : x ∈ Icc ((i:ℝ)/m) ((i+1:ℕ)/m)) :
    signed s (m*x) = s i * Real.sin (2*Real.pi*(m*x)) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : (i:ℝ) ≤ m*x := by have := (div_le_iff₀ hm0).mp hx.1; linarith
  have h2 : m*x ≤ (i+1:ℕ) := by have := (le_div_iff₀ hm0).mp hx.2; linarith
  rcases h2.eq_or_lt with h2 | h2
  · rw [signed, h2, sin_nat]; simp
  · rw [signed, (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans h1)).mpr ⟨h1, by push_cast at h2; exact h2⟩]

theorem signed_int (hs : ∀ k, |s k| ≤ 1) (u v : ℝ) : IntervalIntegrable (fun x => signed s (m*x)) volume u v := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (signed_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa using signed_bdd hs (m*x)

theorem cell_zero (hm : 0 < m) (i : ℕ) : ∫ x in ((i:ℝ)/m)..((i+1:ℕ)/m), signed s (m*x) = 0 := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hle : (i:ℝ)/m ≤ (i+1:ℕ)/m := by gcongr; simp
  rw [intervalIntegral.integral_congr (g := fun x => s i * Real.sin (2*Real.pi*m*x)) fun x hx => by
    rw [uIcc_of_le hle] at hx
    beta_reduce
    rw [signed_cell hm hx, mul_assoc (2*Real.pi)], intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y => Real.sin y) (by positivity), integral_sin]
  have e (k : ℕ) : 2*Real.pi*m*((k:ℝ)/m) = k*(2*Real.pi) := by field_simp
  rw [e, e, Real.cos_nat_mul_two_pi, Real.cos_nat_mul_two_pi]; simp

theorem cell_sq (hm : 0 < m) (i : ℕ) :
    ∫ x in ((i:ℝ)/m)..((i+1:ℕ)/m), Real.sin (2*Real.pi*(m*x))^2 = 1/(2*m) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hpi := Real.pi_pos
  simp only [← mul_assoc]
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.sin y^2) (by positivity), integral_sin_sq]
  have e (k : ℕ) : 2*Real.pi*m*((k:ℝ)/m) = 2*Real.pi*k := by field_simp
  rw [e, e, sin_nat, sin_nat, smul_eq_mul]; push_cast; field_simp; ring

theorem wave_mass (hm : 0 < m) (hs : ∀ k, |s k| ≤ 1) : ∫ x in (0:ℝ)..1, wave m a s x = 1 := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun x => signed s (m*x))
    (a := fun i : ℕ => (i:ℝ)/m) (n := m) fun k _ => signed_int hs _ _
  simp only [cell_zero hm, Finset.sum_const_zero, Nat.cast_zero, zero_div] at h
  rw [div_self (Nat.cast_pos.mpr hm).ne'] at h
  simp only [wave]
  rw [intervalIntegral.integral_add (by simp) ((signed_int hs _ _).const_mul _), intervalIntegral.integral_const_mul, ← h]
  simp

/-- **The waves are in the class.** -/
theorem wave_class (hm : 0 < m) (hs : ∀ k, |s k| ≤ 1) {α p L c : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hp : 0 < p)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcL : 2*Real.pi*c ≤ L) : InClass α p L (wave m (c*(m:ℝ)^(-α)) s) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 ≤ c*(m:ℝ)^(-α) := by positivity
  have ha1 : c*(m:ℝ)^(-α) ≤ 1 := (mul_le_of_le_one_left (by positivity) hc1).trans (Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith))
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hcL
  have hn (x : ℝ) := abs_le.mp (wave_near (m := m) hs ha x)
  refine .of_bdd (C := 2) wave_meas (fun x => by linarith [(hn x).1]) (fun x => by linarith [(hn x).2])
    (wave_mass hm hs) fun h hh => ?_
  have h0 := hh.1
  calc _ ≤ ∫⁻ _x in Icc 0 (1-h), ENNReal.ofReal ((L*h^α)^p) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx => ENNReal.ofReal_le_ofReal ?_
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
        have h2 := signed_holder hs hα hα1 (mul_nonneg hm0.le hx.1) (mul_pos hm0 h0)
        rw [wave, wave, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg ha, mul_add]
        have e : (m:ℝ)^(-α) * (m*h)^α = h^α := by
          rw [Real.mul_rpow hm0.le h0.le, ← mul_assoc, ← Real.rpow_add hm0]; simp
        calc _ ≤ c*(m:ℝ)^(-α) * (2*Real.pi*(m*h)^α) := by gcongr
          _ = 2*Real.pi*c * ((m:ℝ)^(-α) * (m*h)^α) := by ring
          _ ≤ _ := by rw [e]; gcongr
    _ ≤ _ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (by linarith))

end OracleCount.ClassRisk
