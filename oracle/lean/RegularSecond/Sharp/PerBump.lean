module

public import RegularSecond.Sharp.BadMass
public import RegularSecond.Sharp.Drift
public import RegularSecond.Sharp.GainMean

/-! # One bump: mean and size of the swing -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace Layout
variable (L : Layout) {h a : ℝ} {n : ℕ}

theorem measurableSet_S (j : ℕ) : MeasurableSet (L.S j) := measurableSet_Icc

theorem f_ind (j : ℕ) (y : ℝ) : L.f y * ind (L.S j) y = L.bump j y := by
  by_cases hy : y ∈ L.S j
  · rw [ind, indicator_of_mem hy, mul_one, L.f_eq hy]
  · rw [ind, indicator_of_notMem hy, mul_zero, L.bump_zero hy]

theorem integrable_bump_sq (j : ℕ) : Integrable fun y => L.bump j y ^ 2 := by
  have h1 : (fun y => L.bump j y ^ 2) = fun y => L.bump j y * L.bump j y := by ext; ring
  rw [h1]
  refine integrable_mul_bdd (L.integrable_bump j) (L.continuous_bump j).measurable (B := 2)
    fun y => ?_
  rw [abs_of_nonneg (L.bump_nonneg j y)]
  by_cases hy : y ∈ L.S j
  · rw [← L.f_eq hy]; exact L.f_le y
  · rw [L.bump_zero hy]; norm_num

theorem shift_eq (hh : 0 < h) (j : ℕ) : ∫ x, L.f x * shiftL L.f (L.S j) h a x =
    binSq (L.bump j) h (a - h / 2) - binSq (L.bump j) h a := by
  have hg := L.integrable_bump j
  rw [binSq, binSq, ← integral_sub (integrable_binSq hh hg _) (integrable_binSq hh hg _)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [← mul_sub, ← integral_sub (integrable_mul_eqb hg _ _ _) (integrable_mul_eqb hg _ _ _),
    shiftL, ← L.f_ind j x, mul_assoc, ← integral_const_mul (ind (L.S j) x)]
  congr 2; ext y
  rw [shiftK, ← L.f_ind j y]; ring

theorem bump_drift (hh : 0 < h) {j : ℕ} (hw : h ≤ L.w j) :
    binSq (L.bump j) h a - binSq (L.bump j) h (a - h / 2) ≤ 3600 * h ^ 4 := by
  have w0 := L.w_pos j
  have p0 := L.p_pos j
  have h1 := binSq_drift (g := L.bump j) (g' := L.bump' j) (b := 15 * (L.p j / L.w j ^ 2))
    (l := 120 * (L.p j / L.w j ^ 3)) (c := L.x j) (d := L.x j + L.w j) hh (by positivity)
    (by positivity) (by linarith) (L.hasDerivAt_bump j) (fun x => ?_) (fun x y => ?_)
    (fun x hx => L.bump_zero hx) (L.integrable_bump j) (L.integrable_bump_sq j) a
  · refine h1.trans ?_
    have h2 : L.x j + L.w j - L.x j + 3 * h ≤ 4 * L.w j := by linarith
    have h3 : (L.p j / L.w j ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (L.p_div_sq_le j)
    calc _ ≤ 15 * (L.p j / L.w j ^ 2) * (120 * (L.p j / L.w j ^ 3)) * h ^ 4 * (4 * L.w j) / 2 := by
          gcongr
      _ = 3600 * (L.p j / L.w j ^ 2) ^ 2 * h ^ 4 := by field_simp; ring
      _ ≤ _ := by
          have : 0 ≤ h ^ 4 := by positivity
          nlinarith
  · rw [bump', abs_mul, abs_of_pos (by positivity : 0 < L.p j / L.w j ^ 2)]
    nlinarith [abs_psi'_le ((x - L.x j) / L.w j), (by positivity : 0 < L.p j / L.w j ^ 2)]
  · rw [bump', bump', ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < L.p j / L.w j ^ 2)]
    refine (mul_le_mul_of_nonneg_left (psi'_lip _ _) (by positivity)).trans_eq ?_
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos w0]
    field_simp

/-- The mean swing is at most of order h³. -/
theorem mean_swing_le (hh : 0 < h) (hn : 0 < n) {j : ℕ} (hw : h ≤ L.w j) :
    ∫ X, swing L.f (L.S j) h a X ∂sampleLaw L.f n ≤ 7200 * h ^ 3 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [mean_swing L.density hh hn (L.measurableSet_S j), L.shift_eq hh, ← mul_neg, neg_sub]
  have h1 := L.bump_drift (a := a) hh hw
  have h2 : (1 + 1 / (n:ℝ)) / h ≤ 2 / h := by
    have : 1 / (n:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn1
    gcongr; linarith
  calc _ ≤ (1 + 1 / (n:ℝ)) / h * (3600 * h ^ 4) := by gcongr
    _ ≤ 2 / h * (3600 * h ^ 4) := by gcongr
    _ = _ := by field_simp; ring

/-- The middle of a bump is high. -/
theorem f_ge {j : ℕ} {y : ℝ} (h1 : L.x j + L.w j / 4 ≤ y) (h2 : y ≤ L.x j + 3 * L.w j / 4) :
    L.p j / L.w j ≤ L.f y := by
  have w0 := L.w_pos j
  have p0 := L.p_pos j
  rw [L.f_eq (j := j) ⟨by linarith, by linarith⟩, bump]
  refine le_mul_of_one_le_right (by positivity) (one_le_psi ?_ ?_)
  · rw [le_div_iff₀ w0]; linarith
  · rw [div_le_iff₀ w0]; linarith

theorem law_ge {j : ℕ} {u v : ℝ} (huv : u ≤ v) (h1 : L.x j + L.w j / 4 ≤ u)
    (h2 : v ≤ L.x j + 3 * L.w j / 4) : (v - u) * (L.p j / L.w j) ≤
      (volume.withDensity fun x => ENNReal.ofReal (L.f x)).real (Ioc u v) := by
  rw [L.density.law_real measurableSet_Ioc]
  have := setIntegral_mono_on (integrableOn_const (C := L.p j / L.w j) measure_Ioc_lt_top.ne)
    L.integrable_f.integrableOn (measurableSet_Ioc (a := u) (b := v))
    fun y hy => L.f_ge (h1.trans hy.1.le) (hy.2.trans h2)
  rwa [setIntegral_const, Real.volume_real_Ioc_of_le huv, smul_eq_mul] at this

/-- Half a bin around y is separated from y by exactly one of the two partitions. -/
theorem separated (hh : 0 < h) {j : ℕ} (hw : 16 * h ≤ L.w j) {y : ℝ}
    (hy : y ∈ Ioc (L.x j + 3 * L.w j / 8) (L.x j + 5 * L.w j / 8)) :
    h * L.p j / (2 * L.w j) ≤ (volume.withDensity fun x => ENNReal.ofReal (L.f x)).real
      {x | 1 ≤ |shiftK (L.S j) h a x y|} := by
  have w0 := L.w_pos j
  have hp := L.density.isProbability
  obtain ⟨u1, u2⟩ := (bin_eq_iff (h := h) (a := a) (x := y) hh).mp rfl
  obtain ⟨v1, v2⟩ := (bin_eq_iff (h := h) (a := a - h / 2) (x := y) hh).mp rfl
  set i := bin h a y
  set k := bin h (a - h / 2) y
  have hyS : y ∈ L.S j := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hik : k = i ∨ k = i + 1 := by
    have h1 : (k:ℝ) < i + 2 := by
      by_contra h'; nlinarith
    have h2 : (i:ℝ) - 1 < k := by
      by_contra h'; nlinarith
    have h1' : k < i + 2 := by exact_mod_cast h1
    have h2' : i - 1 < k := by exact_mod_cast h2
    omega
  have key (u v : ℝ) (huv : v - u = h / 2) (hu1 : a + i * h ≤ u) (hv1 : v ≤ a + (i + 1) * h)
      (hd : v ≤ a - h / 2 + k * h ∨ a - h / 2 + (k + 1) * h ≤ u) :
      h * L.p j / (2 * L.w j) ≤ (volume.withDensity fun x => ENNReal.ofReal (L.f x)).real
        {x | 1 ≤ |shiftK (L.S j) h a x y|} := by
    have h1 := L.law_ge (j := j) (u := u) (v := v) (by linarith) (by linarith [hy.1])
      (by linarith [hy.2])
    rw [huv] at h1
    refine le_trans (le_of_eq (by field_simp)) (h1.trans (measureReal_mono fun x hx => ?_))
    have hxS : x ∈ L.S j := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have b1 : bin h a x = i := (bin_eq_iff hh).mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have b2 : bin h (a - h / 2) x ≠ k := fun h' => by
      obtain ⟨c1, c2⟩ := (bin_eq_iff hh).mp h'
      rcases hd with hd | hd <;> linarith [hx.1, hx.2]
    change 1 ≤ |shiftK (L.S j) h a x y|
    rw [shiftK, ind, indicator_of_mem hxS, indicator_of_mem hyS, eqb, eqb, ite_eq_right b2,
      ite_eq_left b1]
    norm_num
  rcases hik with hk | hk
  · refine key (a + i * h + h / 2) (a + (i + 1) * h) (by ring) (by linarith) le_rfl (Or.inr ?_)
    rw [hk]; linarith
  · refine key (a + i * h) (a + i * h + h / 2) (by ring) le_rfl (by linarith) (Or.inl ?_)
    rw [hk]; push_cast; linarith

/-- The swing has the size of the noise of the bump. -/
theorem abs_swing_ge (hh : 0 < h) (hn : 2 ≤ n) {j : ℕ} (hw : 16 * h ≤ L.w j)
    (hp : L.p j ≤ 1 / 2) (hc : 24 ≤ n * (h * L.p j / L.w j)) :
    L.p j / √(L.w j) / (600 * (n * √h)) ≤
      ∫ X, |swing L.f (L.S j) h a X| ∂sampleLaw L.f n := by
  have w0 := L.w_pos j
  have w1 := L.w_le j
  have p0 := L.p_pos j
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpr := L.density.isProbability
  have hS : (volume.withDensity fun x => ENNReal.ofReal (L.f x)).real (L.S j) ≤ 1/2 := by
    rw [L.density.law_real (L.measurableSet_S j)]
    refine le_trans (le_of_eq ?_) hp
    rw [← L.integral_bump j, ← integral_indicator (L.measurableSet_S j)]
    congr 1; ext y
    rw [← L.f_ind j y, ind]
    by_cases hy : y ∈ L.S j
    · rw [indicator_of_mem hy, indicator_of_mem hy, mul_one]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  have hA := L.law_ge (j := j) (u := L.x j + 3 * L.w j / 8) (v := L.x j + 5 * L.w j / 8)
    (by linarith) (by linarith) (by linarith)
  have hhw : h / L.w j ≤ 1 / 16 := by rw [div_le_iff₀ w0]; linarith
  have hc2 : n * (h * L.p j / L.w j) ≤ n * L.p j / 16 := by
    have : n * (h * L.p j / L.w j) = n * L.p j * (h / L.w j) := by ring
    rw [this]; nlinarith [mul_pos hn' p0]
  have h1 := noise_lower (n := n) hn (c := 1 / (n ^ 2 * h)) (by positivity)
    (measurable_shiftK (measurableSet_Icc : MeasurableSet (L.S j)) h a)
    (l := fun x => 2 / (n * h) * shiftL L.f (L.S j) h a x)
    ((measurable_shiftL L.continuous_f.measurable measurableSet_Icc h a).const_mul _)
    (B := 1) (D := 2 / (n * h)) (shiftK_bdd _ _ _) (fun x => ?_) (shiftK_comm _ _ _)
    (S := L.S j) (A := Ioc (L.x j + 3 * L.w j / 8) (L.x j + 5 * L.w j / 8)) measurableSet_Icc
    measurableSet_Ioc (fun x hx y => by
      rw [shiftK, ind, indicator_of_notMem (show x ∉ Icc _ _ from hx), zero_mul, zero_mul]) hS
    (q := h * L.p j / (2 * L.w j)) (r := L.p j / 4) (by positivity) (by positivity)
    (le_trans (le_of_eq (by field_simp; ring)) hA) (fun y hy => L.separated hh hw hy)
    (by have : n * (h * L.p j / (2 * L.w j)) = n * (h * L.p j / L.w j) / 2 := by ring
        rw [this]; linarith) (by linarith)
  · change _ ≤ 192 * ∫ X, |swing L.f (L.S j) h a X| ∂sampleLaw L.f n at h1
    have e1 : √(h * L.p j / (2 * L.w j) * (L.p j / 4)) = L.p j * √h / (√8 * √(L.w j)) := by
      rw [← Real.sqrt_mul (by norm_num), show h * L.p j / (2 * L.w j) * (L.p j / 4) =
        L.p j ^ 2 * h / (8 * L.w j) by ring, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq p0.le]
    rw [e1] at h1
    have e2 : √(8:ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have e3 : 1 / ((n:ℝ) ^ 2 * h) * (n * (L.p j * √h / (√8 * √(L.w j)))) =
        L.p j / √(L.w j) / (√8 * (n * √h)) := by
      have : h = √h * √h := (Real.mul_self_sqrt hh.le).symm
      have h0 : 0 < √h := Real.sqrt_pos.mpr hh
      have h2 : 0 < √(L.w j) := Real.sqrt_pos.mpr w0
      have h3 : (0:ℝ) < √8 := by positivity
      rw [show 1 / ((n:ℝ) ^ 2 * h) = 1 / (n ^ 2 * (√h * √h)) by rw [← this]]
      field_simp
    rw [e3] at h1
    have e4 : L.p j / √(L.w j) / (3 * (n * √h)) ≤ L.p j / √(L.w j) / (√8 * (n * √h)) := by
      gcongr
    have e5 : L.p j / √(L.w j) / (3 * (n * √h)) =
        200 * (L.p j / √(L.w j) / (600 * (n * √h))) := by field_simp; norm_num
    have e6 : 0 ≤ L.p j / √(L.w j) / (600 * (n * √h)) := by positivity
    linarith
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (n * h))]
    exact mul_le_of_le_one_right (by positivity) (shiftL_bdd L.density _ h a x)

end Layout
end OracleCount.RegularSecond
