module

public import RegularSecond.LineSpline.Lower

/-! # Lower bounds for the loss at every number of bins, and localization -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Spline (local_window drift_small)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v : ℝ → ℝ} {C h : ℝ} {m n : ℕ}

/-- On most of the integers the loss is at least the risk up to a small factor. -/
def LowA (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop := ∀ m : ℕ, (n:ℝ) ^ (1 / 4 : ℝ) ≤ m → m ≤ n ^ 2 →
  bias f (1 / m) 0 + m / n - 1 / 240 * (m / n) ≤ lossAt f m X

/-- The same near m₀, with a small error. -/
def LowB (f v : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop := ∀ m : ℕ, CloseTo (pr v) n m →
  bias f (1 / m) 0 + m / n - bestCount (pr v) n ^ (1 / 2 + 1 / 100 : ℝ) / n ≤ lossAt f m X

def LowAt (a : ℕ → ℝ) (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∀ m : ℕ, (n:ℝ) ^ (1 / 4 : ℝ) ≤ m → m ≤ n ^ 2 →
    bias f (1 / m) (a m) + m / n - 1 / 240 * (m / n) ≤ loss f (1/m) (a m) X

theorem low_rare_at (a : ℕ → ℝ) (D : Dens U f v C) : ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ¬ LowAt a f X} ≤ ENNReal.ofReal (1/n) := by
  have hR : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  set R := ∫ x, f x ^ 2 with hRd
  suffices H : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^(1/4:ℝ) ≤ m → m ≤ n^2 →
      bias f (1/m) (a m) + m/n - m*(1+(1/240*n-1))/n^2 = bias f (1/m) (a m) + m/n - 1/240*(m/n) by
    refine Filter.Eventually.mp H ((lower_rare_at a D (fun n => {m : ℕ | (n:ℝ) ^ (1 / 4 : ℝ) ≤ m ∧ m ≤ n ^ 2})
    (fun n _ => 1 / 240 * n - 1) (c := 1 / 480 ^ 2 / (2 * (6 * R + 2))) (s := 1 / 4) (by positivity)
    (by norm_num) ?_).mono ?_)
    · filter_upwards [eventually_ge_atTop 480] with n hn m ⟨h1, h2⟩
      have hn' : (480:ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0:ℝ) < n := by linarith
      have hp : 0 < (n:ℝ) ^ (1 / 4 : ℝ) := by positivity
      have hm : (0:ℝ) < m := hp.trans_le h1
      refine ⟨by exact_mod_cast hm, h2, by linarith, ?_⟩
      have hq : (n:ℝ) ^ (1 / 4 : ℝ) ≤ n := by
        calc _ ≤ (n:ℝ) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = _ := rpow_one _
      have hv0 : 0 < vb f n (1 / m) := by unfold vb; positivity
      have hv : vb f n (1 / m) ≤ (6 * R + 2) * (n ^ 2 / (n:ℝ) ^ (1 / 4 : ℝ)) := by
        have a1 : 1 / (m:ℝ) ≤ 1 / (n:ℝ) ^ (1 / 4 : ℝ) := one_div_le_one_div_of_le hp h1
        have a2 : (n:ℝ) ≤ n ^ 2 / (n:ℝ) ^ (1 / 4 : ℝ) := by
          rw [le_div_iff₀ hp, pow_two]; gcongr
        calc _ ≤ 6 * n ^ 2 * (1 / (n:ℝ) ^ (1 / 4 : ℝ)) * R + 2 * (n ^ 2 / (n:ℝ) ^ (1 / 4 : ℝ)) := by
              unfold vb; gcongr
          _ = _ := by ring
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ 1 / 480 ^ 2 / (2 * (6 * R + 2)) * (n:ℝ) ^ (1 / 4 : ℝ) *
            (2 * ((6 * R + 2) * (n ^ 2 / (n:ℝ) ^ (1 / 4 : ℝ)))) := by gcongr
        _ = (1 / 480 * n) ^ 2 := by field_simp
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2
    · intro n hn he
      refine (measure_mono ?_).trans hn
      intro X hx h
      exact hx fun m h1 h2 => (he m h1 h2).ge.trans (h m ⟨h1,h2⟩)
  filter_upwards [eventually_gt_atTop 0] with n hn m _ _
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

theorem lowA_rare (D : Dens U f v C) : ∀ᶠ n : ℕ in atTop,
    sampleLaw f n {X | ¬ LowA f X} ≤ ENNReal.ofReal (1/n) :=
  low_rare_at (fun _ => 0) D

theorem lowA_likely (D : Dens U f v C) : Likely f fun _ X => LowA f X := by
  exact tendsto_measure_of_le (u := fun n : ℕ => 1 / (n:ℝ))
    (by simpa only [one_div, Pi.inv_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)
    (lowA_rare D)

theorem lowB_likely (D : Dens U f v C) : Likely f fun _ X => LowB f v X := by
  have hA := D.energy_pos
  have hR : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  set R := ∫ x, f x ^ 2 with hRd
  set a := (slopeEnergy (pr v) / 6) ^ (1 / 3 : ℝ)
  have ha : 0 < a := by positivity
  refine (lower_likely D (fun n => {m : ℕ | CloseTo (pr v) n m})
    (fun n m => bestCount (pr v) n ^ (1 / 2 + 1 / 100 : ℝ) * n / m - 1)
    (c := a ^ (1 / 50 : ℝ) / (32 * (12 * R + 2))) (s := 1 / 150) (by positivity) (by norm_num) ?_).mono ?_
  · filter_upwards [near_menu hA, Noise.menu_facts, eventually_ge_atTop 1,
      (tendsto_bestCount hA).eventually_ge_atTop 1, ceil_facts hA,
      (tendsto_bestCount_rpow hA (show (0:ℝ) < 1 / 2 + 1 / 100 by norm_num)).eventually_ge_atTop 4]
      with n h1 h2 h3 h4 h5 h6 m hm
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h3
    have hn : (0:ℝ) < n := by linarith
    obtain ⟨m1, m2⟩ := h2.2 m (h1 m hm)
    have hMn : bestCount (pr v) n ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast (h2.2 _ (h1 _ h5.1)).2)
    have e := bestCount_eq hA n
    obtain ⟨b1, b2⟩ := abs_le.mp (show |(m:ℝ) - bestCount (pr v) n| ≤ _ from hm)
    set M := bestCount (pr v) n
    have hM : 0 < M := by linarith
    have hm0 : (0:ℝ) < m := by exact_mod_cast m1
    set p := M ^ (1 / 2 + 1 / 100 : ℝ) with hp
    have k1 : p * n / (2 * M) ≤ p * n / m := by gcongr; linarith
    have k2 : 1 ≤ p * n / (4 * M) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have k3 : p * n / (4 * M) ≤ p * n / m - 1 := by
      have : p * n / (2 * M) = 2 * (p * n / (4 * M)) := by field_simp; ring
      linarith
    refine ⟨m1, m2.trans (Nat.le_self_pow two_ne_zero n), by linarith, ?_⟩
    have hv0 : 0 < vb f n (1 / m) := by unfold vb; positivity
    have hv : vb f n (1 / m) ≤ (12 * R + 2) * (n ^ 2 / M) := by
      have a1 : 1 / (m:ℝ) ≤ 2 / M := by
        rw [div_le_div_iff₀ hm0 hM]; linarith
      have a2 : (n:ℝ) ≤ n ^ 2 / M := by
        rw [le_div_iff₀ hM, pow_two]; gcongr
      calc _ ≤ 6 * n ^ 2 * (2 / M) * R + 2 * (n ^ 2 / M) := by unfold vb; gcongr
        _ = _ := by ring
    have e2 : a ^ (1 / 50 : ℝ) * (n:ℝ) ^ (1 / 150 : ℝ) = M ^ (1 / 50 : ℝ) := by
      rw [e, mul_rpow ha.le (by positivity), ← rpow_mul hn.le]; norm_num
    have e3 : p ^ 2 = M * M ^ (1 / 50 : ℝ) := by
      rw [hp, ← rpow_natCast, ← rpow_mul hM.le, ← rpow_one_add' hM.le (by norm_num)]; norm_num
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, e2]
    calc _ ≤ M ^ (1 / 50 : ℝ) / (32 * (12 * R + 2)) * (2 * ((12 * R + 2) * (n ^ 2 / M))) := by gcongr
      _ = (p * n / (4 * M)) ^ 2 := by rw [div_pow, mul_pow, e3]; field_simp; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) k3 2
  · filter_upwards [near_menu hA, Noise.menu_facts, eventually_gt_atTop 0] with n h1 h2 hn X hX m hm
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hm0 : (0:ℝ) < m := by exact_mod_cast (h2.2 m (h1 m hm)).1
    refine le_trans (le_of_eq ?_) (hX m hm)
    field_simp; ring

/-- For more than n² bins no luck is needed: nearly every observation is alone in its bin. -/
theorem loss_huge (D : Dens U f v C) (hm : 0 < m) (hn : 0 < n) (X : Fin n → ℝ) :
    (m:ℝ) / n - 2 * top v ≤ lossAt f m X := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (0:ℝ) < 1 / m := by positivity
  have hR : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [lossAt, loss_eq_sum hh D.h1.sq]
  have h1 : (n:ℝ) ≤ ∑ i, ∑ k, if bin (1 / (m:ℝ)) 0 (X k) = bin (1 / (m:ℝ)) 0 (X i) then (1:ℝ) else 0 := by
    calc (n:ℝ) = ∑ _i : Fin n, (1:ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have := Finset.single_le_sum (f := fun k => if bin (1 / (m:ℝ)) 0 (X k) = bin (1 / (m:ℝ)) 0 (X i)
          then (1:ℝ) else 0) (fun k _ => by positivity) (Finset.mem_univ i)
        simpa using this
  have h2 : ∑ i, mass f (1 / m) 0 (bin (1 / (m:ℝ)) 0 (X i)) ≤ n * (top v * (1 / m)) := by
    calc _ ≤ ∑ _i : Fin n, top v * (1 / (m:ℝ)) := Finset.sum_le_sum fun i _ => by
          rw [mass]
          calc _ ≤ ∫ _ in cell (1 / (m:ℝ)) 0 (bin (1 / (m:ℝ)) 0 (X i)), top v :=
                setIntegral_mono D.integrable.integrableOn
                  (integrableOn_const (volume_cell_ne_top _)) D.le_top
            _ = _ := by rw [setIntegral_const, volume_cell hh, smul_eq_mul, mul_comm]
      _ = _ := by simp
  set S₁ := ∑ i, ∑ k, if bin (1 / (m:ℝ)) 0 (X k) = bin (1 / (m:ℝ)) 0 (X i) then (1:ℝ) else 0
  set S₂ := ∑ i, mass f (1 / m) 0 (bin (1 / (m:ℝ)) 0 (X i))
  have h3 : (m:ℝ) / n ≤ S₁ / (n ^ 2 * (1 / m)) := by
    calc (m:ℝ) / n = n / (n ^ 2 * (1 / m)) := by field_simp
      _ ≤ _ := by gcongr
  have h4 : 2 * S₂ / (n * (1 / m)) ≤ 2 * top v := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- **Far from m₀ the loss is at least the least risk.** -/
theorem far_big (D : Dens U f v C) : ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, LowA f X → ∀ m : ℕ, 0 < m →
    ¬ CloseTo (pr v) n m → floorRisk (pr v) n ≤ lossAt f m X := by
  have hA := D.energy_pos
  obtain ⟨r, hr, hb⟩ := bias_ge D
  obtain ⟨c, hc, hb'⟩ := bias_all D
  rw [← pr_energy] at hb
  set A := slopeEnergy (pr v)
  set a := (A / 6) ^ (1 / 3 : ℝ)
  have ha : 0 < a := by positivity
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  filter_upwards [eventually_ge_atTop 1, (tendsto_bestCount hA).eventually_ge_atTop (2 * r),
    Spline.ord_small a (a := -(2 / 3)) (b := 0) (ε := c / r ^ 2 / 2) (by norm_num) (by positivity),
    Spline.ord_small a (a := 1 / 3) (b := 1) (ε := 1 / 4) (by norm_num) (by norm_num),
    Spline.ord_small 1 (a := 1 / 4) (b := 1 / 3) (ε := a) (by norm_num) ha,
    eventually_ge_atTop ⌈4 * top v⌉₊]
    with n h1 h2 h3 h4 h5 h6 X hX m hm hcl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hn : (0:ℝ) < n := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have e : bestCount (pr v) n = a * (n:ℝ) ^ (1 / 3 : ℝ) := bestCount_eq hA n
  have e3 : bestCount (pr v) n ^ 3 = A * n / 6 := bestCount_cube hA n
  have g1 := h4 _ ⟨by positivity, le_rfl⟩
  have g2 := h5 ((n:ℝ) ^ (1 / 4 : ℝ)) ⟨by positivity, by simp⟩
  have g3 := h3 (a * (n:ℝ) ^ (-(2 / 3) : ℝ)) ⟨by positivity, le_rfl⟩
  have g4 : 4 * top v ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast h6)
  rw [rpow_one] at g1
  rw [rpow_zero, mul_one] at g3
  have e4 : a * (n:ℝ) ^ (-(2 / 3) : ℝ) = bestCount (pr v) n / n := by
    rw [e, mul_div_assoc, ← rpow_sub_one hn.ne']; norm_num
  rw [e4] at g3
  rw [← e] at g1 g2
  rw [CloseTo, not_le, lt_abs] at hcl
  rw [floorRisk]
  set M := bestCount (pr v) n
  have hM : 0 < M := by linarith
  have hbias : bias f (1 / m) 0 ≤ lossAt f m X := by
    rw [lossAt, loss_eq (by positivity) D.h1.sq]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  have key (hrm : r ≤ m) : 3 / 8 * (M ^ 3 / (n * m ^ 2)) ≤ bias f (1 / m) 0 := by
    refine le_trans (le_of_eq ?_) (hb m hrm)
    rw [e3]; field_simp; ring
  rcases hcl with hcl | hcl
  · -- many bins
    have hrm : r ≤ m := by
      have : (r:ℝ) ≤ m := by linarith
      exact_mod_cast this
    by_cases hm2 : m ≤ n ^ 2
    · refine le_trans ?_ (hX m (by linarith) hm2)
      have k := key hrm
      have hx : 3 / 2 * M ≤ m := by linarith
      have k2 : 3 / 2 * M / n ≤ 3 / 8 * (M ^ 3 / (n * m ^ 2)) + 239 / 240 * (m / n) := by
        rw [show 3 / 8 * (M ^ 3 / (n * (m:ℝ) ^ 2)) + 239 / 240 * (m / n) =
          (3 / 8 * M ^ 3 / m ^ 2 + 239 / 240 * m) / n by field_simp]
        refine div_le_div_of_nonneg_right ?_ hn.le
        rcases le_total (m:ℝ) (2 * M) with h7 | h7
        · have : M / 12 ≤ 3 / 8 * M ^ 3 / m ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            calc M / 12 * (m:ℝ) ^ 2 ≤ M / 12 * (2 * M) ^ 2 := by gcongr
              _ ≤ _ := by nlinarith [pow_pos hM 3]
          linarith
        · have : 0 ≤ 3 / 8 * M ^ 3 / (m:ℝ) ^ 2 := by positivity
          linarith
      linarith
    · refine le_trans ?_ (loss_huge D hm h1 X)
      have k1 : (n:ℝ) ^ 2 ≤ m := by exact_mod_cast (not_le.mp hm2).le
      have k2 : (n:ℝ) ≤ m / n := by rw [le_div_iff₀ hn]; nlinarith
      have k3 : 3 / 2 * M / n ≤ 1 / 2 := by rw [div_le_iff₀ hn]; linarith
      linarith
  · refine le_trans ?_ hbias
    have hx : (m:ℝ) ≤ M / 2 := by linarith
    by_cases hrm : r ≤ m
    · refine le_trans ?_ (key hrm)
      rw [mul_div_assoc', div_le_div_iff₀ hn (by positivity)]
      have : (m:ℝ) ^ 2 ≤ (M / 2) ^ 2 := by gcongr
      calc 3 / 2 * M * (n * (m:ℝ) ^ 2) ≤ 3 / 2 * M * (n * (M / 2) ^ 2) := by gcongr
        _ = _ := by ring
    · refine le_trans ?_ (hb' m hm)
      have : (m:ℝ) ≤ r := by exact_mod_cast (not_le.mp hrm).le
      calc 3 / 2 * M / n = 3 / 2 * (M / n) := by ring
        _ ≤ 3 / 2 * (c / r ^ 2 / 2) := by gcongr
        _ ≤ c / r ^ 2 := by have : 0 < c / (r:ℝ) ^ 2 := by positivity
                            linarith
        _ ≤ _ := by gcongr

/-- **Localization from lower bounds alone.** -/
theorem loc_low (hA : 0 < slopeEnergy (pr v)) {K : ℝ} (hK : 0 ≤ K) : ∀ᶠ n : ℕ in atTop, ∀ (y : ℝ),
    ∀ m ∈ menu n, -(1 / 60 * smoothRisk (pr v) n m) ≤ y →
      (CloseTo (pr v) n m → -(2 * bestCount (pr v) n ^ (11 / 20 : ℝ) / n +
        K * (n:ℝ) ^ (-(112 / 100) : ℝ) * |(m:ℝ) - bestCount (pr v) n|) ≤ y) →
      smoothRisk (pr v) n m + y ≤ floorRisk (pr v) n → m ∈ window (pr v) (1 / 20) n := by
  classical
  filter_upwards [local_window hA hK, menu_pos, eventually_ge_atTop 1] with n h1 h2 h3 y m hm hy hy' hle
  have g (k : ℕ) (hk : k ∈ menu n) : 0 ≤ gap (pr v) n k := gap_nonneg hA h3 (by exact_mod_cast h2 k hk)
  have gg (k : ℕ) : smoothRisk (pr v) n k = floorRisk (pr v) n + gap (pr v) n k := by rw [gap]; ring
  have hyn : y ≤ 0 := by have := g m hm; have := gg m; linarith
  have hM := bestCount_nonneg (pr v) n
  have hs (k : ℕ) : 0 ≤ smoothRisk (pr v) n k := by unfold smoothRisk; positivity
  refine h1 (fun k => if k = m then y else 0) (fun k hk => ?_) (fun k hk => ?_) m hm fun k hk => ?_
  · split_ifs with h
    · rw [h, abs_of_nonpos hyn]; linarith
    · rw [abs_zero]; have := hs k; positivity
  · split_ifs with h
    · subst h; rw [abs_of_nonpos hyn]; linarith [hy' hk]
    · rw [abs_zero]; positivity
  · rw [ite_eq_left rfl]
    split_ifs with h
    · rw [h]
    · have := g k hk; have := gg k; linarith

end OracleCount.RegularSecond.LineSpline
