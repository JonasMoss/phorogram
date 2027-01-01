import LogNeeded.Groups
import LogNeeded.Rough

/-! # The logarithm is needed in the worst case

`log_lower`: K ≈ (n / log n)^(1/3) groups with K² cells each. The cells have the length K^(-3) ≈ log n / n. The sum of
order 2/3 is at most 3 (9a²)^(1/3) for a spike of height a, whatever K is. No spike can be found, and the loss is of order
K^(-2). -/

open Set MeasureTheory Function Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.LogNeeded
open LocalMinimax RoughRisk

theorem through_self {m : ℕ} {a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (S : Finset ℕ) : Through m a S (spikes m a S) :=
  ⟨spikes_meas, fun x => (spikes_near hm ha x).trans (by linarith), fun _ _ h => h, fun _ h => h⟩

theorem through_sq {m : ℕ} {a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (ha1 : a ≤ 1/2) (S : Finset ℕ) :
    Through m a S fun x => spikes m a S x ^ 2 := by
  refine ⟨spikes_meas.pow_const 2, fun x => ?_, fun _ _ h => by rw [h], fun _ h => by rw [h, one_pow]⟩
  have h := abs_le.mp (spikes_near (S := S) hm ha x)
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2]

/-- The sizes that are used. -/
theorem numbers : ∀ᶠ n : ℕ in atTop, 0 < Real.log n ∧ 1 ≤ ((n:ℝ)/Real.log n)^(1/3:ℝ) ∧
    (n:ℝ)^(1/4:ℝ) ≤ (((n:ℝ)/Real.log n)^(1/3:ℝ))^2/4 := by
  have h1 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).bound one_pos
  have h2 := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).eventually_ge_atTop 4
  have h3 := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h3.eventually h1, h3.eventually h2, eventually_ge_atTop 2] with n h1 h2 hn
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos hn1
  rw [one_mul, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity)] at h1
  have e : (n:ℝ)^(3/4:ℝ) ≤ n/Real.log n := by
    rw [le_div_iff₀ hl]
    calc _ ≤ (n:ℝ)^(3/4:ℝ) * (n:ℝ)^(1/4:ℝ) := by gcongr
      _ = n := by rw [← Real.rpow_add hn0]; norm_num
  have e2 : (n:ℝ)^(1/4:ℝ) ≤ ((n:ℝ)/Real.log n)^(1/3:ℝ) := by
    calc _ = ((n:ℝ)^(3/4:ℝ))^(1/3:ℝ) := by rw [← Real.rpow_mul hn0.le]; norm_num
      _ ≤ _ := by gcongr
  exact ⟨hl, by linarith, by nlinarith⟩

/-- **The lower bound (log n / n)^(2/3)** for densities between 1/2 and M with small sums of order 2/3. -/
theorem log_lower {M v : ℝ} (hM : 1 < M) (hv : 0 < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ est : (Fin n → ℝ) → ℝ → ℝ, Measurable (uncurry est) →
      ∃ f, Measurable f ∧ (∀ x, 1/2 ≤ f x ∧ f x ≤ M) ∧ ∫ x in (0:ℝ)..1, f x = 1 ∧
        (∀ F, Family F → rough f F ≤ v) ∧ (∀ F, Family F → rough (fun x => f x ^ 2) F ≤ v) ∧
        ENNReal.ofReal (c * (Real.log n / n)^(2/3:ℝ)) ≤ risk est f := by
  set a := min (min (1/2) (M-1)) (v^3/243) with had
  have ha : 0 < a := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have ha1 : a ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have ha2 : a ≤ M-1 := (min_le_left _ _).trans (min_le_right _ _)
  have ha3 : a ≤ v^3/243 := min_le_right _ _
  refine ⟨a^2/16, by positivity, ?_⟩
  filter_upwards [numbers, eventually_ge_atTop 1] with n ⟨hl, hy1, hy2⟩ hn est hest
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < (n:ℝ)/Real.log n := by positivity
  set y := ((n:ℝ)/Real.log n)^(1/3:ℝ) with hy
  have y3 : y^3 = n/Real.log n := by rw [hy, ← Real.rpow_mul_natCast hq.le]; norm_num
  set K := ⌈y⌉₊ with hKd
  have hyK : y ≤ K := Nat.le_ceil y
  have hK2 : (K:ℝ) ≤ 2*y := by have := Nat.ceil_lt_add_one (zero_le_one.trans hy1); linarith
  have hK0 : (0:ℝ) < K := by linarith
  have hK : 0 < K := by exact_mod_cast hK0
  have hG : 0 < K^2 := by positivity
  have hm : 0 < K*K^2 := by positivity
  have em : ((K*K^2:ℕ):ℝ) = (K:ℝ)^3 := by push_cast; ring
  obtain ⟨θ, h⟩ := groups (n := n) hK hG ha.le ha1 (by
    rw [em]
    calc (1 + a^2/(K:ℝ)^3)^n ≤ (Real.exp (a^2/(K:ℝ)^3))^n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          linarith [Real.add_one_le_exp (a^2/(K:ℝ)^3)]
      _ = Real.exp (n * (a^2/(K:ℝ)^3)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (Real.log n * (1/4)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (n:ℝ)/Real.log n ≤ (K:ℝ)^3 := by rw [← y3]; gcongr
          rw [div_le_iff₀ hl] at h1
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          have h2 : a^2 ≤ 1/4 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h2 hn0.le]
      _ = (n:ℝ)^(1/4:ℝ) := (Real.rpow_def_of_pos hn0 _).symm
      _ ≤ y^2/4 := hy2
      _ ≤ _ := by push_cast; gcongr) hest
  have hb (x) := abs_le.mp (spikes_near (S := chosen θ) hm ha.le x)
  have hr {g : ℝ → ℝ} (hg : Through (K*K^2) a (chosen θ) g) (F) (hF : Family F) : rough g F ≤ v := by
    refine (rough_spikes hm hg hF).trans ?_
    rw [chosen_card, em]
    have h1 : (9*a^2/(K:ℝ)^3)^(1/3:ℝ) ≤ v/(3*K) := by
      calc _ ≤ ((v/(3*K))^3)^(1/3:ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            have : 9*a^2*27 ≤ v^3 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (K:ℝ)^3)]
        _ = _ := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
    calc _ ≤ 3*K*(v/(3*K)) := by gcongr
      _ = v := by field_simp
  refine ⟨_, spikes_meas, fun x => ⟨?_, ?_⟩, spikes_mass hm (chosen_lt θ), hr (through_self hm ha.le _),
    hr (through_sq hm ha.le ha1 _), le_trans (ENNReal.ofReal_le_ofReal ?_) h⟩
  · linarith [(hb x).1]
  · linarith [(hb x).2]
  · have e : (Real.log n / n)^(2/3:ℝ) = 1/y^2 := by
      rw [hy, ← Real.rpow_mul_natCast hq.le, ← inv_div, Real.inv_rpow hq.le, one_div]; norm_num
    rw [e]; push_cast
    have h0 : 0 < y := by linarith
    rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (K:ℝ)^2 ≤ (2*y)^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg a)]

end OracleCount.LogNeeded
