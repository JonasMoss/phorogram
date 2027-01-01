import PrunedTree.GoodMain
import ClassRisk.Pole

/-! # A good tree at a pole

The density (1-β) x^(-β), 0 < β < 1/2, has Haar coefficients of size at most 2^(-j(1/2-β)) k^(-(1+β)). So the sum of
the powers 1/(1+β) over a level is harmonic, and `good_tree` applies with α = 1 and b = β. -/

open MeasureTheory Finset
open OracleCount.TameRisk (Shape.pow)
noncomputable section
namespace OracleCount.PrunedTree
open TameRisk.Shape ClassRisk

variable {β : ℝ} {j k : ℕ}

theorem pole_int (h1 : β < 1/2) : IntegrableOn (pow β) (Set.Ioc 0 1) :=
  (pow_dens h1).two.integrable (by norm_num)

theorem pole_sq (h1 : β < 1/2) : IntegrableOn (fun x => pow β x ^ 2) (Set.Ioc 0 1) :=
  (pow_dens h1).two.integrable_sq

theorem pole_first (h1 : β < 1/2) (j : ℕ) : |coef (pow β) (j,0)| ≤ (2:ℝ)^(-(j*(1/2-β))) := by
  have hk : 0 < 2^j := by positivity
  have h2 : mass (pow β) (j,0) = (2:ℝ)^(-(j*(1-β))) := by
    have e : ((2:ℝ)^j)⁻¹ = (2:ℝ)^(-(j:ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    rw [mass, setIntegral_congr_fun (cell_meas _) fun x hx => pow_eq (cell_sub hk hx), cell]
    simp only [Nat.cast_zero, zero_div, zero_add, one_div]
    rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero, e, ← Real.rpow_mul (by norm_num)]
    have : 1-β ≠ 0 := by linarith
    rw [show -β+1 = 1-β by ring]; field_simp
  have h0 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ pow β x := fun x _ => (pow_dens h1).nonneg x
  have h3 := mass_split (pole_int h1) hk
  have h4 := mass_nonneg (j := j+1) (k := 2*0) h0 (by positivity)
  have h5 := mass_nonneg (j := j+1) (k := 2*0+1) h0 (by rw [pow_succ]; omega)
  calc _ = √(2^j) * |mass (pow β) (j+1, 2*0+1) - mass (pow β) (j+1, 2*0)| := by
        rw [coef, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ √(2^j) * mass (pow β) (j,0) := by gcongr; rw [abs_le]; constructor <;> linarith
    _ = _ := by
        rw [h2, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; ring

/-- The mass of a half lies between its length times the values at the two ends of the interval. -/
theorem half_mass (h0 : 0 < β) (h1 : β < 1/2) (hk0 : 0 < k) (hk : k < 2^j) {i : ℕ × ℕ} (hi : i.1 = j+1)
    (hs : cell i ⊆ cell (j,k)) :
    1/2^(j+1) * ((1-β) * ((k+1)/2^j : ℝ)^(-β)) ≤ mass (pow β) i ∧
      mass (pow β) i ≤ 1/2^(j+1) * ((1-β) * ((k:ℝ)/2^j)^(-β)) := by
  have hx0 : 0 < (k:ℝ)/2^j := by positivity
  have hv : volume.real (cell i) = 1/2^(j+1) := by
    rw [measureReal_def, cell_vol, hi, ENNReal.toReal_ofReal (by positivity)]
  have hc : ∀ c : ℝ, 1/2^(j+1) * c = ∫ _ in cell i, c := fun c => by rw [setIntegral_const, hv, smul_eq_mul]
  have hfin : volume (cell i) ≠ ⊤ := by rw [cell_vol]; exact ENNReal.ofReal_ne_top
  have hint := (pole_int h1).mono_set (hs.trans (cell_sub hk))
  rw [hc, hc]
  constructor
  · refine setIntegral_mono_on (integrableOn_const hfin) hint (cell_meas _) fun x hx => ?_
    have hx2 := hs hx
    rw [pow_eq (cell_sub hk hx2)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hx0.trans hx2.1) hx2.2 (by linarith)) (by linarith)
  · refine setIntegral_mono_on hint (integrableOn_const hfin) (cell_meas _) fun x hx => ?_
    have hx2 := hs hx
    rw [pow_eq (cell_sub hk hx2)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0 hx2.1.le (by linarith)) (by linarith)

theorem pole_coef (h0 : 0 < β) (h1 : β < 1/2) (hk0 : 0 < k) (hk : k < 2^j) :
    |coef (pow β) (j,k)| ≤ (2:ℝ)^(-(j*(1/2-β))) * (k:ℝ)^(-(β+1)) := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk0
  have h2 : (0:ℝ) < 2^j := by positivity
  have s0 := half_mass h0 h1 hk0 hk (i := (j+1,2*k)) rfl (by rw [← halves j k]; exact Set.subset_union_left)
  have s1 := half_mass h0 h1 hk0 hk (i := (j+1,2*k+1)) rfl (by rw [← halves j k]; exact Set.subset_union_right)
  have hfall := fall_le h0.le (by linarith) (div_pos hkr h2) (one_div_pos.mpr h2)
  rw [← add_div] at hfall
  have e : ((k:ℝ)/2^j)^(-(β+1)) = (2:ℝ)^(j*(β+1)) * (k:ℝ)^(-(β+1)) := by
    rw [Real.div_rpow hkr.le h2.le, Real.rpow_neg h2.le, div_inv_eq_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hz : 0 ≤ ((k:ℝ)/2^j)^(-(β+1)) := by positivity
  have hd : |mass (pow β) (j+1, 2*k+1) - mass (pow β) (j+1, 2*k)| ≤ 1/2^j * (1/2^j * ((k:ℝ)/2^j)^(-(β+1))) := by
    have b1 : (1-β) * (((k:ℝ)/2^j)^(-β) - (((k:ℝ)+1)/2^j)^(-β)) ≤ 1 * (1/2^j * ((k:ℝ)/2^j)^(-(β+1))) := by
      refine (mul_le_mul_of_nonneg_left hfall (by linarith)).trans ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      gcongr
      nlinarith
    have b2 : (1:ℝ)/2^(j+1) ≤ 1/2^j := by gcongr <;> norm_num
    calc _ ≤ 1/2^(j+1) * ((1-β) * (((k:ℝ)/2^j)^(-β) - (((k:ℝ)+1)/2^j)^(-β))) := by
          rw [abs_le]; constructor <;> nlinarith
      _ ≤ 1/2^(j+1) * (1 * (1/2^j * ((k:ℝ)/2^j)^(-(β+1)))) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr
  calc _ = √(2^j) * |mass (pow β) (j+1, 2*k+1) - mass (pow β) (j+1, 2*k)| := by
        rw [coef, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ √(2^j) * (1/2^j * (1/2^j * ((k:ℝ)/2^j)^(-(β+1)))) := by gcongr
    _ = _ := by
        rw [e, Real.sqrt_eq_rpow, one_div (2^j), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_neg (by norm_num), ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; ring

theorem harmonic_level (j : ℕ) : ∑ k ∈ range (2^j), (if k = 0 then 1 else (k:ℝ)⁻¹) ≤ (j:ℝ)+1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have : ∑ x ∈ range (2^j), (if 2^j+x = 0 then 1 else ((2^j+x:ℕ):ℝ)⁻¹) ≤ ∑ x ∈ range (2^j), ((2:ℝ)^j)⁻¹ := by
      refine sum_le_sum fun x _ => ?_
      rw [ite_eq_right (by positivity)]
      gcongr; push_cast; simp
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)] at this
    push_cast at this ⊢; linarith

theorem pole_small (h0 : 0 < β) (h1 : β < 1/2) : Small (pow β) (1/(1+β)) (1/2-β) 1 2 := by
  intro j
  have hb : 0 < 1+β := by linarith
  set p := 1/(1+β) with hp
  have hp0 : 0 < p := by positivity
  set X := (2:ℝ)^(-(j*(1/2-β)))
  have hX : 0 < X := by positivity
  calc _ ≤ ∑ k ∈ range (2^j), X^p * (if k = 0 then 1 else (k:ℝ)⁻¹) := by
        refine sum_le_sum fun k hk => ?_
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [ite_eq_left rfl, mul_one]; exact Real.rpow_le_rpow (abs_nonneg _) (pole_first h1 j) hp0.le
        · rw [ite_eq_right hk0.ne']
          refine (Real.rpow_le_rpow (abs_nonneg _) (pole_coef h0 h1 hk0 (mem_range.mp hk)) hp0.le).trans_eq ?_
          rw [Real.mul_rpow hX.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg k),
            show -(β+1)*p = -1 by rw [hp]; field_simp; ring, Real.rpow_neg_one]
    _ ≤ X^p * ((j:ℝ)+1) := by rw [← mul_sum]; gcongr; exact harmonic_level j
    _ ≤ X^p * ((j:ℝ)+1)^(2*p) := by
        gcongr
        refine Real.self_le_rpow_of_one_le (by simp) ?_
        rw [hp, mul_one_div, le_div_iff₀ hb]; linarith
    _ = _ := by
        rw [one_mul, Real.mul_rpow (by positivity) hX.le, Real.rpow_mul (by positivity), Real.rpow_two, mul_comm]

/-- **At a pole** there is a tree with the rate of the best bins, up to a power of log n. -/
theorem pole_tree (h0 : 0 < β) (h1 : β < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ n : ℕ, 3 ≤ n → ∃ T, IsTree n T ∧
      cost (pow β) n T ≤ C * Real.log n ^ k * (n:ℝ)^(-min (2/3) ((1-2*β)/(1-β))) := by
  obtain ⟨C, hC, k, h⟩ := good_tree (α := 1) (b := β) (D := 1) one_pos h0 h1 (by linarith) le_rfl 2
  refine ⟨C, hC, k, fun n hn => ?_⟩
  have := h n hn _ (pole_int h1) (pole_sq h1) (pow_dens h1).mass (pole_small h0 h1)
  rwa [rate, show (2:ℝ)*1/(2*1+1) = 2/3 by norm_num] at this

end OracleCount.PrunedTree
