import PrunedTree.ClassSum
import PrunedTree.GoodLevel

/-! # The Haar coefficients of the class

`class_small`: for 0 < p ≤ 2 and b = 1/p - α < 1/2 the ℓ_p norm of the coefficients of level j is at most
D 2^(-j(1/2-b)) for every f of the class, and D depends only on α, p and L. For p ≥ 1 the difference of the halves is a
shift by half the length, and Hölder's inequality is enough. For p ≤ 1 see `ClassSum.lean`. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OracleCount.PrunedTree.Good
open ClassRisk

variable {f : ℝ → ℝ} {α b p L : ℝ}

theorem class_int (hf : InClass α p L f) : IntegrableOn f (Ioc 0 1) := by
  have := hf.square; rw [← restrict_Ioc_eq_restrict_Icc] at this
  exact this.integrable (by norm_num)

theorem class_sq (hf : InClass α p L f) : IntegrableOn (fun x => f x ^ 2) (Ioc 0 1) := by
  have := hf.square; rw [← restrict_Ioc_eq_restrict_Icc] at this
  exact this.integrable_sq

/-- From a bound in extended numbers to the real one. -/
theorem sum_of_ennreal {m : ℕ} {c : ℕ → ℝ} {B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (h : ∑ k ∈ Finset.range m, ENNReal.ofReal |c k| ^ p ≤ ENNReal.ofReal B) : ∑ k ∈ Finset.range m, |c k|^p ≤ B := by
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) h
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

theorem abs_integral_le {S : Set ℝ} {g : ℝ → ℝ} : ENNReal.ofReal |∫ x in S, g x| ≤ ∫⁻ x in S, ENNReal.ofReal |g x| := by
  simpa [Real.eNorm_eq_ofReal_abs] using eNorm_integral_le_lintegral_eNorm (μ := volume.restrict S) g

/-- Hölder's inequality on a set of length v. -/
theorem power_mean (hp1 : 1 ≤ p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) {S : Set ℝ} {v : ℝ} (hv : 0 < v)
    (hS : volume S = ENNReal.ofReal v) : (∫⁻ x in S, g x)^p ≤ ENNReal.ofReal (v^(p-1)) * ∫⁻ x in S, g x ^ p := by
  rcases hp1.eq_or_lt with rfl | h1
  · simp
  have hp : 0 < p := by linarith
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) (Real.HolderConjugate.conjExponent h1)
    hg.aemeasurable (aemeasurable_const (b := (1:ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, Measure.restrict_apply_univ, hS] at h
  refine (ENNReal.rpow_le_rpow h hp.le).trans_eq ?_
  have h2 : p - 1 ≠ 0 := by linarith
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one, mul_comm, ENNReal.ofReal_rpow_of_pos hv]
  congr 3; rw [Real.conjExponent]; field_simp

/-- A coefficient is at most the distance in L¹ from a constant. -/
theorem coef_le_gap {j k : ℕ} (hf : IntegrableOn f (Ioc 0 1)) (hk : k < 2^j) (a : ℝ) :
    ENNReal.ofReal |coef f (j,k)| ≤ ENNReal.ofReal √(2^j) * ∫⁻ x in cell (j,k), gap (f x) a := by
  have hi := hf.mono_set (cell_sub hk)
  have hl := hi.mono_set (left_sub j k)
  have hr := hi.mono_set (right_sub j k)
  have hc : ∀ i, IntegrableOn (fun _ => a) (cell i) := fun i =>
    integrableOn_const (by rw [cell_vol]; exact ENNReal.ofReal_ne_top)
  have e : mass f (j+1,2*k+1) - mass f (j+1,2*k) =
      (∫ x in cell (j+1,2*k+1), (f x - a)) - ∫ x in cell (j+1,2*k), (f x - a) := by
    rw [integral_sub hr (hc _), integral_sub hl (hc _), setIntegral_const, setIntegral_const, measureReal_def,
      measureReal_def, cell_vol, cell_vol, mass, mass]
    ring
  rw [coef, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _), e]
  gcongr
  rw [← halves j k, lintegral_union (cell_meas _) (halves_disj j k)]
  refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact (add_le_add abs_integral_le abs_integral_le).trans_eq (add_comm _ _)

/-- The powers of 1/2 that occur. -/
theorem half_pow (x : ℝ) (i : ℕ) : ((1:ℝ)/2^i)^x = ((1/2:ℝ)^x)^i := by
  rw [← one_div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

theorem root_pow (hp : 0 < p) (hb : b = 1/p - α) (j : ℕ) :
    √(2^j)^p * ((1/2:ℝ)^(p-1+α*p))^j = ((2:ℝ)^(-(j*(1/2-b))))^p := by
  rw [← half_pow, one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1; rw [hb]; field_simp; ring

theorem class_low (hα : 0 < α) (hp : 0 < p) (hp1 : p ≤ 1) (hL : 0 < L) (hb : b = 1/p - α) (hb1 : b < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, InClass α p L f → ∀ j : ℕ,
      ∑ k ∈ Finset.range (2^j), |coef f (j,k)|^p ≤ C * ((2:ℝ)^(-(j*(1/2-b))))^p := by
  set ρ := (1/2:ℝ)^(p-1+α*p) with hρ
  have he : 0 < p-1+α*p := by
    have : p-1+α*p = p*(1-b) := by rw [hb]; field_simp; ring
    rw [this]; exact mul_pos hp (by linarith)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) he
  have hρ2 : 0 < 1-ρ := by linarith
  set τ := (1/2:ℝ)^(α*p) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  set K := 4 * L^p * (1/2:ℝ)^(p-1) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K/(1-ρ), by positivity, fun f hf j => ?_⟩
  choose s hs using near_step hα hp hL hf
  set W : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (2 * L^p * τ^i) with hWd
  have e1 : ∀ i : ℕ, 2 * ENNReal.ofReal ((L*(1/2^i)^α)^p) = W i := fun i => by
    rw [hWd, Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul (by positivity), half_pow]
    simp only
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hW : ∑' i, W i ≠ ⊤ := ((summable_geometric_of_lt_one hτ0.le hτ1).mul_left _).tsum_ofReal_ne_top
  have hW1 : ∀ i, W (i+1) ≤ W i := fun i => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hτ0.le hτ1.le (by omega)) (by positivity))
  have hstep : ∀ i, ∫⁻ x in Ioc 0 1, gap (f x) (stepAt s i x) ^ p ≤ W i := fun i => by
    rw [lintegral_cells _ i, ← e1]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) (hs i)
    exact setLIntegral_congr_fun (cell_meas _) fun x hx => congrArg (gap (f x) · ^ p) (stepAt_eq hx)
  have h1 := cell_gap hp hp1 hf.meas hW hW1 hstep j
  have e2 : ∀ l, ENNReal.ofReal ((1/2^(j+l+1))^(p-1)) * (2 * W (j+l)) = ENNReal.ofReal (K * ρ^j * ρ^l) := fun l => by
    rw [hWd, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), half_pow, hK, hρ, hτ, Real.rpow_add (by norm_num)]
    congr 1; ring
  have hsum := (summable_geometric_of_lt_one hρ0.le hρ1).mul_left (K*ρ^j)
  rw [tsum_congr e2, ← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hρ0.le hρ1] at h1
  refine sum_of_ennreal hp (by positivity) ?_
  calc _ ≤ ∑ k ∈ Finset.range (2^j), ENNReal.ofReal (√(2^j)^p) *
          (∫⁻ x in cell (j,k), gap (f x) (stepAt s j x))^p := Finset.sum_le_sum fun k hk => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        gcongr
        refine (coef_le_gap (class_int hf) (Finset.mem_range.mp hk) (s j k)).trans_eq ?_
        congr 1
        exact setLIntegral_congr_fun (cell_meas _) fun x hx => congrArg (gap (f x)) (stepAt_eq hx).symm
    _ ≤ ENNReal.ofReal (√(2^j)^p) * ENNReal.ofReal (K * ρ^j * (1-ρ)⁻¹) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← root_pow hp hb j, ← hρ]
        congr 1; rw [div_eq_mul_inv]; ring

/-- The difference of the halves is a shift by half the length. -/
theorem halves_shift {j k : ℕ} (hf : IntegrableOn f (Ioc 0 1)) (hk : k < 2^j) :
    mass f (j+1,2*k+1) - mass f (j+1,2*k) = ∫ x in cell (j+1,2*k), (f (x+1/2^(j+1)) - f x) := by
  have hi := hf.mono_set (cell_sub hk)
  have hl := hi.mono_set (left_sub j k)
  have hr := hi.mono_set (right_sub j k)
  have hmp := measurePreserving_add_right volume ((1:ℝ)/2^(j+1))
  have hemb : MeasurableEmbedding fun x : ℝ => x + 1/2^(j+1) := measurableEmbedding_addRight _
  have e : (fun x : ℝ => x + 1/2^(j+1)) ⁻¹' cell (j+1,2*k+1) = cell (j+1,2*k) := by
    have h3 : (1:ℝ)/2^(j+1) = (1/2)/2^j := by rw [pow_succ]; field_simp
    rw [left_eq, right_eq, h3, Set.preimage_add_const_Ioc, ← sub_div, ← sub_div]
    congr 2 <;> ring
  have hr2 : IntegrableOn (fun x => f (x+1/2^(j+1))) (cell (j+1,2*k)) := by
    rw [← e]; exact (hmp.integrableOn_comp_preimage hemb).mpr hr
  rw [integral_sub hr2 hl, mass, mass]
  congr 1
  rw [← hmp.setIntegral_preimage_emb hemb, e]

theorem class_high (hp1 : 1 ≤ p) (hL : 0 < L) (hb : b = 1/p - α) (hb1 : b < 1/2) (hf : InClass α p L f) (j : ℕ) :
    ∑ k ∈ Finset.range (2^j), |coef f (j,k)|^p ≤ L^p * ((2:ℝ)^(-(j*(1/2-b))))^p := by
  have hp : 0 < p := by linarith
  set h : ℝ := 1/2^(j+1) with hh
  have h0 : 0 < h := by positivity
  have h1 : h < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hf1 := class_int hf
  have hgm : Measurable fun x => gap (f (x+h)) (f x) := gap_meas (hf.meas.comp (measurable_id.add_const h)) hf.meas
  have a1 : ∀ k ∈ Finset.range (2^j), ENNReal.ofReal |coef f (j,k)| ^ p ≤ ENNReal.ofReal (√(2^j)^p * h^(p-1)) *
      ∫⁻ x in cell (j,k), (Icc 0 (1-h)).indicator (fun x => gap (f (x+h)) (f x) ^ p) x := fun k hk => by
    have hk' := Finset.mem_range.mp hk
    have hsub : cell (j+1,2*k) ⊆ cell (j,k) := left_sub j k
    have hsub2 : cell (j+1,2*k) ⊆ Icc 0 (1-h) := fun x hx => by
      have hx1 : x + h ∈ cell (j+1,2*k+1) := by
        obtain ⟨u1, u2⟩ := hx
        have e1 : ((2*k:ℕ):ℝ)/2^(j+1) + h = ((2*k+1:ℕ):ℝ)/2^(j+1) := by rw [hh]; push_cast; ring
        have e2 : (((2*k:ℕ):ℝ)+1)/2^(j+1) + h = (((2*k+1:ℕ):ℝ)+1)/2^(j+1) := by rw [hh]; push_cast; ring
        exact ⟨by simp only at u1 ⊢; linarith, by simp only at u2 ⊢; linarith⟩
      have := (cell_sub (show 2*k+1 < 2^(j+1) by rw [pow_succ]; omega) hx1).2
      exact ⟨(cell_sub hk' (hsub hx)).1.le, by linarith⟩
    have b1 := power_mean hp1 hgm h0 (cell_vol (j+1,2*k))
    calc _ ≤ (ENNReal.ofReal √(2^j) * ∫⁻ x in cell (j+1,2*k), gap (f (x+h)) (f x))^p := by
          gcongr
          rw [coef, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            halves_shift hf1 hk']
          gcongr; exact abs_integral_le
      _ ≤ ENNReal.ofReal (√(2^j)^p) * (ENNReal.ofReal (h^(p-1)) *
            ∫⁻ x in cell (j+1,2*k), gap (f (x+h)) (f x) ^ p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp.le]
          gcongr
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul' le_rfl ?_
          refine (setLIntegral_mono' (cell_meas _) fun x hx => ?_).trans (lintegral_mono_set hsub)
          rw [indicator_of_mem (hsub2 hx)]
  refine sum_of_ennreal hp (by positivity) ((Finset.sum_le_sum a1).trans ?_)
  rw [← Finset.mul_sum, ← lintegral_cells _ j]
  calc _ ≤ ENNReal.ofReal (√(2^j)^p * h^(p-1)) * ENNReal.ofReal ((L*h^α)^p) := by
        gcongr
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_indicator measurableSet_Icc]
        refine le_of_eq_of_le (lintegral_congr fun x => gap_rpow hp _ _) (hf.steps h ⟨h0, h1⟩)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have he : 0 ≤ p-1+α*p := by
          have : p-1+α*p = p*(1-b) := by rw [hb]; field_simp; ring
          rw [this]; exact (mul_pos hp (by linarith)).le
        have e3 : h^(p-1) * (L*h^α)^p = L^p * h^(p-1+α*p) := by
          rw [Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul h0.le, Real.rpow_add h0]; ring
        have e4 : h^(p-1+α*p) ≤ ((1/2:ℝ)^(p-1+α*p))^j := by
          rw [← half_pow]
          refine Real.rpow_le_rpow h0.le ?_ he
          rw [hh]; gcongr <;> norm_num
        rw [mul_assoc, e3, ← root_pow hp hb j]
        calc _ ≤ √(2^j)^p * (L^p * ((1/2:ℝ)^(p-1+α*p))^j) := by gcongr
          _ = _ := by ring

/-- **The coefficients of the class.** The constant depends only on α, p and L. -/
theorem class_small (hα : 0 < α) (hp : 0 < p) (hL : 0 < L) (hb : b = 1/p - α) (hb1 : b < 1/2) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ f, InClass α p L f → Small f p (1/2-b) D 0 := by
  obtain ⟨C, hC, h⟩ : ∃ C : ℝ, 0 < C ∧ ∀ f, InClass α p L f → ∀ j : ℕ,
      ∑ k ∈ Finset.range (2^j), |coef f (j,k)|^p ≤ C * ((2:ℝ)^(-(j*(1/2-b))))^p := by
    rcases le_total p 1 with h1 | h1
    · exact class_low hα hp h1 hL hb hb1
    · exact ⟨L^p, by positivity, fun f hf => class_high h1 hL hb hb1 hf⟩
  refine ⟨max 1 (C^(1/p)), le_max_left _ _, fun f hf j => (h f hf j).trans ?_⟩
  rw [pow_zero, mul_one, Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  calc C = (C^(1/p))^p := by rw [← Real.rpow_mul hC.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    _ ≤ _ := by gcongr; exact le_max_right _ _

end OracleCount.PrunedTree.Good
