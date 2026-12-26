module

public import RegularSecond.Select.Cross
public import RegularSecond.Select.Menu

/-! # The cross part on the menu

It is at most $n^{-7/8}$ on the whole menu with probability tending to one. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' v : ℝ → ℝ} {A C : ℝ} {m n j l : ℕ}

/-- The cross part for one lag. -/
def lagCross (f : ℝ → ℝ) (m l : ℕ) (X : Fin n → ℝ) : ℝ :=
  2 * m / n * ∑ j ∈ Finset.range m, bend f m l j * xi f m X j

theorem crossPart_eq (f : ℝ → ℝ) {K : ℕ} (a : ℕ → ℝ) (hK : K < m) (X : Fin n → ℝ) :
    crossPart K a f m X = -∑ l ∈ Finset.Icc 1 K, a l * lagCross f m l X := by
  rw [crossPart, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [lagCross, ← sum_bend f (by have := (Finset.mem_Icc.mp hl).2; omega)]
  simp only [jump]; ring

/-- The function of one observation behind `lagCross`. -/
def bendVal (f : ℝ → ℝ) (m l : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k < m then 2 * m * bend f m l k.toNat else 0

theorem bendVal_nat (f : ℝ → ℝ) (l : ℕ) (hj : j < m) :
    bendVal f m l (j:ℤ) = 2 * m * bend f m l j := by
  simp [bendVal, hj]

theorem integral_step_mul (hf : UnitDensity f f') (hm : 0 < m) {G : ℤ → ℝ} {b : ℝ}
    (hG : ∀ k, |G k| ≤ b) :
    ∫ x, f x * G (bin (1 / m) 0 x) = ∑ j ∈ Finset.range m, pr f m j * G (j:ℤ) := by
  have hh : (0:ℝ) < 1 / m := by positivity
  have hi : Integrable fun x => f x * G (bin (1 / m) 0 x) :=
    hf.integrable.mul_bdd (c := b) (measurable_step _ _ G).aestronglyMeasurable (.of_forall fun x => hG _)
  have e (j : ℤ) : ∫ x in cell (1 / (m:ℝ)) 0 j, f x * G (bin (1 / m) 0 x) =
      mass f (1 / m) 0 j * G j := by
    rw [setIntegral_step hh fun j x => f x * G j, integral_mul_const]; rfl
  refine (hasSum_bins (hasSum_cells (a := 0) hh hi) fun j hj => ?_).trans
    (Finset.sum_congr rfl fun j _ => e j)
  rw [e, mass_outside hf.toUnitH1 hm hj, zero_mul]

theorem lagCross_eq (hf : UnitDensity f f') (hm : 0 < m) (hn : 0 < n) {X : Fin n → ℝ}
    (hX : Inside X) {b : ℝ} (hb : ∀ k, |bendVal f m l k| ≤ b) :
    n * lagCross f m l X = (∑ i, bendVal f m l (bin (1 / m) 0 (X i))) -
      n * ∫ x, f x * bendVal f m l (bin (1 / m) 0 x) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [integral_step_mul hf hm hb, hasSum_bins (hasSum_count (1 / m) 0 X (bendVal f m l))
    fun j hj => by rw [count_outside hm hX hj]; simp, lagCross, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [bendVal_nat f l (Finset.mem_range.mp hj), xi]
  field_simp

/-- **One lag, one m.** -/
theorem lagCross_tail (hf : UnitDensity f f') (l : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ n m : ℕ, 0 < n → l < m →
    ∀ θ r : ℝ, 0 ≤ θ → θ * B ≤ 1 → sampleLaw f n {X | r ≤ |lagCross f m l X|} ≤
      ENNReal.ofReal (2 * exp (n * θ ^ 2 * (B / (m ^ 2 * √m)) - θ * (n * r))) := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  obtain ⟨F, hF1, hF⟩ := hf.bounded
  obtain ⟨B, hB, hb⟩ := bend_bounds h hp l
  refine ⟨4 * F * B + 4 * √B, by positivity, fun n m hn hl θ r h0 hθ => ?_⟩
  have hm : 0 < m := by omega
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr hm'
  have hpS := hf.isProbability_sample n
  obtain ⟨b1, b2⟩ := hb m hl
  have hbd (k : ℤ) : |bendVal f m l k| ≤ 2 * √B := by
    unfold bendVal
    split
    · rename_i hk
      have := b1 k.toNat (by omega)
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      calc _ = 4 * m ^ 2 * bend f m l k.toNat ^ 2 := by ring
        _ ≤ 4 * m ^ 2 * (B / (m ^ 3 * √m)) := by gcongr
        _ = 4 * (B / (m * √m)) := by field_simp
        _ ≤ 4 * (B / 1) := by gcongr; nlinarith
        _ = _ := by rw [mul_pow, Real.sq_sqrt hB.le]; ring
    · simp
  have hsq : ∫ x, f x * bendVal f m l (bin (1 / m) 0 x) ^ 2 ≤
      (4 * F * B + 4 * √B) / (m ^ 2 * √m) := by
    rw [integral_step_mul hf hm (G := fun k => bendVal f m l k ^ 2) (b := (2 * √B) ^ 2) fun k => by
      rw [abs_pow]; gcongr; exact hbd k]
    calc _ ≤ ∑ j ∈ Finset.range m, F / m * (4 * m ^ 2 * bend f m l j ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [bendVal_nat f l (Finset.mem_range.mp hj),
            show (2 * (m:ℝ) * bend f m l j) ^ 2 = 4 * m ^ 2 * bend f m l j ^ 2 by ring]
          gcongr
          exact hf.pr_le hm hF j
      _ = 4 * F * m * ∑ j ∈ Finset.range m, bend f m l j ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp
      _ ≤ 4 * F * m * (B / (m ^ 3 * √m)) := by gcongr
      _ = 4 * F * B / (m ^ 2 * √m) := by field_simp
      _ ≤ _ := by gcongr; linarith [Real.sqrt_nonneg B]
  have hθ2 : 2 * θ * (2 * √B) ≤ 1 := by
    have : 0 ≤ θ * (4 * F * B) := by positivity
    linarith
  have ht := hf.sum_tail (measurable_step (1 / m) 0 (bendVal f m l)) (fun x => hbd _) h0 hθ2 n (n * r)
  have hle : sampleLaw f n {X | r ≤ |lagCross f m l X|} ≤
      sampleLaw f n {X | n * r ≤ |(∑ i, bendVal f m l (bin (1 / m) 0 (X i))) -
        n * ∫ x, f x * bendVal f m l (bin (1 / m) 0 x)|} := by
    refine measure_mono_ae ?_
    filter_upwards [hf.ae_mem n] with X hX hr
    have hr' : r ≤ |lagCross f m l X| := hr
    change (n:ℝ) * r ≤ |_|
    rw [← lagCross_eq hf hm hn hX hbd, abs_mul, Nat.abs_cast]
    gcongr
  refine hle.trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (ht.trans ?_)
  gcongr

/-- **The cross part is negligible** on the whole menu. -/
theorem cross_small (hf : UnitDensity f f') (K : ℕ) (a : ℕ → ℝ) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
      (n:ℝ) ^ (-(7 / 8) : ℝ) < |crossPart K a f m X|}) atTop (𝓝 0) := by
  classical
  set S := ∑ l ∈ Finset.Icc 1 K, |a l|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set c := 1 / (S + 1)
  have hc : 0 < c := by positivity
  -- one lag
  have h1 (l : ℕ) : Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
      c * (n:ℝ) ^ (-(7 / 8) : ℝ) ≤ |lagCross f m l X|}) atTop (𝓝 0) := by
    obtain ⟨B, hB, ht⟩ := lagCross_tail hf l
    refine tendsto_measure_of_le (u := fun n : ℕ => 4 * exp 1 *
      ((n:ℝ) * exp (-(c * (n:ℝ) ^ (1 / 40 : ℝ))))) ?_ ?_
    · simpa using (tendsto_mul_exp (by norm_num : (0:ℝ) < 1 / 40) hc).const_mul (4 * exp 1)
    have hθ : ∀ᶠ n : ℕ in atTop, B ≤ (n:ℝ) ^ (1 / 10 : ℝ) :=
      (tendsto_natCast_rpow (by norm_num)).eventually_ge_atTop B
    filter_upwards [hθ, menu_ge_pow (by norm_num : (4 / 5 : ℝ) < 5 / 6) hB, menu_le,
      menu_ge (by norm_num : (0:ℝ) < 1 / 3) (l + 1), eventually_ge_atTop 1] with n h1 h2 h3 h4 h5
    have hn : (0:ℝ) < n := by exact_mod_cast h5
    have hsub : {X : Fin n → ℝ | ∃ m ∈ menu n, c * (n:ℝ) ^ (-(7 / 8) : ℝ) ≤ |lagCross f m l X|} ⊆
        ⋃ m ∈ (Finset.range (n + 1)).filter (· ∈ menu n),
          {X | c * (n:ℝ) ^ (-(7 / 8) : ℝ) ≤ |lagCross f m l X|} := by
      rintro X ⟨m, hm, hX⟩
      exact mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h3 m hm)), hm⟩, hX⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hone (m : ℕ) (hm : m ∈ (Finset.range (n + 1)).filter (· ∈ menu n)) :
        sampleLaw f n {X | c * (n:ℝ) ^ (-(7 / 8) : ℝ) ≤ |lagCross f m l X|} ≤
          ENNReal.ofReal (2 * exp 1 * exp (-(c * (n:ℝ) ^ (1 / 40 : ℝ)))) := by
      have hm' := (Finset.mem_filter.mp hm).2
      have hlm : l < m := by
        have := h4 m hm'
        rw [rpow_zero, mul_one] at this
        have : l + 1 ≤ m := by exact_mod_cast this
        omega
      have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      refine (ht n m h5 hlm ((n:ℝ) ^ (-(1 / 10) : ℝ)) (c * (n:ℝ) ^ (-(7 / 8) : ℝ)) (by positivity)
        ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · calc _ ≤ (n:ℝ) ^ (-(1 / 10) : ℝ) * (n:ℝ) ^ (1 / 10 : ℝ) := by gcongr
          _ = 1 := by rw [← rpow_add hn]; norm_num
      · rw [mul_assoc 2 (exp 1), ← exp_add]
        have e1 : n * ((n:ℝ) ^ (-(1 / 10) : ℝ)) ^ 2 * (B / (m ^ 2 * √m)) ≤ 1 := by
          have k : n * ((n:ℝ) ^ (-(1 / 10) : ℝ)) ^ 2 = (n:ℝ) ^ (4 / 5 : ℝ) := by
            rw [← rpow_natCast, ← rpow_mul hn.le, ← rpow_one_add' hn.le (by norm_num)]; norm_num
          rw [k, mul_div_assoc', div_le_one (by positivity), mul_comm]
          exact h2 m hm'
        have e2 : (n:ℝ) ^ (-(1 / 10) : ℝ) * (n * (c * (n:ℝ) ^ (-(7 / 8) : ℝ))) =
            c * (n:ℝ) ^ (1 / 40 : ℝ) := by
          have k : (n:ℝ) ^ (-(1 / 10) : ℝ) * (n * (n:ℝ) ^ (-(7 / 8) : ℝ)) = (n:ℝ) ^ (1 / 40 : ℝ) := by
            rw [← rpow_one_add' hn.le (by norm_num), ← rpow_add hn]; norm_num
          rw [← k]; ring
        rw [e2]
        gcongr
        linarith
    refine (Finset.sum_le_card_nsmul _ _ _ hone).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (((Finset.range (n + 1)).filter (· ∈ menu n)).card : ℝ) ≤ 2 * n := by
      have : ((Finset.range (n + 1)).filter (· ∈ menu n)).card ≤ n + 1 := by
        simpa using Finset.card_filter_le (Finset.range (n + 1)) (· ∈ menu n)
      have : (((Finset.range (n + 1)).filter (· ∈ menu n)).card : ℝ) ≤ n + 1 := by exact_mod_cast this
      have : (1:ℝ) ≤ n := by exact_mod_cast h5
      linarith
    calc _ ≤ 2 * (n:ℝ) * (2 * exp 1 * exp (-(c * (n:ℝ) ^ (1 / 40 : ℝ)))) := by gcongr
      _ = _ := by ring
  -- all lags
  have h2 := tendsto_finsetSum (Finset.Icc 1 K) fun l _ => h1 l
  simp only [Finset.sum_const_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [menu_ge (by norm_num : (0:ℝ) < 1 / 3) (K + 1), eventually_ge_atTop 1] with n h4 h5
  have hn : (0:ℝ) < n := by exact_mod_cast h5
  refine (measure_mono fun X hX => ?_).trans (measure_biUnion_finset_le (Finset.Icc 1 K) _)
  obtain ⟨m, hm, hX⟩ := hX
  have hKm : K < m := by
    have := h4 m hm
    rw [rpow_zero, mul_one] at this
    have : K + 1 ≤ m := by exact_mod_cast this
    omega
  by_contra hcon
  have h6 (l : ℕ) (hl : l ∈ Finset.Icc 1 K) :
      |lagCross f m l X| ≤ c * (n:ℝ) ^ (-(7 / 8) : ℝ) := by
    by_contra h7
    exact hcon (mem_iUnion₂.mpr ⟨l, hl, m, hm, (not_le.mp h7).le⟩)
  have h8 : |crossPart K a f m X| ≤ S * (c * (n:ℝ) ^ (-(7 / 8) : ℝ)) := by
    rw [crossPart_eq f a hKm, abs_neg, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [abs_mul]
    gcongr
    exact h6 l hl
  have h9 : S * c ≤ 1 := by simp only [c]; rw [mul_one_div, div_le_one (by positivity)]; linarith
  have h10 : (0:ℝ) < (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  nlinarith

end OracleCount.RegularSecond
