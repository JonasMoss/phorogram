module

public import RegularSecond.LineSpline.Risk
public import RegularSecond.Upper.Block

/-! # The loss is never far below the risk

Only lower deviations are used, and for these $\lambda-(N-\lambda)^2\le\lambda$, so there is a normal
tail for all bins together, with no condition on the tails of f. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Upper (coreShort short node_tail)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v : ℝ → ℝ} {C h : ℝ} {m n : ℕ}

/-- The variance bound. -/
def vb (f : ℝ → ℝ) (n : ℕ) (h : ℝ) : ℝ := 6 * n ^ 2 * h * (∫ x, f x ^ 2) + 2 * n

/-- **One grid.** -/
theorem lower_tail_at (D : Dens U f v C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (h a t : ℝ), 0 < n → 0 < h → 0 ≤ t →
    (sampleLaw f n).real {X | loss f h a X < bias f h a + (n - 1 - t) / (n ^ 2 * h)} ≤
      K * √n * exp (-(t ^ 2 / (2 * vb f n h))) := by
  have hf := D.weak
  have hp : IsProbabilityMeasure (Upper.dlaw f) := hf.isProbability
  obtain ⟨K, hK, H⟩ := node_tail (Upper.dlaw f)
  refine ⟨K, hK, fun n h a t hn hh ht => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hs := hasSum_mass (a := a) hh hf.integrable
  rw [hf.mass] at hs
  have hm0 (j : ℤ) := mass_nonneg (h := h) (a := a) hf.nonneg j
  have hl (j : ℤ) : (Upper.dlaw f).real (cell h a j) = mass f h a j :=
    Upper.dlaw_real_weak hf (measurableSet_cell h a j)
  obtain ⟨J, hJ⟩ := (hs.eventually (lt_mem_nhds (show 1 - 1 / (n:ℝ) < 1 by
    linarith [one_div_pos.mpr hn']))).exists
  have hJ1 : ∑ j ∈ J, mass f h a j ≤ 1 := sum_le_hasSum J (fun j _ => hm0 j) hs
  have hsq : ∑ j ∈ J, mass f h a j ^ 2 ≤ h * ∫ x, f x ^ 2 := by
    refine ((summable_mass_sq (a := a) hh hf.sq).sum_le_tsum J fun _ _ => sq_nonneg _).trans ?_
    rw [← integral_avg_sq hh hf.sq]
    exact mul_le_mul_of_nonneg_left (integral_avg_sq_le hh hf.sq) hh.le
  have hV : 0 < vb f n h := by unfold vb; positivity
  have h1 := (H (J := J) (C := cell h a) (O := ∅) (w := fun _ => 1) (V := vb f n h) (t := t) hn
    (measurableSet_cell h a) MeasurableSet.empty (fun i _ j _ hij => cell_disjoint hh hij)
    (fun _ => zero_le_one) hV (by
      simp only [hl, one_pow, one_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [mul_pow]
      rw [← Finset.mul_sum]
      calc _ ≤ 6 * ((n:ℝ) ^ 2 * (h * ∫ x, f x ^ 2)) + 2 * (n * 1) := by gcongr
        _ = _ := by rw [vb]; ring) ht).2
  simp only [measureReal_empty, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h1
  have hprob := hf.isProbability_sample n
  refine (measureReal_mono fun X hX => ?_).trans h1
  left
  simp only [mem_ofPred_eq] at hX ⊢
  rw [loss_eq hh hf.sq, add_lt_add_iff_left, lt_div_iff₀ (by positivity)] at hX
  have h2 := (hasSum_noise (a := a) hh hf.sq hn X).mul_right ((n:ℝ) ^ 2 * h)
  have h3 := sum_le_hasSum J (fun j _ => by positivity) h2
  have h4 : ∑ j ∈ J, (count h a X j - n * mass f h a j) ^ 2 / ((n:ℝ) ^ 2 * h) * ((n:ℝ) ^ 2 * h) =
      ∑ j ∈ J, (count h a X j - n * mass f h a j) ^ 2 :=
    Finset.sum_congr rfl fun j _ => div_mul_cancel₀ _ (by positivity)
  rw [h4] at h3
  have h5 : coreShort (Upper.dlaw f) n J (cell h a) (fun _ => 1) (draw n X) =
      n * ∑ j ∈ J, mass f h a j - ∑ j ∈ J, (count h a X j - n * mass f h a j) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_mul, short, hl, ← Upper.count_eq hh]
  rw [h5]
  have h6 := mul_lt_mul_of_pos_left hJ hn'
  have h7 : (n:ℝ) * (1 - 1 / n) = n - 1 := by field_simp
  linarith

theorem lower_tail (D : Dens U f v C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (h t : ℝ), 0 < n → 0 < h → 0 ≤ t →
    (sampleLaw f n).real {X | loss f h 0 X < bias f h 0 + (n - 1 - t) / (n ^ 2 * h)} ≤
      K * √n * exp (-(t ^ 2 / (2 * vb f n h))) := by
  obtain ⟨K,hK,h⟩ := lower_tail_at D
  exact ⟨K,hK,fun n w => h n w 0⟩

theorem exp_small_pow {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (K p : ℝ) :
    Tendsto (fun n : ℕ => K * ((n:ℝ) ^ (p : ℝ) * exp (-(c * (n:ℝ) ^ s)))) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / s) c hc).comp
    ((tendsto_rpow_atTop hs).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [← rpow_mul hn'.le, mul_div_cancel₀ _ hs.ne', neg_mul]

theorem exp_small {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (K : ℝ) :
    Tendsto (fun n : ℕ => K * ((n:ℝ) ^ (5 / 2 : ℝ) * exp (-(c * (n:ℝ) ^ s)))) atTop (𝓝 0) := exp_small_pow hc hs K (5/2)

/-- **Up to n² grids.** -/
theorem lower_rare_at (a : ℕ → ℝ) (D : Dens U f v C) (S : ℕ → Set ℕ) (t : ℕ → ℕ → ℝ) {c s : ℝ} (hc : 0 < c)
    (hs : 0 < s) (H : ∀ᶠ n : ℕ in atTop, ∀ m ∈ S n, 0 < m ∧ m ≤ n ^ 2 ∧ 0 ≤ t n m ∧
      c * (n:ℝ) ^ s ≤ t n m ^ 2 / (2 * vb f n (1 / m))) :
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ ∀ m ∈ S n,
      bias f (1 / m) (a m) + m / n - m * (1 + t n m) / n ^ 2 ≤ loss f (1 / m) (a m) X} ≤ ENNReal.ofReal (1 / n) := by
  classical
  obtain ⟨K, hK, hT⟩ := lower_tail_at D
  have ht := exp_small_pow hc hs K (7/2)
  filter_upwards [H, eventually_gt_atTop 0, ht.eventually_le_const one_pos] with n h1 hn hu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hprob := D.weak.isProbability_sample n
  set T := (Finset.Icc 1 (n ^ 2)).filter (· ∈ S n)
  set B : ℕ → Set (Fin n → ℝ) := fun m =>
    {X | loss f (1 / m) (a m) X < bias f (1 / m) (a m) + (n - 1 - t n m) / (n ^ 2 * (1 / m))}
  have hsub : {X : Fin n → ℝ | ¬ ∀ m ∈ S n, bias f (1 / m) (a m) + m / n - m * (1 + t n m) / n ^ 2 ≤
      loss f (1 / m) (a m) X} ⊆ ⋃ m ∈ T, B m := by
    intro X hX
    simp only [mem_ofPred_eq, not_forall, not_le] at hX
    obtain ⟨m, hm, hlt⟩ := hX
    obtain ⟨a1, a2, -⟩ := h1 m hm
    refine mem_biUnion (x := m) (by simp only [T, Finset.coe_filter, Finset.mem_Icc]; exact ⟨⟨a1, a2⟩, hm⟩) ?_
    refine lt_of_lt_of_eq hlt ?_
    have : (0:ℝ) < m := by exact_mod_cast a1
    field_simp; ring
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hb (m : ℕ) (hm : m ∈ T) : (sampleLaw f n).real (B m) ≤ K * √n * exp (-(c * (n:ℝ) ^ s)) := by
    obtain ⟨a1, a2, a3, a4⟩ := h1 m (Finset.mem_filter.mp hm).2
    refine (hT n (1 / m) (a m) (t n m) hn (by positivity) a3).trans ?_
    gcongr
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  have hcard : (T.card : ℝ) ≤ (n:ℝ) ^ 2 := by
    have := (Finset.card_filter_le (Finset.Icc 1 (n ^ 2)) (· ∈ S n)).trans_eq (Nat.card_Icc _ _)
    exact_mod_cast this
  rw [nsmul_eq_mul]
  calc _ ≤ (n:ℝ) ^ 2 * (K * √n * exp (-(c * (n:ℝ) ^ s))) := by gcongr
    _ = K * (((n:ℝ) ^ (2:ℝ) * (n:ℝ) ^ (1 / 2 : ℝ)) * exp (-(c * (n:ℝ) ^ s))) := by
      rw [sqrt_eq_rpow, rpow_two]; ring
    _ = K * ((n:ℝ) ^ (5/2:ℝ) * exp (-(c * (n:ℝ)^s))) := by rw [← rpow_add hn']; norm_num
    _ ≤ _ := by
      rw [le_div_iff₀ hn']
      rw [show (7/2:ℝ) = 5/2 + 1 by norm_num, rpow_add_one hn'.ne'] at hu
      linarith only [hu]

theorem lower_rare (D : Dens U f v C) (S : ℕ → Set ℕ) (t : ℕ → ℕ → ℝ) {c s : ℝ} (hc : 0 < c)
    (hs : 0 < s) (H : ∀ᶠ n : ℕ in atTop, ∀ m ∈ S n, 0 < m ∧ m ≤ n ^ 2 ∧ 0 ≤ t n m ∧
      c * (n:ℝ) ^ s ≤ t n m ^ 2 / (2 * vb f n (1 / m))) :
    ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ ∀ m ∈ S n,
      bias f (1 / m) 0 + m / n - m * (1 + t n m) / n ^ 2 ≤ lossAt f m X} ≤ ENNReal.ofReal (1 / n) :=
  lower_rare_at (fun _ => 0) D S t hc hs H

theorem lower_likely (D : Dens U f v C) (S : ℕ → Set ℕ) (t : ℕ → ℕ → ℝ) {c s : ℝ} (hc : 0 < c)
    (hs : 0 < s) (H : ∀ᶠ n : ℕ in atTop, ∀ m ∈ S n, 0 < m ∧ m ≤ n ^ 2 ∧ 0 ≤ t n m ∧
      c * (n:ℝ) ^ s ≤ t n m ^ 2 / (2 * vb f n (1 / m))) :
    Likely f fun n X => ∀ m ∈ S n,
      bias f (1 / m) 0 + m / n - m * (1 + t n m) / n ^ 2 ≤ lossAt f m X := by
  exact tendsto_measure_of_le (u := fun n : ℕ => 1 / (n:ℝ))
    (by simpa only [one_div, Pi.inv_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)
    (lower_rare D S t hc hs H)

end OracleCount.RegularSecond.LineSpline
