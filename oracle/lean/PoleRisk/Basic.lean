import FixedPlaces.Main
import TameRisk.Infinite.Main

/-! # Equal bins: from the bias to the rate

`mean_equal`: the mean loss of k equal bins is the bias plus (k/n)(1 - ∑ P(I)²).
`equal_order`: if the bias of k equal bins is of order k^(-γ) for all k ≥ 1, then the least mean loss over k is of order
n^(-γ/(1+γ)). Only a square integrable density is needed. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PoleRisk
open GeneralPilot hiding bias
open SharpRisk JumpRisk FrequencyRule SquareRisk.Lower FixedPlaces

variable {f : ℝ → ℝ} {n k : ℕ} {l r γ c A : ℝ}

/-- The bias of k equal bins. -/
def evenBias (f : ℝ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, bias f ((j:ℝ)/k) (((j:ℝ)+1)/k)

/-- The mass of the bin j of k equal bins. -/
def mass (f : ℝ → ℝ) (k j : ℕ) : ℝ := prim f (((j:ℝ)+1)/k) - prim f ((j:ℝ)/k)

theorem edge_lt (hk : 0 < k) (j : ℕ) : (j:ℝ)/k < ((j:ℝ)+1)/k := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  gcongr; linarith

theorem edge_le {j : ℕ} (hj : j < k) : ((j:ℝ)+1)/k ≤ 1 := block_end_le hj

theorem evenBias_nonneg (f : ℝ → ℝ) (k : ℕ) : 0 ≤ evenBias f k := by
  refine Finset.sum_nonneg fun j hj => bias_nonneg (edge_lt ?_ j).le
  exact (Nat.zero_le j).trans_lt (Finset.mem_range.mp hj)

/-- The variance of the mass of a bin. -/
theorem var_eq (h : SDens f) (hn : 0 < n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    ∫ X, massErr f X l r ^ 2 ∂GeneralPilot.sampleLaw f n =
      (prim f r - prim f l) * (1 - (prim f r - prim f l)) / n := by
  have hu := h.unif n
  have h1 := SharpRisk.mass_var_eq uniDens hn (h.prim_mem ⟨hl, hlr.trans hr⟩).1 (h.mono hlr)
    (h.prim_mem ⟨hl.trans hlr, hr⟩).2
  simp only [prim_uni] at h1
  rw [← h1, ← hu.map_eq, integral_map hu.measurable.aemeasurable
    ((measurable_massErr_left _ n _ _).pow_const 2).aestronglyMeasurable]
  exact integral_congr_ae ((h.ae_massErr n).mono fun X hX => by simp only [hX l r])

/-- The loss of a partition is the sum of the losses of its bins. -/
theorem loss_eq (h : SDens f) {B : Bins} (hB : FreePartition B) (X : Fin n → ℝ) :
    histLoss f X B = lossOf f X B := by
  have hi := (h.hist_sq X B le_rfl zero_le_one le_rfl).1
  rw [histLoss, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    ← hB.union_eq, integral_biUnion_finset B (fun _ _ => measurableSet_Ico) hB.disjoint]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [binLossOf, intervalIntegral.integral_of_le (hB.proper e he).2.1.le,
      ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [hB.histogram_eq X he hx]; ring
  · intro e he
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact hi.mono_set (Ioc_subset_Ioc (hB.proper e he).1 (hB.proper e he).2.2)

theorem mass_nonneg (h : SDens f) (hk : 0 < k) (j : ℕ) : 0 ≤ mass f k j :=
  sub_nonneg.mpr (h.mono (edge_lt hk j).le)

theorem mass_sum (h : SDens f) (hk : 0 < k) : ∑ j ∈ Finset.range k, mass f k j = 1 := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have := Finset.sum_range_sub (fun j : ℕ => prim f ((j:ℝ)/k)) k
  simp only [Nat.cast_add, Nat.cast_one, div_self hk', Nat.cast_zero, zero_div, prim_zero,
    h.prim_one, sub_zero] at this
  exact this

/-- **The mean loss of k equal bins.** -/
theorem mean_equal (h : SDens f) (hn : 0 < n) (hk : 0 < k) :
    ∫ X, histLoss f X (evenBins k) ∂GeneralPilot.sampleLaw f n =
      evenBias f k + k/n * (1 - ∑ j ∈ Finset.range k, mass f k j ^ 2) := by
  have := h.prob
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have hw (j : ℕ) : ((j:ℝ)+1)/k - (j:ℝ)/k = 1/k := by ring
  have hi : ∀ j ∈ Finset.range k, Integrable (fun X : Fin n → ℝ => bias f ((j:ℝ)/k) (((j:ℝ)+1)/k) +
      massErr f X ((j:ℝ)/k) (((j:ℝ)+1)/k) ^ 2 / (1/k)) (GeneralPilot.sampleLaw f n) := fun j hj =>
    (integrable_const _).add ((h.mass_var hn (by positivity) (edge_lt hk j).le
      (edge_le (Finset.mem_range.mp hj))).1.div_const _)
  simp only [loss_eq h (evenBins_short hk).1, evenBins_lossOf hk, h.binLoss _ (edge_lt hk _), hw]
  rw [integral_finsetSum _ hi]
  have e : ∀ j ∈ Finset.range k, ∫ X : Fin n → ℝ, (bias f ((j:ℝ)/k) (((j:ℝ)+1)/k) +
      massErr f X ((j:ℝ)/k) (((j:ℝ)+1)/k) ^ 2 / (1/k)) ∂GeneralPilot.sampleLaw f n =
      bias f ((j:ℝ)/k) (((j:ℝ)+1)/k) + k/n * (mass f k j - mass f k j ^ 2) := fun j hj => by
    have h1 := h.mass_var hn (by positivity) (edge_lt hk j).le (edge_le (Finset.mem_range.mp hj))
    rw [integral_add (integrable_const _) (h1.1.div_const _), integral_const, probReal_univ,
      one_smul, integral_div, var_eq h hn (by positivity) (edge_lt hk j).le
        (edge_le (Finset.mem_range.mp hj)), ← mass]
    field_simp
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    mass_sum h hk]
  rfl

/-- For many bins at least half of the noise is left. -/
theorem squares_le (h : SDens f) : ∃ K : ℕ, 0 < K ∧ ∀ k, K ≤ k →
    ∑ j ∈ Finset.range k, mass f k j ^ 2 ≤ 1/2 := by
  have h1 := isCompact_Icc.uniformContinuousOn_of_continuous (h.cont.continuousOn (s := Icc (0:ℝ) 1))
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.mp h1 (1/2) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt (1/δ)
  have hK0 : (0:ℝ) < K := (by positivity : 0 < 1/δ).trans hK
  refine ⟨K, by exact_mod_cast hK0, fun k hk => ?_⟩
  have hk0 : 0 < k := (by exact_mod_cast hK0 : 0 < K).trans_le hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have h3 : 1/(k:ℝ) < δ := by
    rw [div_lt_iff₀ hk']
    rw [div_lt_iff₀ hδ] at hK
    have : (K:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have h4 : ∀ j ∈ Finset.range k, mass f k j ^ 2 ≤ 1/2 * mass f k j := fun j hj => by
    have h5 := edge_lt hk0 j
    have h6 := edge_le (Finset.mem_range.mp hj)
    have h7 : (0:ℝ) ≤ (j:ℝ)/k := by positivity
    have h8 := h2 _ ⟨h7.trans h5.le, h6⟩ _ ⟨h7, h5.le.trans h6⟩ (by
      rw [Real.dist_eq, show ((j:ℝ)+1)/k - (j:ℝ)/k = 1/k by ring, abs_of_pos (by positivity)]
      exact h3)
    rw [Real.dist_eq] at h8
    have h9 := mass_nonneg h hk0 j
    have : mass f k j ≤ 1/2 := (le_abs_self _).trans h8.le
    nlinarith
  refine (Finset.sum_le_sum h4).trans_eq ?_
  rw [← Finset.mul_sum, mass_sum h hk0, mul_one]

theorem mean_nonneg (f : ℝ → ℝ) (n k : ℕ) :
    0 ≤ ∫ X, histLoss f X (evenBins k) ∂GeneralPilot.sampleLaw f n :=
  integral_nonneg fun X => histLoss_nonneg f X _

/-- **From the bias to the rate.** -/
theorem equal_order (h : SDens f) (hγ : 0 < γ) (hc : 0 < c)
    (lo : ∀ k : ℕ, 0 < k → c * (k:ℝ)^(-γ) ≤ evenBias f k)
    (hi : ∀ k : ℕ, 0 < k → evenBias f k ≤ A * (k:ℝ)^(-γ)) :
    ∃ c' A' : ℝ, 0 < c' ∧ c' < A' ∧ ∀ n : ℕ, 0 < n →
      c' * (n:ℝ)^(-(γ/(1+γ))) ≤ equalRisk f n ∧ equalRisk f n ≤ A' * (n:ℝ)^(-(γ/(1+γ))) := by
  obtain ⟨K, hK, hs⟩ := squares_le h
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hγ1 : 0 < 1 + γ := by linarith
  have hA : 0 < A := by
    have := (lo 1 one_pos).trans (hi 1 one_pos)
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at this
    linarith
  set c' := min (c * (K:ℝ)^(-γ)) (min c (1/2))
  have hc' : 0 < c' := lt_min (by positivity) (lt_min hc (by norm_num))
  refine ⟨c', A + 2, hc', ?_, fun n hn => ?_⟩
  · have : c' ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  set m : ℝ := (n:ℝ)^(1/(1+γ)) with hm
  have hm1 : 1 ≤ m := Real.one_le_rpow hn1 (by positivity)
  have hm0 : 0 < m := one_pos.trans_le hm1
  set t : ℝ := (n:ℝ)^(-(γ/(1+γ))) with ht
  have ht0 : 0 < t := by positivity
  have e1 : m^(-γ) = t := by
    rw [hm, ← Real.rpow_mul hn'.le, ht]; congr 1; ring
  have e2 : m/n = t := by
    rw [hm, ht, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn']; congr 1; field_simp; ring
  have : Nonempty {k : ℕ // 0 < k} := ⟨⟨1, one_pos⟩⟩
  constructor
  · refine le_ciInf fun ⟨k, hk⟩ => ?_
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    rw [mean_equal h hn hk]
    have hP : ∑ j ∈ Finset.range k, mass f k j ^ 2 ≤ 1 := by
      rw [← mass_sum h hk]
      refine Finset.sum_le_sum fun j hj => ?_
      have h1 := mass_nonneg h hk j
      have h2 : mass f k j ≤ 1 := by
        rw [← mass_sum h hk]; exact Finset.single_le_sum (fun i _ => mass_nonneg h hk i) hj
      nlinarith
    have hN : 0 ≤ (k:ℝ)/n * (1 - ∑ j ∈ Finset.range k, mass f k j ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    have h1 := lo k hk
    rcases lt_or_ge k K with hkK | hkK
    · have h2 : (K:ℝ)^(-γ) ≤ (k:ℝ)^(-γ) :=
        Real.rpow_le_rpow_of_nonpos hk' (by exact_mod_cast hkK.le) (by linarith)
      have h3 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by
        have : 0 < γ/(1+γ) := by positivity
        linarith)
      calc c' * t ≤ c' * 1 := by gcongr
        _ ≤ c * (K:ℝ)^(-γ) := by rw [mul_one]; exact min_le_left _ _
        _ ≤ c * (k:ℝ)^(-γ) := by gcongr
        _ ≤ _ := by linarith
    · rcases le_total (k:ℝ) m with hkm | hkm
      · have h2 : t ≤ (k:ℝ)^(-γ) := by
          rw [← e1]; exact Real.rpow_le_rpow_of_nonpos hk' hkm (by linarith)
        calc c' * t ≤ c * (k:ℝ)^(-γ) := by
              gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
          _ ≤ _ := by linarith
      · have h2 := hs k hkK
        have h3 : 0 ≤ evenBias f k := evenBias_nonneg f k
        calc c' * t ≤ 1/2 * (m/n) := by
              rw [e2]; gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
          _ ≤ (k:ℝ)/n * (1/2) := by rw [mul_comm]; gcongr
          _ ≤ (k:ℝ)/n * (1 - ∑ j ∈ Finset.range k, mass f k j ^ 2) := by gcongr; linarith
          _ ≤ _ := by linarith
  · have hk : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
    have h1 : equalRisk f n ≤ _ := ciInf_le
      (f := fun k : {k : ℕ // 0 < k} => ∫ X, histLoss f X (evenBins k) ∂GeneralPilot.sampleLaw f n)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact mean_nonneg f n k⟩ ⟨⌈m⌉₊, hk⟩
    refine h1.trans ?_
    rw [mean_equal h hn hk]
    have h2 : (⌈m⌉₊:ℝ) ≤ 2*m := by linarith [Nat.ceil_lt_add_one hm0.le]
    have h3 : (⌈m⌉₊:ℝ)^(-γ) ≤ t := by
      rw [← e1]; exact Real.rpow_le_rpow_of_nonpos hm0 (Nat.le_ceil m) (by linarith)
    have h4 : 0 ≤ ∑ j ∈ Finset.range ⌈m⌉₊, mass f ⌈m⌉₊ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h5 : (⌈m⌉₊:ℝ)/n ≤ 2*t := by
      rw [← e2, ← mul_div_assoc]; gcongr
    have h6 : (⌈m⌉₊:ℝ)/n * (1 - ∑ j ∈ Finset.range ⌈m⌉₊, mass f ⌈m⌉₊ j ^ 2) ≤ (⌈m⌉₊:ℝ)/n * 1 := by
      gcongr; linarith
    calc _ ≤ A * (⌈m⌉₊:ℝ)^(-γ) + (⌈m⌉₊:ℝ)/n * 1 := add_le_add (hi _ hk) h6
      _ ≤ A * t + 2*t := by rw [mul_one]; gcongr
      _ = _ := by ring

end OracleCount.PoleRisk
