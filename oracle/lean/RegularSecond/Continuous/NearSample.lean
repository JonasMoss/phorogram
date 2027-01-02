module

public import RegularSecond.Continuous.NearGeometry

/-! # Centered counts at all mesh bins meeting the near region -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Rounding
open Upper LineFormula LineGap

variable {f : ℝ → ℝ} {n : ℕ} {u w b : ℝ}

/-- A Bernstein bound for a single mesh cell. -/
theorem cell_rare (hf : WeakDensity f) (hu : 100 ≤ u) (hn : (n:ℝ) = u^120)
    (hl : 10 * log (n:ℝ) ≤ u) (hF : ∀ y, f y ≤ u) (hw : Width u w) (b : ℝ) (j : ℤ) :
    (sampleLaw f n).real {X | u^45 < |dev (dlaw f) (cell w b j) X|} ≤ 2/(n:ℝ)^10 := by
  have := hf.isProbability_sample n
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hn' : (0:ℝ) < n := hn.symm ▸ (show 0 < u^120 by positivity)
  have h0 := hw.pos
  have ht : 2 * (1/u^42) ≤ 1 := by
    field_simp
    exact le_trans (by linarith) (show u ≤ u^42 by
      simpa using pow_le_pow_right₀ hu1 (by norm_num : (1:ℕ) ≤ 42))
  have hA : ∫ x in cell w b j, f x ≤ u * (1/u^39) := by
    rw [← dlaw_real_weak hf (measurableSet_cell _ _ _)]
    refine (mass_short hf hF (show b + (j:ℝ)*w ≤ b + ((j:ℝ)+1)*w by linarith)).trans ?_
    rw [show b+((j:ℝ)+1)*w-(b+j*w) = w by ring]
    exact mul_le_mul_of_nonneg_left hw.upper hu0.le
  have he : n * (1/u^42)^2 * (∫ x in cell w b j, f x) - (1/u^42) * u^45 ≤
      - (10:ℝ) * log n := by
    have h1 : (n:ℝ) * (1/u^42)^2 * (∫ x in cell w b j, f x) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans ?_
      rw [hn];field_simp; nlinarith
    have h2 : 1/u^42 * u^45 = u^3 := by field_simp
    have h3 : u^2 ≤ u^3 := pow_le_pow_right₀ hu1 (by decide)
    linarith [show u+1 ≤ u^2 by nlinarith]
  have ht' := cen_tail (n := n) hf (measurableSet_cell w b j) (by positivity) ht (u^45)
  have he' : exp (- (10:ℝ) * log n) = 1/(n:ℝ)^10 := by
    rw [neg_mul,exp_neg,one_div,show (10:ℝ) * log n = log ((n:ℝ)^10) by rw [log_pow];norm_num,
      exp_log (by positivity)]
  have hs : {X : Fin n → ℝ | u^45 < |dev (dlaw f) (cell w b j) X|} ⊆
      {X | u^45 ≤ |cen f (cell w b j) X|} := by
    intro X hx
    simp only [mem_ofPred_eq,LineFormula.dev,cen,dlaw_real_weak hf (measurableSet_cell w b j)] at hx ⊢
    exact hx.le
  refine (measureReal_mono hs).trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal]
  refine ht'.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show 2/(n:ℝ)^10 = 2 * exp (-(10:ℝ) * log n) by rw [he'];ring]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num)

/-- The same sample works simultaneously for a list of mesh grids. -/
theorem list_rare (hf : WeakDensity f) (hu : 100 ≤ u) (hn : (n:ℝ) = u^120)
    (hl : 10 * log (n:ℝ) ≤ u) (hF : ∀ y, f y ≤ u) {S : Finset (ℝ × ℝ)}
    (hc : S.card ≤ n^6) (hS : ∀ H ∈ S, Width u H.1) :
    sampleLaw f n {X | ∃ H ∈ S, ∃ j ∈ bins (M u),
      u^45 < |dev (dlaw f) (cell H.1 H.2 j) X|} ≤ ENNReal.ofReal (2/(n:ℝ)^3) := by
  have := hf.isProbability_sample n
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hn' : (0:ℝ) < n := hn.symm ▸ (show 0 < u^120 by positivity)
  have hc' : (S.card : ℝ) ≤ (n:ℝ)^6 := by exact_mod_cast hc
  have hb : ((bins (M u)).card : ℝ) ≤ n := by
    rw [hn]
    exact (m_card hu).trans (pow_le_pow_right₀ hu1 (by norm_num))
  rw [show {X : Fin n → ℝ | ∃ H ∈ S, ∃ j ∈ bins (M u),
      u^45 < |dev (dlaw f) (cell H.1 H.2 j) X|} = ⋃ H ∈ S, ⋃ j ∈ bins (M u),
      {X | u^45 < |dev (dlaw f) (cell H.1 H.2 j) X|} by ext; simp]
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (((bins (M u)).card : ℝ) * (2/(n:ℝ)^10)) ?_).trans ?_)
  · intro H hH
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun j _ => cell_rare hf hu hn hl hF (hS H hH) H.2 j
  · rw [nsmul_eq_mul]
    calc _ ≤ (n:ℝ)^6 * (n * (2/n^10)) := by gcongr
      _ = _ := by field_simp

end OracleCount.RegularSecond.Continuous.Rounding
