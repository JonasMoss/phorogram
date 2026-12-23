module

public import MeshExcess.UpperPoint

/-! # Taxed knots are rare: the mean

`weight_mean` is Proposition 7 of `oracle/notes/wip/mesh-upper.md`: the mean of the sum of
λ g(k-1)^2 over the knots is at most a constant times M + E F / δ. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {η δ : ℝ} {k L M : ℕ} {g : ℕ → ℝ}

theorem baseOpt_integrable (hη2 : η^2 = δ^3) (M : ℕ) :
    Integrable (fun g => opt (baseCost η g) M) gaussLaw := by
  refine (modelOpt_integrable 1 1 δ M).congr (ae_of_all _ fun g => ?_)
  exact opt_congr fun i j h _ => baseCost_eq hη2 g h.le

theorem baseOpt_nonneg (η : ℝ) (g : ℕ → ℝ) (M : ℕ) : 0 ≤ opt (baseCost η g) M :=
  opt_nonneg (fun _ _ h => baseCost_nonneg η g h) M

theorem taxedBase_measurable (η : ℝ) (M : ℕ) : Measurable fun g => taxedBase η g M :=
  binSum_measurable (fun i j => taxCost_measurable η i j) (fun i j => baseCost_measurable η i j) M

theorem taxedBase_le (hη : 0 < η) (g : ℕ → ℝ) (M : ℕ) :
    taxedBase η g M ≤ opt (taxCost η g) M := by
  rw [← binSum_self]
  exact binSum_mono fun i j h _ => base_le_tax hη.le g h

theorem taxedBase_price (hη : 0 < η) (g : ℕ → ℝ) (hM : 0 < M) :
    taxedBase η g M ≤ opt (baseCost η g) M + (8*(η*M) + 1/(M:ℝ)) := by
  have h1 := taxedBase_le hη g M
  have h2 := tax_price hη g hM
  linarith

theorem taxedBase_integrable (hη : 0 < η) (hη2 : η^2 = δ^3) (hM : 0 < M) :
    Integrable (fun g => taxedBase η g M) gaussLaw := by
  refine ((baseOpt_integrable hη2 M).add (integrable_const (8*(η*M) + 1/(M:ℝ)))).mono'
    (taxedBase_measurable η M).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (taxedBase_nonneg η g M)]
  exact taxedBase_price hη g hM

theorem levelTerm_integrable (η Λ : ℝ) (M k m : ℕ) :
    Integrable (levelTerm η Λ M k m) gaussLaw := by
  have hm : Measurable (levelTerm η Λ M k m) :=
    Measurable.ite (taxed_measurable (rareSet_measurable k m))
      ((knotLen_measurable η k M).mul (by fun_prop)) measurable_const
  refine ((cell_pow_integrable (k-1) 1).const_mul (2*M)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (levelTerm_nonneg _ _ _ _ _ _)]
  unfold levelTerm; split_ifs
  · exact mul_le_mul_of_nonneg_right (knotLen_le _ _ _ _) (sq_nonneg _)
  · have := even_pow_nonneg (g (k-1)) 1
    positivity

theorem weight_nonneg (η : ℝ) (g : ℕ → ℝ) (M : ℕ) : 0 ≤ weight η g M :=
  knotSum_nonneg fun _ _ _ h1 h2 _ => mul_nonneg (len_pos (h1.trans h2)).le (sq_nonneg _)

theorem weight_measurable (η : ℝ) (M : ℕ) : Measurable fun g => weight η g M := by
  have h (i k j : ℕ) : Measurable fun g : ℕ → ℝ => ((j:ℝ) - i) * g (k-1) ^ 2 := by fun_prop
  exact knotSum_measurable (fun i j => taxCost_measurable η i j) h M

/-- Constant of Proposition 7. -/
def cweight : ℝ := 130 + cbad + clevel

theorem cweight_pos : 0 < cweight := by
  have := cbad_nonneg; have := clevel_pos; unfold cweight; positivity

/-- **Proposition 7.** -/
theorem weight_mean (hη : 0 < η) (hδ : 0 < δ) (hη2 : η^2 = δ^3) (h1 : δ ≤ 1/2^16)
    (hM : 0 < M) :
    Integrable (fun g => weight η g M) gaussLaw ∧
    ∫ g, weight η g M ∂gaussLaw ≤ cweight * M + 96/δ * ∫ g, taxedBase η g M ∂gaussLaw := by
  have h2 : (2:ℝ)^16 ≤ 1/δ := by
    rw [le_div_iff₀ hδ]; rw [le_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨L, hL, hL'⟩ := exists_nat_pow_near (x := 1/δ) (y := (2:ℝ)^16)
    (le_trans (by norm_num) h2) (by norm_num)
  rw [← pow_mul] at hL hL'
  have hL1 : 1 ≤ L := by
    by_contra h
    have h3 : L = 0 := by omega
    subst h3
    norm_num at hL' h2
    linarith
  have hF := taxedBase_integrable (δ := δ) hη hη2 hM
  have hb := integrable_finsetSum (μ := gaussLaw) (Finset.Icc 1 M) fun k _ => bad_integrable k L
  have hl (m : ℕ) := integrable_finsetSum (μ := gaussLaw) ((Finset.Icc 1 M).filter (16^m ≤ ·))
    fun k _ => levelTerm_integrable η (2^L/δ) M k m
  have hll := integrable_finsetSum (μ := gaussLaw) (Finset.Icc 1 L) fun m _ => hl m
  have i1 : Integrable (fun g : ℕ → ℝ => 130 * (M:ℝ) + 96/δ * taxedBase η g M) gaussLaw :=
    (integrable_const _).add (hF.const_mul _)
  have i2 : Integrable (fun g : ℕ → ℝ => 130 * (M:ℝ) + 96/δ * taxedBase η g M +
      1/δ * ∑ k ∈ Finset.Icc 1 M, (badSet k L).indicator (fun g => g (k-1) ^ 4) g) gaussLaw :=
    i1.add (hb.const_mul _)
  have i3 := i2.add hll
  have hw : Integrable (fun g => weight η g M) gaussLaw := by
    refine i3.mono' (weight_measurable η M).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (weight_nonneg η g M)]
    exact weight_le hη hδ hη2 hL1 hL g M
  refine ⟨hw, (integral_mono hw i3 fun g => weight_le hη hδ hη2 hL1 hL g M).trans ?_⟩
  have e : ∫ g, ((fun g : ℕ → ℝ => 130 * (M:ℝ) + 96/δ * taxedBase η g M +
      1/δ * ∑ k ∈ Finset.Icc 1 M, (badSet k L).indicator (fun g => g (k-1) ^ 4) g) +
      fun g => ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
        levelTerm η (2^L/δ) M k m g) g ∂gaussLaw =
      130*M + 96/δ * ∫ g, taxedBase η g M ∂gaussLaw +
      1/δ * ∑ k ∈ Finset.Icc 1 M,
        ∫ g, (badSet k L).indicator (fun g => g (k-1) ^ 4) g ∂gaussLaw +
      ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
        ∫ g, levelTerm η (2^L/δ) M k m g ∂gaussLaw := by
    rw [integral_add' i2 hll, integral_add i1 (hb.const_mul _),
      integral_add (integrable_const _) (hF.const_mul _), integral_const_mul (130:ℝ),
      integral_const_mul (96/δ), integral_const_mul (1/δ),
      integral_finsetSum _ fun k _ => bad_integrable k L, integral_finsetSum _ fun m _ => hl m,
      Finset.sum_congr rfl fun m _ => integral_finsetSum _ fun k _ =>
        levelTerm_integrable η (2^L/δ) M k m]
    simp
  refine e.le.trans ?_
  have b1 : 1/δ * ∑ k ∈ Finset.Icc 1 M,
      ∫ g, (badSet k L).indicator (fun g => g (k-1) ^ 4) g ∂gaussLaw ≤ cbad * M := by
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc 1 M) => bad_mean hδ hL' k
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h3
    refine (mul_le_mul_of_nonneg_left h3 (one_div_nonneg.2 hδ.le)).trans_eq ?_
    field_simp
  have b2 : ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
      ∫ g, levelTerm η (2^L/δ) M k m g ∂gaussLaw ≤ clevel * M := by
    have hc := clevel_pos
    have h3 : ∀ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
        ∫ g, levelTerm η (2^L/δ) M k m g ∂gaussLaw ≤ clevel * M * (1/2)^m := by
      intro m hm
      have hm := Finset.mem_Icc.1 hm
      refine (level_sum hη hm.1 (room_le hη hδ hη2 hL1 hL hm.2) M _ fun k hk =>
        (Finset.mem_filter.1 hk).2).trans_eq ?_
      ring
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum]
    have h4 (n : ℕ) : ∑ m ∈ Finset.Icc 1 n, (1/2:ℝ)^m = 1 - (1/2)^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
    rw [h4]
    have : (0:ℝ) < (1/2)^L := by positivity
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  unfold cweight
  linarith

end OracleCount.MeshExcess
