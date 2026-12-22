module

public import Count.Fit

/-! The fitted integral agrees with the empirical left count at every knot,
including a knot chosen at a sample point. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {B : Bins} {allowed : ℝ → Prop} {e : ℝ × ℝ}
  {x : ℝ} {X : Fin n → ℝ}

theorem PartitionOn.integral_in_bin (h : PartitionOn allowed B) (X : Fin n → ℝ)
    (he : e ∈ B) (hx : x ∈ Icc e.1 e.2) :
    (∫ t in e.1..x, histogram X B t) = (x - e.1) * sampleHeight X e.1 e.2 := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const,
    intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico
    (fun t ht => h.histogram_eq X he ⟨ht.1, ht.2.trans_le hx.2⟩)

theorem PartitionOn.at_knot (h : PartitionOn allowed B) (hX : ∀ i, 0 ≤ X i)
    (hx : x ∈ Icc (0:ℝ) 1) (hk : ∀ e ∈ B, e.1 < x → e.2 ≤ x) :
    (∫ t in (0:ℝ)..x, histogram X B t) = leftCDF X x := by
  let S := B.filter fun e => e.2 ≤ x
  have sub : S ⊆ B := Finset.filter_subset _ _
  have cov (t : ℝ) (ht : t ∈ Ico (0:ℝ) x) : ∃ e ∈ S, t ∈ Ico e.1 e.2 := by
    obtain ⟨e, he, hte⟩ := h.covers t ⟨ht.1, ht.2.trans_le hx.2⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hk e he (hte.1.trans_lt ht.2)⟩, hte⟩
  have u : (⋃ e ∈ S, Ico e.1 e.2) = Ico (0:ℝ) x := by
    refine Subset.antisymm (iUnion₂_subset fun e he => Ico_subset_Ico
      (h.proper e (sub he)).1 (Finset.mem_filter.mp he).2) ?_
    intro t ht
    obtain ⟨e, he, ht'⟩ := cov t ht
    exact mem_iUnion₂.mpr ⟨e, he, ht'⟩
  have hI (e : ℝ × ℝ) (he : e ∈ S) : IntegrableOn (histogram X B) (Ico e.1 e.2) := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    have hp := h.proper e (sub he)
    exact ((h.histogram_integrable X).mono_set (by
      rw [uIcc_of_le hp.2.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hp.1 hp.2.2) : IntervalIntegrable _ volume e.1 e.2).1
  rw [intervalIntegral.integral_of_le hx.1, ← integral_Ico_eq_integral_Ioc, ← u,
    integral_biUnion_finset S (fun _ _ => measurableSet_Ico)
      (fun _ he _ hf hne => h.disjoint (sub he) (sub hf) hne) hI]
  trans ∑ e ∈ S, sampleMass X e.1 e.2
  · refine Finset.sum_congr rfl fun e he => ?_
    have hp := (h.proper _ (sub he)).2.1
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.le,
      h.integral_in_bin X (sub he) ⟨hp.le, le_rfl⟩, sampleHeight,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hp.ne')]
  · unfold sampleMass leftCDF
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · obtain ⟨e, he, hie⟩ := cov _ ⟨hX i, hi⟩
      rw [Finset.sum_eq_single_of_mem _ he]
      · exact ite_eq_left hie
      · exact fun f hf hne => ite_eq_right fun hf' =>
          Set.disjoint_left.mp (h.disjoint (sub hf) (sub he) hne) hf' hie
    · exact Finset.sum_eq_zero fun e he => ite_eq_right fun hie =>
        hi (hie.2.trans_le (Finset.mem_filter.mp he).2)

theorem PartitionOn.integral_eq_fittedCDF (h : PartitionOn allowed B) (hX : ∀ i, 0 ≤ X i)
    (he : e ∈ B) (hx : x ∈ Icc e.1 e.2) :
    (∫ t in (0:ℝ)..x, histogram X B t) = fittedCDF X e.1 e.2 x := by
  obtain ⟨hl, hlr, hr⟩ := h.proper _ he
  have hk : ∀ f ∈ B, f.1 < e.1 → f.2 ≤ e.1 := by
    intro f hf hlt
    rcases h.sep f hf e he with rfl | hle | hle
    · exact (lt_irrefl _ hlt).elim
    · exact hle
    · exact (hlt.not_ge (hlr.le.trans hle)).elim
  have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable (histogram X B) volume a b := by
    apply (h.histogram_integrable X).mono_set
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint 0 e.1 le_rfl hl (hlr.le.trans hr)) (hint e.1 x hl hx.1 (hx.2.trans hr)),
    h.at_knot hX ⟨hl, hlr.le.trans hr⟩ hk, h.integral_in_bin X he hx]
  rfl

/-- Crossing of the integrated fit by a sample jump, with both margins. -/
theorem PartitionOn.crossing_iff (h : PartitionOn allowed B) (hX : ∀ i, 0 ≤ X i)
    (he : e ∈ B) (hx : x ∈ Icc e.1 e.2) (m : ℝ) :
    RobustCrossing X e.1 e.2 m x ↔
      leftCDF X x + m ≤ (∫ t in (0:ℝ)..x, histogram X B t) ∧
      (∫ t in (0:ℝ)..x, histogram X B t) + m ≤ rightCDF X x := by
  rw [h.integral_eq_fittedCDF hX he hx, RobustCrossing]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

end OracleCount
