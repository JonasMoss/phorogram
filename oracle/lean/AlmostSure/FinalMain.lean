module

public import AlmostSure.FinalPath
public import AlmostSure.FinalContents
import Mathlib.Tactic

/-! # The sharp count and the Borel law along almost every sequence

Theorems 1 and 2 of the note on almost sure convergence. The observations are the first n terms of
one infinite iid sequence. One null set serves all partitions, all pilots and all ε. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {τ : ℕ → ℝ} {r : ℕ → ℝ → ℝ}

/-- **Near fits exist** for every pilot g, every sample and every positive tolerance. Ties and the
empty sample are allowed. -/
theorem exists_near {n : ℕ} (g : ℝ → ℝ) (X : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ B, PilotNear g X B t := by
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, (unit_partition (G := 1) (by decide)).free⟩⟩
  obtain ⟨B, hB⟩ := exists_lt_of_ciInf_lt (show oracleLoss g X < oracleLoss g X + t by linarith)
  exact ⟨B.1, B.2, fun C hC => hB.le.trans (add_le_add_left
    (ciInf_le (oracleLoss_bdd g X) (⟨C, hC⟩ : {C : Bins // FreePartition C})) t)⟩

/-- Almost sure bounds for each ε hold for all ε at once. -/
theorem ae_all_eps {P : ℝ → (ℕ → ℝ) → Prop} (hP : ∀ ε ε' ω, ε ≤ ε' → P ε ω → P ε' ω)
    (h : ∀ ε, 0 < ε → ∀ᵐ ω ∂seqLaw f, P ε ω) : ∀ᵐ ω ∂seqLaw f, ∀ ε, 0 < ε → P ε ω := by
  have h1 : ∀ᵐ ω ∂seqLaw f, ∀ k : ℕ, P (1/((k:ℝ)+1)) ω :=
    ae_all_iff.mpr fun k => h _ (by positivity)
  filter_upwards [h1] with ω h1 ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact hP _ _ ω hk.le (h1 k)

/-- **Theorem 2, the count**, uniformly over all near fits. -/
theorem pilot_count_uniform (h : H1Density f)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0))
    (h0 : ∀ n x, 0 ≤ r n x) (hi : ∀ n, IntervalIntegrable (r n) volume 0 1)
    (hr : Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x) atTop (𝓝 0)) :
    ∀ᵐ ω ∂seqLaw f, ∀ ε, 0 < ε → ∀ g, PathClose f r g → ∀ᶠ n in atTop, ∀ B,
      PilotNear (g n) (first n ω) B (τ n) →
      |(occupied (first n ω) B : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε := by
  refine ae_all_eps (fun ε ε' ω hε H g hg => (H g hg).mono fun n hn B hB =>
    (hn B hB).trans hε) fun ε hε => ?_
  obtain ⟨e, he, h1⟩ := ups_ae h (half_pos hε)
  obtain ⟨M, hM, h2⟩ := budget_ae h
  filter_upwards [h1, h2, deficit_ae h hτ h0 hi hr (half_pos hε), ae_regular h]
    with ω h1 h2 h3 h4 g hg
  filter_upwards [h1, h2, h3 g hg, near_excess_path h hτ hg he hM, eventually_gt_atTop 0]
    with n h1 h2 h3 h5 hn B hB
  have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h6 := abs_le.mp (h1 B (h5 _ h2 B hB))
  have h7 := div_le_div_of_nonneg_right (h3 B hB) hR.le
  rw [add_div, mul_div_cancel_right₀ _ hR.ne'] at h7
  have h8 : (occupied (first n ω) B : ℝ) ≤ ups (first n ω) B univ := by
    rw [ups_eq hB.1 (h4 n).1 (h4 n).2]
    exact_mod_cast Nat.le_add_right _ _
  have h9 := div_le_div_of_nonneg_right h8 hR.le
  rw [abs_le]
  constructor <;> linarith [h6.1, h6.2]

/-- A positive fraction of n^{2/3} bins, if f is not uniform. -/
theorem ups_lower_ae (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∀ᵐ ω ∂seqLaw f, ∀ᶠ n in atTop, ∀ B, Excess f (first n ω) B e →
      c*(n:ℝ)^(2/3:ℝ) ≤ ups (first n ω) B univ := by
  obtain ⟨c, hc, h1⟩ := ups_lower h hne
  obtain ⟨e, he, h2⟩ := kind_ae h (Z := fun _ => univ) (α := -1) (β := 0) (σ := -1) (s := -c)
    (fun _ => .univ) le_rfl le_rfl (by norm_num) hc
    ((h1.mostly (show (0:ℝ) < 1/2 by norm_num)).transfer le_rfl
      (Eventually.of_forall fun n X hX B hB => by
        rw [kindUps_ups]; linarith [hX B hB])) (half_pos hc)
  refine ⟨c/2, e, half_pos hc, he, ?_⟩
  filter_upwards [h2] with ω h2
  filter_upwards [h2] with n h2 B hB
  have := h2 B hB
  rw [kindUps_ups] at this
  linarith

/-- **Theorem 2, the contents**, uniformly over all near fits. -/
theorem pilot_contents_uniform (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0))
    (h0 : ∀ n x, 0 ≤ r n x) (hi : ∀ n, IntervalIntegrable (r n) volume 0 1)
    (hr : Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x) atTop (𝓝 0)) :
    ∀ᵐ ω ∂seqLaw f, ∀ ε, 0 < ε → ∀ g, PathClose f r g → ∀ᶠ n in atTop, ∀ B,
      PilotNear (g n) (first n ω) B (τ n) → 0 < occupied (first n ω) B ∧
      ∑' k : ℕ, |(sizeCount (first n ω) B (k+1) : ℝ) / occupied (first n ω) B -
        borelMass (k+1)| ≤ ε := by
  refine ae_all_eps (fun ε ε' ω hε H g hg => (H g hg).mono fun n hn B hB =>
    ⟨(hn B hB).1, (hn B hB).2.trans hε⟩) fun ε hε => ?_
  obtain ⟨c, e₁, hc, he₁, hlow⟩ := ups_lower_ae h hne
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - ε/4 ≤ ∑ k ∈ Finset.range K, borelMass (k+1) := by
    have hps : HasSum (fun k => borelMass (k+1)) 1 := by
      have := (hasSum_nat_add_iff' (f := borelMass) 1).mpr hasSum_borelMass
      simpa [borelMass_zero] using this
    exact (Tendsto.eventually_const_le (by linarith : 1 - ε/4 < 1) hps.tendsto_sum_nat).exists
  -- the error allowed for one size, in units of n^{2/3}
  let η := min (ε/(4*(K+1))*(c/2)/4) (c/2)
  have hη : 0 < η := by positivity
  have hsize (k : ℕ) (_ : k ∈ Finset.range K) := size_ae (k := k+1) h (by omega) hη
  choose! e' he' hsize using hsize
  obtain ⟨e₂, he₂, -, hee⟩ := exists_common _ e' he'
  obtain ⟨M, hM, hbud⟩ := budget_ae h
  filter_upwards [hlow, (ae_ball_iff (Finset.range K).countable_toSet).mpr hsize, hbud,
    deficit_ae h hτ h0 hi hr hη, ae_regular h] with ω h1 h2 h3 h4 h5 g hg
  filter_upwards [h1, (Finset.eventually_all _).mpr h2, h3, h4 g hg,
    near_excess_path h hτ hg (lt_min he₁ he₂) hM, eventually_gt_atTop 0]
    with n h1 h2 h3 h4 h6 hn B hB
  have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have h7 := h6 _ h3 B hB
  refine shares_of_completion (f := f) hn hB.1 (h5 n).1 (h5 n).2 hε hc hR ?_ (min_le_right _ _) hK
    (h1 B (h7.mono (min_le_left _ _))) (h4 B hB) fun k hk C hC hCl hF =>
      h2 k (Finset.mem_range.mpr hk) C ⟨hC, ?_⟩ hF
  · linarith [min_le_left (ε/(4*(K+1))*(c/2)/4) (c/2)]
  · rw [hCl]
    exact (h7.mono ((min_le_right _ _).trans (hee k (Finset.mem_range.mpr hk)))).2

/-! ### Limits along every sequence of near fits -/

/-- **Theorem 2, the count.** Almost surely, for all pilots close to f along the sequence and all
near fits, the number of occupied bins has the limit of the best partition. Near fits exist for
every positive tolerance, see `exists_near`. -/
theorem pilot_count_ae (h : H1Density f)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0))
    (h0 : ∀ n x, 0 ≤ r n x) (hi : ∀ n, IntervalIntegrable (r n) volume 0 1)
    (hr : Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x) atTop (𝓝 0)) :
    ∀ᵐ ω ∂seqLaw f, ∀ (g : ℕ → ℝ → ℝ) (B : ℕ → Bins), PathClose f r g →
      (∀ᶠ n in atTop, PilotNear (g n) (first n ω) (B n) (τ n)) →
      Tendsto (fun n : ℕ => (occupied (first n ω) (B n) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ))) := by
  filter_upwards [pilot_count_uniform h hτ h0 hi hr] with ω hω g B hg hB
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hω (ε/2) (half_pos hε) g hg, hB] with n h1 h2
  rw [Real.dist_eq]
  exact (h1 _ h2).trans_lt (half_lt_self hε)

/-- **Theorem 2, the contents.** Almost surely, for all pilots close to f along the sequence and all
near fits, the shares of the bin contents converge to the Borel law in total variation. The sum
always converges, see `shares_summable`, and near fits exist, see `exists_near`. -/
theorem pilot_contents_ae (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0))
    (h0 : ∀ n x, 0 ≤ r n x) (hi : ∀ n, IntervalIntegrable (r n) volume 0 1)
    (hr : Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x) atTop (𝓝 0)) :
    ∀ᵐ ω ∂seqLaw f, ∀ (g : ℕ → ℝ → ℝ) (B : ℕ → Bins), PathClose f r g →
      (∀ᶠ n in atTop, PilotNear (g n) (first n ω) (B n) (τ n)) →
      Tendsto (fun n => ∑' k : ℕ, |(sizeCount (first n ω) (B n) (k+1) : ℝ) /
        occupied (first n ω) (B n) - borelMass (k+1)|) atTop (𝓝 0) := by
  filter_upwards [pilot_contents_uniform h hne hτ h0 hi hr] with ω hω g B hg hB
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hω (ε/2) (half_pos hε) g hg, hB] with n h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
  exact (h1 _ h2).2.trans_lt (half_lt_self hε)

/-- **Theorem 1, the count**, uniformly over all near fits. -/
theorem oracle_count_uniform (h : H1Density f)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂seqLaw f, ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ B, PilotNear f (first n ω) B (τ n) →
      |(occupied (first n ω) B : ℝ) / (n:ℝ)^(2/3:ℝ) -
        countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ)| ≤ ε :=
  (pilot_count_uniform h hτ (r := fun _ _ => 0) (fun _ _ => le_rfl) (by simp) (by simp)).mono
    fun _ H ε hε => H ε hε _ (pathClose_self h)

/-- **Theorem 1, the contents**, uniformly over all near fits. -/
theorem oracle_contents_uniform (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂seqLaw f, ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ B, PilotNear f (first n ω) B (τ n) →
      0 < occupied (first n ω) B ∧
      ∑' k : ℕ, |(sizeCount (first n ω) B (k+1) : ℝ) / occupied (first n ω) B -
        borelMass (k+1)| ≤ ε :=
  (pilot_contents_uniform h hne hτ (r := fun _ _ => 0) (fun _ _ => le_rfl) (by simp)
    (by simp)).mono fun _ H ε hε => H ε hε _ (pathClose_self h)

/-- **Theorem 1, the count.** Almost surely the number of occupied bins of all near best partitions
divided by n^{2/3} converges to the constant of the sharp count. Near fits exist for every positive
tolerance, see `exists_near`. -/
theorem oracle_count_ae (h : H1Density f)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂seqLaw f, ∀ B : ℕ → Bins, (∀ᶠ n in atTop, PilotNear f (first n ω) (B n) (τ n)) →
      Tendsto (fun n : ℕ => (occupied (first n ω) (B n) : ℝ) / (n:ℝ)^(2/3:ℝ)) atTop
        (𝓝 (countC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(1/3:ℝ))) :=
  (pilot_count_ae h hτ (r := fun _ _ => 0) (fun _ _ => le_rfl) (by simp) (by simp)).mono
    fun _ H B => H _ B (pathClose_self h)

/-- **Theorem 1, the contents.** Almost surely the shares of the bin contents of all near best
partitions converge to the Borel law in total variation. The sum always converges, see
`shares_summable`, and near fits exist, see `exists_near`. -/
theorem oracle_contents_ae (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂seqLaw f, ∀ B : ℕ → Bins, (∀ᶠ n in atTop, PilotNear f (first n ω) (B n) (τ n)) →
      Tendsto (fun n => ∑' k : ℕ, |(sizeCount (first n ω) (B n) (k+1) : ℝ) /
        occupied (first n ω) (B n) - borelMass (k+1)|) atTop (𝓝 0) :=
  (pilot_contents_ae h hne hτ (r := fun _ _ => 0) (fun _ _ => le_rfl) (by simp)
    (by simp)).mono fun _ H B => H _ B (pathClose_self h)

end OracleCount.AlmostSure
