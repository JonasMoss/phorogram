import Survey.TreePrices
import AllowedBins.Example

/-! The hypotheses of `Survey.TreePrices` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/TreePricesCheck.lean`. -/

open MeasureTheory Set Filter Survey OracleCount.AllowedBins
open scoped Topology

theorem halving (_e : ℝ × ℝ) : (({1/2} : Finset ℝ) : Set ℝ).Nonempty ∧
    (({1/2} : Finset ℝ) : Set ℝ) ⊆ Icc (1/2:ℝ) (1-1/2) := by norm_num

theorem log_width : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * (Real.log n/n)) atTop (𝓝 0) := by
  have h4 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : (n:ℝ) = (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) := by rw [← Real.rpow_add hn']; norm_num
  simp only [Function.comp]
  have h : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [mul_div_assoc', mul_comm _ (Real.log n), ← mul_div_mul_left _ _ h.ne', ← e, mul_comm (Real.log n)]

/-- Halving with bins of width at least log n/n and a high price, for either score: the best tree can be chosen
measurably, and it has the usual rate for f = ½ + x. -/
example (s : Survey.Score) : ∃ price A : ℝ, ∀ᶠ n : ℕ in atTop, ∃ B : Sample n → Survey.Bins,
    (∀ X, Survey.Near s price X (treeMenu (fun _ => (({1/2} : Finset ℝ) : Set ℝ)) (Real.log n/n)) (B X)) ∧
      Good line A B := by
  obtain ⟨p, hp, H⟩ := high_price s (η := 1/2) (a := 1) (m := 1/2) (M := 3/2) (by norm_num) le_rfl one_pos
    {1/2} (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A, hA⟩ := H p le_rfl line line_density (fun x hx => by unfold line; linarith [hx.2])
    (fun _ x hx => by unfold line; linarith [hx.1])
  refine ⟨p, A, ?_⟩
  filter_upwards [hA _ log_width, eventually_ge_atTop 2] with n h hn
  have hn' : (0:ℝ) < n := by positivity
  have hw : 0 < Real.log n/n := div_pos (Real.log_pos (by exact_mod_cast hn)) hn'
  have hw1 : Real.log n/n ≤ 1 := (div_le_one hn').mpr (Real.log_le_self hn'.le)
  have hfin := finite_treeMenu (F := {1/2}) (η := 1/2) (by norm_num) (by norm_num) hw
  have hpart {D} (hD : D ∈ treeMenu (fun _ => (({1/2} : Finset ℝ) : Set ℝ)) (Real.log n/n)) :
      OracleCount.FreePartition D := by
    obtain ⟨t, h1, -, rfl⟩ := hD
    exact CutTree.bins_free (by norm_num) (h1.balanced fun e => (halving e).2)
  obtain ⟨B, h1, h2⟩ := measurable_choice (fun (X : Sample n) D => s.value X D - p * D.card) hfin.toFinset
    ⟨{(0,1)}, by
      rw [Set.Finite.mem_toFinset]
      refine ⟨.leaf, trivial, fun e he => ?_, rfl⟩
      simp only [CutTree.bins, Finset.mem_singleton] at he
      subst he; simpa using hw1⟩
    fun D hD => (measurable_value s n (hpart (hfin.mem_toFinset.mp hD))).sub_const _
  have hnear X : Survey.Near s p X (treeMenu (fun _ => (({1/2} : Finset ℝ) : Set ℝ)) (Real.log n/n)) (B X) := by
    refine ⟨hfin.mem_toFinset.mp (h1 X).1, fun D hD => ?_⟩
    rw [of_eq, of_eq]
    linarith [(h1 X).2 D (hfin.mem_toFinset.mpr hD)]
  refine ⟨B, hnear, h (fun _ _ => (({1/2} : Finset ℝ) : Set ℝ)) B ⟨fun _ e => (halving e).1, .inl ⟨by rw [one_mul],
    fun _ e => (halving e).2⟩⟩ (.best (ae_of_all _ hnear)) ⟨?_, ?_⟩⟩
  · exact (h2 (fun X D => loss line (hist X D)) fun D _ => by
      simp only [loss_hist]
      exact OracleCount.GeneralPilot.measurable_histLoss_fixed (OracleCount.ClassRule.h1_cont line_density.h1) D).aestronglyMeasurable
  · exact (h2 (fun _ D => (D.card : ℝ)) fun _ _ => measurable_const).aestronglyMeasurable

/-- Halving with bins of width at least 1/n and any price: least squares fails. -/
example {price δ : ℝ} (hp : 0 ≤ price) (hδ : 0 < δ) := low_width line_density (m := 1/2) (η := 1/2) (w := fun n => 1/n)
  (by norm_num) (fun x hx => by unfold line; linarith [hx.1]) (by norm_num) le_rfl hp hδ (by
    refine (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_one_div_cancel hn', one_div]; rfl)

#print axioms similar_neighbours
#print axioms high_price
#print axioms low_width
