import BinNumber.Lists

/-! # Measurable fits exist

For every tolerance τ > 0 there are k-bin histograms with bins of width at least w whose training
score is within τ of the least possible, with cuts that are measurable functions of the sample.
Moving the cuts left by less than the distance to the next observation keeps all counts, and
j w + ⌊m s⌋/m does this without making a bin shorter than w. So countably many cuts are enough. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.BinNumber
open GeneralPilot FrequencyRule

variable {n k : ℕ} {w τ : ℝ}

/-- A k-bin histogram with bins of width at least w whose training score is within τ of the least
among all such histograms. The training score is ∫ g² - (2/n) Σ g(X i). -/
structure NearBest (w τ : ℝ) (X : Fin n → ℝ) (c : Fin (k+1) → ℝ) : Prop where
  wide : WideCuts w c
  best : ∀ c' : Fin (k+1) → ℝ, WideCuts w c' → score X (cutBins c) ≤ score X (cutBins c') + τ

/-- Cuts at j w + u j, except that the last cut is 1. -/
def shiftCuts (w : ℝ) (u : Fin (k+1) → ℚ) : Fin (k+1) → ℝ :=
  fun j => if j = Fin.last k then 1 else j * w + u j

theorem floor_close {s : ℝ} : Tendsto (fun m : ℕ => ((⌊((m:ℝ)+1)*s⌋ : ℝ))/((m:ℝ)+1)) atTop (𝓝 s) := by
  have h1 : Tendsto (fun m : ℕ => s - 1/((m:ℝ)+1)) atTop (𝓝 s) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun m => ?_) fun m => ?_
  · have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
    rw [le_div_iff₀ hm, sub_mul, one_div, inv_mul_cancel₀ hm.ne']
    linarith [Int.lt_floor_add_one (((m:ℝ)+1)*s)]
  · have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
    rw [div_le_iff₀ hm, mul_comm s]
    exact Int.floor_le _

/-- Every allowed set of cuts is approached from the left by allowed cuts of the countable class. -/
theorem approx_cuts (hk : 0 < k) {c : Fin (k+1) → ℝ} (hc : WideCuts w c) :
    ∃ u : ℕ → Fin (k+1) → ℚ, (∀ m, WideCuts w (shiftCuts w (u m))) ∧
      (∀ m j, shiftCuts w (u m) j ≤ c j) ∧
      ∀ j, Tendsto (fun m => shiftCuts w (u m) j) atTop (𝓝 (c j)) := by
  let s (j : Fin (k+1)) : ℝ := c j - j * w
  let u (m : ℕ) (j : Fin (k+1)) : ℚ := (⌊((m:ℝ)+1) * s j⌋ : ℚ) / ((m:ℚ)+1)
  have hu (m j) : ((u m j : ℚ) : ℝ) = (⌊((m:ℝ)+1) * s j⌋ : ℝ) / ((m:ℝ)+1) := by simp [u]
  have hle (m j) : ((u m j : ℚ) : ℝ) ≤ s j := by
    rw [hu, div_le_iff₀ (by positivity), mul_comm (s j)]; exact Int.floor_le _
  have hd (m j) : shiftCuts w (u m) j ≤ c j := by
    unfold shiftCuts
    split_ifs with h
    · rw [h, hc.last]
    · linarith [hle m j, show s j = c j - j * w from rfl]
  refine ⟨u, fun m => ⟨?_, by simp [shiftCuts], fun j => ?_⟩, hd, fun j => ?_⟩
  · have h0 : (0 : Fin (k+1)) ≠ Fin.last k := by simp [Fin.ext_iff]; omega
    have : s 0 = 0 := by simp [s, hc.first]
    simp only [shiftCuts, h0, ite_false, hu, this]; simp
  · have h0 : j.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j).ne
    by_cases h1 : j.succ = Fin.last k
    · have h2 := hd m j.castSucc
      have h3 := hc.wide j
      rw [h1, hc.last] at h3
      rw [h1, show shiftCuts w (u m) (Fin.last k) = 1 by simp [shiftCuts]]
      linarith
    · have h2 : s j.castSucc ≤ s j.succ := by
        have := hc.wide j
        simp only [s, Fin.val_succ, Fin.val_castSucc]; push_cast; linarith
      have h3 : ((u m j.castSucc : ℚ) : ℝ) ≤ (u m j.succ : ℚ) := by
        rw [hu, hu]; gcongr
      simp only [shiftCuts, h0, h1, ite_false, Fin.val_succ, Fin.val_castSucc]
      push_cast; linarith
  · unfold shiftCuts
    split_ifs with h
    · rw [h, hc.last]; exact tendsto_const_nhds
    · simp only [hu]
      have := (floor_close (s := s j)).const_add ((j:ℝ) * w)
      rwa [show (j:ℝ) * w + s j = c j by simp [s]] at this

/-- The training score is continuous when cuts move to their place from the left. -/
theorem score_tendsto (hw : 0 < w) (X : Fin n → ℝ) {c : Fin (k+1) → ℝ} (hc : WideCuts w c)
    {d : ℕ → Fin (k+1) → ℝ} (hd : ∀ m, WideCuts w (d m)) (hle : ∀ m j, d m j ≤ c j)
    (hl : ∀ j, Tendsto (fun m => d m j) atTop (𝓝 (c j))) :
    Tendsto (fun m => score X (cutBins (d m))) atTop (𝓝 (score X (cutBins c))) := by
  have h1 : ∀ᶠ m in atTop, ∀ i j, (d m j ≤ X i ↔ c j ≤ X i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rcases le_or_gt (c j) (X i) with h | h
    · exact Eventually.of_forall fun m => iff_of_true ((hle m j).trans h) h
    · exact ((hl j).eventually_const_lt h).mono fun m hm => iff_of_false hm.not_ge h.not_ge
  simp only [score_eq (hc.cuts hw), fun m => score_eq ((hd m).cuts hw) X]
  refine Tendsto.congr' (f₁ := fun m => -∑ j : Fin k,
    sampleMass X (c j.castSucc) (c j.succ) ^ 2 / (d m j.succ - d m j.castSucc)) ?_ ?_
  · filter_upwards [h1] with m hm
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
    have : sampleMass X (d m j.castSucc) (d m j.succ) =
        sampleMass X (c j.castSucc) (c j.succ) := by
      simp only [sampleMass, hm, ← not_le]
    rw [this]
  · refine (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.div ((hl _).sub (hl _)) ?_).neg
    linarith [hc.wide j]

/-- **Measurable near-best fits exist** for every number of bins that fits and every τ > 0. -/
theorem exists_nearBest (n : ℕ) (hw : 0 < w) (hk : 0 < k) (hkw : k * w ≤ 1) (hτ : 0 < τ) :
    ∃ c : (Fin n → ℝ) → Fin (k+1) → ℝ, Measurable c ∧ ∀ X, NearBest w τ X (c X) := by
  classical
  let D := {u : Fin (k+1) → ℚ // WideCuts w (shiftCuts w u)}
  have : Nonempty D := by
    refine ⟨⟨fun _ => 0, ?_, by simp [shiftCuts], fun j => ?_⟩⟩
    · have h0 : (0 : Fin (k+1)) ≠ Fin.last k := by simp [Fin.ext_iff]; omega
      simp [shiftCuts, h0]
    · have h0 : j.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j).ne
      by_cases h1 : j.succ = Fin.last k
      · have h2 : ((j:ℕ):ℝ) + 1 = k := by
          have := congrArg Fin.val h1
          simp only [Fin.val_succ, Fin.val_last] at this
          exact_mod_cast this
        simp only [shiftCuts, h0, h1, ite_true, ite_false, Fin.val_castSucc, Rat.cast_zero]
        rw [← h2] at hkw; linarith
      · simp only [shiftCuts, h0, h1, ite_false, Fin.val_succ, Fin.val_castSucc, Rat.cast_zero]
        push_cast; linarith
  obtain ⟨e, he⟩ := exists_surjective_nat D
  let S (X : Fin n → ℝ) (i : ℕ) : ℝ := score X (cutBins (shiftCuts w (e i).1))
  have hS (i) : Measurable fun X => S X i := by
    simp only [S, score_eq ((e i).2.cuts hw)]
    exact (Finset.measurable_sum _ fun j _ =>
      ((measurable_sampleMass n _ _).pow_const 2).div_const _).neg
  have hb (X) : BddBelow (range (S X)) := by
    refine ⟨-(k * (1/w)), forall_mem_range.mpr fun i => ?_⟩
    simp only [S, score_eq ((e i).2.cuts hw)]
    refine neg_le_neg ((Finset.sum_le_card_nsmul _ _ (1/w) fun j _ => ?_).trans_eq (by simp))
    have h1 := (e i).2.wide j
    have h2 : 0 ≤ sampleMass X (shiftCuts w (e i).1 j.castSucc) (shiftCuts w (e i).1 j.succ) := by
      unfold sampleMass; positivity
    have h3 : sampleMass X (shiftCuts w (e i).1 j.castSucc) (shiftCuts w (e i).1 j.succ) ≤ 1 := by
      rw [sampleMass_card]
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    gcongr
    exact pow_le_one₀ h2 h3
  have hex (X) : ∃ i, S X i < (⨅ i, S X i) + τ := exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hτ)
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun i =>
    measurableSet_lt (hS i) ((Measurable.iInf hS).add_const τ)
  refine ⟨fun X => shiftCuts w (e (Nat.find (hex X))).1,
    (measurable_of_countable fun i => shiftCuts w (e i).1).comp hN,
    fun X => ⟨(e _).2, fun c' hc' => ?_⟩⟩
  obtain ⟨u, h1, h2, h3⟩ := approx_cuts hk hc'
  have h4 : (⨅ i, S X i) ≤ score X (cutBins c') := by
    refine ge_of_tendsto' (score_tendsto hw X hc' h1 h2 h3) fun m => ?_
    obtain ⟨i, hi⟩ := he ⟨u m, h1 m⟩
    have : S X i = score X (cutBins (shiftCuts w (u m))) := by simp only [S, hi]
    exact this ▸ ciInf_le (hb X) i
  have h5 : S X (Nat.find (hex X)) < _ := Nat.find_spec (hex X)
  exact h5.le.trans (by linarith)

/-- A finite list has a measurable member that is closest to the spline. -/
theorem exists_closest {ι : Type} [Finite ι] [Nonempty ι] {k : ι → ℕ}
    {c : ∀ i, (Fin n → ℝ) → Fin (k i + 1) → ℝ} (hc : ∀ i, Measurable (c i))
    (hC : ∀ i X, Cuts (c i X)) : ∃ R : (Fin n → ℝ) → ι, ClosestToSpline c R := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let S (X : Fin n → ℝ) (i : ι) : ℝ := listLoss (LinearTime.pilot n X) c i X
  have hS (i) : Measurable fun X => S X i := loss_meas (LinearTime.pilot_joint n) (hc i) (hC i)
  have hex (X) : ∃ m, ∀ i, S X (e m) ≤ S X i := by
    obtain ⟨i, hi⟩ := Finite.exists_min (S X)
    obtain ⟨m, rfl⟩ := he i
    exact ⟨m, hi⟩
  have hN : Measurable fun X => Nat.find (hex X) := measurable_find hex fun m => by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hS _) (hS i)
  exact ⟨fun X => e (Nat.find (hex X)),
    fun i => hN (MeasurableSet.of_discrete (s := {m | e m = i})), fun X => Nat.find_spec (hex X)⟩

end OracleCount.BinNumber
