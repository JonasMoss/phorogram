module

public import RegularSecond.Noise.Main

/-! # A share below one rules out exact recovery on the unit interval

Proposition D of `regular-exact.md`. We allow set-valued rules and count any
intersection with the set of hindsight minimizers as success. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {β : ℝ}

/-- A rule whose realized gain has limiting share strictly below one has
vanishing probability of attaining the least loss, even allowing ties. -/
theorem exact_failure_of_share_lt_one (hf : UnitDensity f f')
    (P : ∀ n : ℕ, (Fin n → ℝ) → ℕ → Prop) {ρ : ℝ} (hρ : ρ < 1)
    (hP : ∀ ε > (0 : ℝ), Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m, P n X m ∧
      ε < |(unitRisk f n - lossAt f m X) / unitScale f f' n - ρ|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m, P n X m ∧
      lossAt f m X = least f X}) atTop (𝓝 0) := by
  let δ := (1 - ρ) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  have h : Likely f fun n X => ¬ ∃ m, P n X m ∧
      δ < |(unitRisk f n - lossAt f m X) / unitScale f f' n - ρ| := by
    simpa only [Likely, not_not] using hP δ hδ
  suffices H : Likely f fun n X => ¬ ∃ m, P n X m ∧ lossAt f m X = least f X by
    simpa only [Likely, not_not] using H
  refine (h.and (loss_lower noise_facts hf hδ)).mono ?_
  filter_upwards [unitRisk_near hf hδ, unitScale_pos hf.toUnitH1] with n hr hγ X hX
  rintro ⟨m, hm, he⟩
  obtain ⟨hgood, k, hk, hlow⟩ := hX
  apply hgood
  refine ⟨m, hm, lt_of_lt_of_le ?_ (le_abs_self _)⟩
  rw [he, lt_sub_iff_add_lt, lt_div_iff₀ hγ]
  have hgap : 0 < δ * unitScale f f' n := mul_pos hδ hγ
  unfold δ at *
  linarith only [hgap, (abs_le.mp hr).1, (least_le f hk X).trans hlow]

/-- Strict inequality also holds when the lag weights have nonzero total. -/
theorem LagRule.share_lt_one (hr : LagRule K a β) (hf : UnitH1 f f') :
    lagShare f f' K a < 1 := by
  let v := 2 * lagTotal K a
  have hσ := hr.formSize_pos hf v
  rw [lagShare_eq, div_lt_iff₀ hσ, one_mul]
  by_contra! h
  have hs : formSize f f' K a v ^ 2 ≤ (a 0 - a 1) ^ 2 :=
    pow_le_pow_left₀ hσ.le h 2
  rw [formSize_sq hf, Finset.sum_range_succ'] at hs
  have := slopeRatio_nonneg hf
  have hlin : 0 ≤ 3 / 4 * slopeRatio f f' * v ^ 2 := by positivity
  have hz : ∑ i ∈ Finset.range K, (a (i + 1) - a (i + 1 + 1)) ^ 2 = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hs, hlin]
  have hconst (j : ℕ) (hj : j ≤ K) : a (j + 1) = a 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hd := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz j
        (Finset.mem_range.mpr hj)
      exact (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hd)).symm.trans (ih (by omega))
  have hzero (l : ℕ) (hl : 0 < l) : a l = 0 := by
    rcases lt_or_ge K l with hK | hK
    · exact hr.lags l hK
    rw [← Nat.sub_add_cancel hl, hconst _ (by omega), ← hconst K le_rfl, hr.lags _ (by omega)]
  have hz' (i : ℕ) (hi : i ∈ Finset.Icc 1 K) := hzero i (Finset.mem_Icc.mp hi).1
  have hmean := hr.mean
  rw [lagTotal, Finset.sum_eq_zero hz',
    Finset.sum_eq_zero (fun i hi => by rw [hz' i hi, mul_zero])] at hmean
  rw [hzero 1 one_pos] at h
  linarith only [h, hσ, hmean, hr.pos]

/-- Even with ties resolved in its favour, a fixed lag rule almost never
selects a hindsight minimizer among all positive integer bin counts. -/
theorem exact_failure_lag (hf : UnitDensity f f') (hr : LagRule K a β) :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
      (∀ k ∈ menu n, lagCrit K a β m X ≤ lagCrit K a β k X) ∧
      lossAt f m X = least f X}) atTop (𝓝 0) := by
  simpa only [and_assoc] using exact_failure_of_share_lt_one hf
    (fun n X m => m ∈ menu n ∧ ∀ k ∈ menu n, lagCrit K a β m X ≤ lagCrit K a β k X)
    (hr.share_lt_one hf.toUnitH1) (by simpa only [and_assoc] using ranking_unit f f' K a β hf hr)

/-- Biased cross-validation attains share 3/√10 but misses the exact winner. -/
theorem exact_failure_bcv (hf : UnitDensity f f') :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
      (∀ k ∈ menu n, lagCrit 1 bcvWeights 10 m X ≤ lagCrit 1 bcvWeights 10 k X) ∧
      lossAt f m X = least f X}) atTop (𝓝 0) :=
  exact_failure_lag hf bcv_rule

/-- The leading least-squares CV criterion 2m/n − T₀. The exact finite-sample
leave-one-out criterion has a different coefficient on T₀. -/
def lsLeading {n : ℕ} (m : ℕ) (X : Fin n → ℝ) : ℝ :=
  2 * m / n - m / n ^ 2 * ∑ j ∈ Finset.range m, (count (1 / m) 0 X j : ℝ) ^ 2

theorem exact_failure_ls_leading (hf : UnitDensity f f') :
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m ∈ menu n,
      (∀ k ∈ menu n, lsLeading m X ≤ lsLeading k X) ∧
      lossAt f m X = least f X}) atTop (𝓝 0) := by
  let w : ℕ → ℝ := fun l => if l = 0 then -1 else 0
  have hr : LagRule 0 w 2 := by
    refine ⟨fun l hl => ?_, ?_, ?_⟩
    · simp [w, hl.ne']
    · norm_num [w, lagTotal]
    · norm_num [w]
  have he {n : ℕ} (m : ℕ) (X : Fin n → ℝ) : lagCrit 0 w 2 m X = lsLeading m X := by
    simp [lagCrit, lagTotal, w, lsLeading]
    ring
  simpa only [he] using exact_failure_lag hf hr

end OracleCount.RegularSecond
