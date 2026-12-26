module

public import RegularSecond.Select.Far
public import RegularSecond.Select.Ranking
public import RegularSecond.Shared.Risk

/-! # The least loss in probability, from the noise statement -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' : ℝ → ℝ} {n m : ℕ}

/-- The least loss. -/
def least (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := ⨅ m : {m : ℕ // 0 < m}, lossAt f m X

theorem least_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) : 0 ≤ least f X :=
  Real.iInf_nonneg fun _ => loss_nonneg _ _ _ _

theorem least_le (f : ℝ → ℝ) (hm : 0 < m) (X : Fin n → ℝ) : least f X ≤ lossAt f m X :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact loss_nonneg _ _ _ _⟩ (⟨m, hm⟩ : {m : ℕ // 0 < m})

theorem le_least {f : ℝ → ℝ} {X : Fin n → ℝ} {x : ℝ} (h : ∀ m, 0 < m → x ≤ lossAt f m X) :
    x ≤ least f X := by
  have : Nonempty {m : ℕ // 0 < m} := ⟨⟨1, one_pos⟩⟩
  exact le_ciInf fun m => h m m.2

theorem measurable_least (hf : UnitH1 f f') (n : ℕ) :
    Measurable fun X : Fin n → ℝ => least f X :=
  Measurable.iInf fun m => measurable_loss
    (by have := m.2; positivity : (0:ℝ) < 1 / (m : ℕ)) hf.memLp n

theorem integrable_lossAt (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ => lossAt f m X) (sampleLaw f n) := by
  have := hf.isProbability_sample n
  have h1 : Integrable (fun X : Fin n → ℝ => bias f (1 / m) 0 +
      m / n ^ 2 * ∑ j ∈ Finset.range m, xi f m X j ^ 2) (sampleLaw f n) :=
    (integrable_const _).add ((integrable_finsetSum _ fun j _ => integrable_xi_sq hf m n j).const_mul _)
  refine h1.congr ?_
  filter_upwards [hf.ae_mem n] with X hX using (lossAt_eq hf hm hn hX).symm

theorem integrable_least (hf : UnitH1 f f') (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ => least f X) (sampleLaw f n) :=
  (integrable_lossAt hf one_pos hn).mono' (measurable_least hf n).aestronglyMeasurable
    (.of_forall fun X => by
      rw [Real.norm_of_nonneg (least_nonneg f X)]; exact least_le f one_pos X)

/-- Upper bound for −D in the window. -/
theorem loss_upper (hN : NoiseFacts) (hf : UnitDensity f f') {ε : ℝ} (hε : 0 < ε) :
    Likely f fun n X => ∀ m : ℕ, 0 < m →
      floorRisk f' n - (1 + ε) * unitScale f f' n ≤ lossAt f m X := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have FN := hN f f' hf
  have FD := FN.2 0 lossWeights 0 lossWeights_zero
  have FM := FN.2 0 (mixWeights 0 (-1) lossWeights) (0 * 0) (mixWeights_zero lossWeights_zero _ _)
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨C, hC, hR⟩ := hf.risk_expansion
  obtain ⟨B, hB, hE⟩ := near_error hA hC
  obtain ⟨c, B₁, C₁, D, hc, hC₁, hD, hP, hL⟩ := loss_everywhere FN.1 hf
  obtain ⟨η₁, p1, h1⟩ := upper_mix hf.toUnitH1 FM.upper hδ
  obtain ⟨η₂, p2, h2⟩ := mean_loss FD.mean hδ
  obtain ⟨η, q0, q1, q2⟩ : ∃ η > (0:ℝ), η < η₁ ∧ η < η₂ := by
    have hp : 0 < min η₁ η₂ := by positivity
    have := half_lt_self hp
    exact ⟨min η₁ η₂ / 2, by positivity, lt_min_iff.mp this⟩
  have hT : Likely f fun n X => Tame f c B₁ C₁ X := by
    refine tendsto_measure_of_le (u := fun n : ℕ => C₁ / n) ?_ hP
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (((likely_inside hf.toUnitH1).and hT).and ((h1 η ⟨q0, q1⟩).and
    ((h2 η ⟨q0, q2⟩).and (near_likely FD.near (half_pos q0))))).mono ?_
  filter_upwards [hE, hL, unitScale_pos hf.toUnitH1, small_scale hf.toUnitH1 B hδ, eventually_ge_atTop 1,
    (tendsto_bestCount hA).eventually_ge_atTop 1,
    (tendsto_bestCount_rpow hA (by positivity : 0 < 3 / 2 * η)).eventually_ge_atTop (2 * B + 2)]
    with n e1 e2 hγ e3 e4 e5 e6 X hX m hm
  obtain ⟨⟨x0, x1⟩, x2, x3, x4⟩ := hX
  obtain ⟨y1, -⟩ := e2 X x0 x1 m hm
  have hγ' : 0 ≤ (1 + ε) * unitScale f f' n := by positivity
  by_cases hnear : CloseTo f' n m
  swap
  · linarith [y1 hnear]
  have R1 := (abs_le.mp (hR n m e4 hm)).1
  have R2 := e1 m hnear
  have R3 : (0:ℝ) ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  rw [lossAt_split hf.toUnitH1 hm e4 x0]
  have ek : smoothRisk f' n m = floorRisk f' n + gap f' n m := by rw [gap]; ring
  by_cases hw : m ∈ window f' η n
  · have z1 := x2 m hw
    rw [show (0:ℝ) ^ 2 * formSize f f' 0 lossWeights 0 ^ 2 +
      (2 * 0 * (-1) * (lossWeights 0 - lossWeights 1) + (-1) ^ 2) = 1 by ring, Real.sqrt_one] at z1
    have z2 := (abs_le.mp x3).1
    have := gap_nonneg hA e4 (Nat.cast_pos.mpr hm : (0:ℝ) < m)
    linarith
  · rw [mem_window, not_le] at hw
    have z1 := x4 m hnear
    rw [form, zero_mul, add_zero] at z1
    have z2 := (abs_le.mp z1).1
    have z3 := (gap_near hA e4 hnear).1
    set M := bestCount f' n
    have hM : 0 < M := by linarith
    have hn : (0:ℝ) < n := by exact_mod_cast e4
    have z4 : (B + 1) * (M ^ (1 / 2 + η / 2) / n) ≤ (m - M) ^ 2 / (2 * M * n) := by
      have k1 : (M ^ (3 / 4 + η)) ^ 2 ≤ (m - M) ^ 2 := by
        rw [← sq_abs ((m:ℝ) - M)]; gcongr
      refine le_trans ?_ (div_le_div_of_nonneg_right k1 (by positivity))
      have k2 : (M ^ (3 / 4 + η)) ^ 2 = M * (M ^ (3 / 2 * η) * M ^ (1 / 2 + η / 2)) := by
        rw [← rpow_add hM, ← rpow_one_add' hM.le (by linarith), ← rpow_natCast, ← rpow_mul hM.le]
        congr 1; push_cast; ring
      rw [k2]
      calc _ = M * ((2 * B + 2) * M ^ (1 / 2 + η / 2)) / (2 * M * n) := by field_simp
        _ ≤ _ := by gcongr
    have z5 : √M / n ≤ M ^ (1 / 2 + η / 2) / n := by
      gcongr
      rw [Real.sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le e5 (by linarith)
    have z6 := mul_le_mul_of_nonneg_left z5 hB.le
    linarith

/-- Some number of bins gains nearly γ_n. -/
theorem loss_lower (hN : NoiseFacts) (hf : UnitDensity f f') {ε : ℝ} (hε : 0 < ε) :
    Likely f fun n X => ∃ m : ℕ, 0 < m ∧
      lossAt f m X ≤ floorRisk f' n - (1 - ε) * unitScale f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  have FN := hN f f' hf
  have FD := FN.2 0 lossWeights 0 lossWeights_zero
  have FM := FN.2 0 (mixWeights 0 (-1) lossWeights) (0 * 0) (mixWeights_zero lossWeights_zero _ _)
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨C, hC, hR⟩ := hf.risk_expansion
  obtain ⟨B, hB, hE⟩ := near_error hA hC
  obtain ⟨η₁, p1, h1⟩ := lower_mix hf.toUnitH1 FM.lower hδ
  obtain ⟨η₂, p2, h2⟩ := mean_loss FD.mean hδ
  obtain ⟨η, q0, q3, q1, q2⟩ : ∃ η > (0:ℝ), η < 1 / 4 ∧ η < η₁ ∧ η < η₂ := by
    have hp : 0 < min (1 / 4) (min η₁ η₂) := by positivity
    have := half_lt_self hp
    simp only [lt_min_iff] at this
    exact ⟨min (1 / 4) (min η₁ η₂) / 2, by positivity, this⟩
  refine ((likely_inside hf.toUnitH1).and ((h1 η ⟨q0, q1⟩).and (h2 η ⟨q0, q2⟩))).mono ?_
  filter_upwards [hE, window_near hA q3, inner_window hA q0 q3, small_scale hf.toUnitH1 (B + 4) hδ,
    eventually_ge_atTop 1] with n e1 e2 e3 e4 e5 X hX
  obtain ⟨x0, ⟨m, hm, z1⟩, x3⟩ := hX
  obtain ⟨w1, w2⟩ := e3 m hm
  have hnear := e2 m w1
  have hm0 := hnear.pos hA e5
  refine ⟨m, hm0, ?_⟩
  have R1 := (abs_le.mp (hR n m e5 hm0)).2
  have R2 := e1 m hnear
  have R3 : (0:ℝ) ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  rw [lossAt_split hf.toUnitH1 hm0 e5 x0]
  have ek : smoothRisk f' n m = floorRisk f' n + gap f' n m := by rw [gap]; ring
  rw [show (0:ℝ) ^ 2 * formSize f f' 0 lossWeights 0 ^ 2 +
    (2 * 0 * (-1) * (lossWeights 0 - lossWeights 1) + (-1) ^ 2) = 1 by ring, Real.sqrt_one] at z1
  have z2 := (abs_le.mp x3).2
  linarith

end OracleCount.RegularSecond
