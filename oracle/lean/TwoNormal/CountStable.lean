module

public import TameBins.FlatStable
import Mathlib.Tactic

/-!
# The number of up-crossings is stable for all lines near the data

`TameBins.FlatPiece.tube_stable` for lines near the diagonal, here for all lines whose values at 0
and 1 are within `A √k` of the data. The estimate in a cell holds for all lines of small energy at
once, so no net of lines is needed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Count
open TameBins.FlatPiece
open OracleCount (draw iidLaw HasEnergyOn preState windowJumps)
open OracleCount.SharpCount

variable {k K : ℕ} {Y : Fin k → ℝ} {a c d c' d' h p ε e A η δ : ℝ}

/-- In each of `K` cells each line within `A √k` of the data at 0 and 1 has few up-crossings, and
all lines close to it in the cell have about as many. -/
def Firm (K : ℕ) (A η ε : ℝ) (Y : Fin k → ℝ) : Prop := ∀ i < K, ∀ c d : ℝ, |c| ≤ A * √k →
  |c + d - k| ≤ A * √k → (ups (line c d) Y (cellAt (1 / K) i) : ℝ) ≤ ε * √k ∧
    ∀ c' d' : ℝ, |line (c' - c) (d' - d) (i * (1 / K))| ≤ η * √k →
      |line (c' - c) (d' - d) (i * (1 / K) + 1 / K)| ≤ η * √k →
      |(ups (line c' d') Y (cellAt (1 / K) i) : ℝ) - ups (line c d) Y (cellAt (1 / K) i)| ≤
        ε * √k / K

/-- Two lines close to each other in a good cell have about the same number of up-crossings. -/
theorem cell_near (hY : Function.Injective Y) (ha : 0 < a) (hh : 0 < h) (hk : 1 ≤ (k : ℝ) * h)
    (hG : TubeGood a δ (1 / √(k * h)) (windowJumps p h (draw k Y)))
    (h0 : HasEnergyOn (cellCurve (line c d) Y p h) 0 1 1)
    (h1 : HasEnergyOn (cellCurve (line c' d') Y p h) 0 1 1)
    (e0 : |line (c' - c) (d' - d) p| ≤ e) (e1 : |line (c' - c) (d' - d) (p + h)| ≤ e) :
    |(ups (line c' d') Y (Ioc p (p + h)) : ℝ) - ups (line c d) Y (Ioc p (p + h))| ≤
      2 * δ * √(k * h) + e / a ^ 2 := by
  have hs : 0 < √((k : ℝ) * h) := Real.sqrt_pos.mpr (by linarith)
  have t0 := hG _ h0
  have t1 := hG _ h1
  set ν := 1 / √((k : ℝ) * h) with hν
  set τ := windowJumps p h (draw k Y)
  have i0 := OracleCount.SharpCount.tube_integrable ha h0.continuousOn ν τ
  have i1 := OracleCount.SharpCount.tube_integrable ha h1.continuousOn ν τ
  have hdiff : |(∫ s in (0 : ℝ)..1, tri a (preState ν τ s - cellCurve (line c' d') Y p h s)) -
      ∫ s in (0 : ℝ)..1, tri a (preState ν τ s - cellCurve (line c d) Y p h s)| ≤
        e / √(k * h) / a ^ 2 := by
    rw [← intervalIntegral.integral_sub i1 i0]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun s => tri a (preState ν τ s - cellCurve (line c' d') Y p h s) -
        tri a (preState ν τ s - cellCurve (line c d) Y p h s))
      (C := e / √(k * h) / a ^ 2) (fun s hs' => by
        rw [uIoc_of_le zero_le_one] at hs'
        refine (bump_lipschitz ha _ _).trans ?_
        have g1 : preState ν τ s - cellCurve (line c' d') Y p h s -
            (preState ν τ s - cellCurve (line c d) Y p h s) =
              -(line (c' - c) (d' - d) (p + h * s) / √((k : ℝ) * h)) := by
          simp only [cellCurve, line]; field_simp; ring
        rw [g1, abs_neg, abs_div, abs_of_pos hs]
        gcongr
        exact line_close (Ioc_subset_Icc_self hs') e0 e1)
    simpa using this
  rw [ups_cell hY hh hk, ups_cell hY hh hk]
  have fin : ν * |(unitUps ν 0 τ (cellCurve (line c' d') Y p h) univ : ℝ) -
      unitUps ν 0 τ (cellCurve (line c d) Y p h) univ| ≤ 2 * δ + e / √(k * h) / a ^ 2 := by
    have hν0 : 0 < ν := by positivity
    rw [← abs_of_pos hν0, ← abs_mul, mul_sub, abs_of_pos hν0]
    rw [abs_le] at t0 t1 hdiff ⊢
    constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, hdiff.1, hdiff.2]
  rw [hν, one_div_mul_eq_div, div_le_iff₀ hs] at fin
  refine fin.trans_eq ?_
  field_simp

/-- A line that rises in the cell about as the diagonal has a small energy. -/
theorem slope_energy (hh : 0 < h) (hk : 1 ≤ (k : ℝ) * h) (hd : |(d - k) * h| ≤ √(k * h)) :
    HasEnergyOn (cellCurve (line c d) Y p h) 0 1 1 := by
  have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left (by linarith) hh.le
  refine cell_energy hh hk0 ?_
  have g1 := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).2 hd
  rw [sq_abs, Real.sq_sqrt (by positivity)] at g1
  refine le_of_mul_le_mul_right (a := h) ?_ hh
  linarith

/-- **Stability for all lines near the data.** -/
theorem firm (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (K : ℕ) (η : ℝ), 0 < K ∧ 0 < η ∧
    ∀ᶠ k : ℕ in atTop, ∃ F : Set (Fin k → ℝ), (iidLaw uniformLaw k).real F ≤ ε ∧
      ∀ᵐ Y ∂iidLaw uniformLaw k, Y ∉ F → Firm K A η ε Y := by
  obtain ⟨M, hM, H⟩ := TameBins.FlatPiece.cell_charge
  obtain ⟨C, hC, HC⟩ := cell_failure
  have hM4 := hM 4
  obtain ⟨K, hK⟩ := exists_nat_ge (max (max (16 * A ^ 2) 2) (2 * M 4 / ε ^ 5))
  obtain ⟨hK, hKM⟩ := max_le_iff.mp hK
  obtain ⟨hKA, hK2⟩ := max_le_iff.mp hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK0
  have hsK2 : √(K : ℝ) * √K = K := Real.mul_self_sqrt hK0.le
  have hAK : 4 * A ≤ √K := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨a, ε₀, ha, hε₀, hT⟩ := likely_tube (δ := ε / (4 * √K)) (ν := ε / (2 * C * K))
    (by positivity) (by positivity)
  refine ⟨K, min (1 / (4 * √K)) (a ^ 2 * ε / (2 * K)), by exact_mod_cast hK0, by positivity, ?_⟩
  set η := min (1 / (4 * √K)) (a ^ 2 * ε / (2 * K)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / (4 * √K) := min_le_left _ _
  have hη2 : η ≤ a ^ 2 * ε / (2 * K) := min_le_right _ _
  filter_upwards [eventually_ge_atTop K,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (K / ε₀ ^ 2)] with k hkK hkε
  have hk0 : (0 : ℝ) < k := hK0.trans_le (by exact_mod_cast hkK)
  have hk1 : 0 < k := by exact_mod_cast hk0
  let h : ℝ := 1 / K
  have hh : 0 < h := by positivity
  have hKh : (K : ℝ) * h = 1 := by simp only [h]; field_simp
  have hkh : 1 ≤ (k : ℝ) * h := by rw [mul_one_div, one_le_div hK0]; exact_mod_cast hkK
  have hs : 0 < √((k : ℝ) * h) := Real.sqrt_pos.mpr (by linarith)
  have hsk : √((k : ℝ) * h) * √K = √k := by
    rw [← Real.sqrt_mul (by positivity), mul_assoc, mul_comm h, hKh, mul_one]
  have hsε : 1 / √((k : ℝ) * h) < ε₀ := by
    rw [one_div_lt hs hε₀]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [div_pow, one_pow, mul_one_div, lt_div_iff₀ hK0, one_div_mul_eq_div]
    exact hkε
  have hh2 : h ≤ 1 / 2 := (div_le_div_iff₀ hK0 two_pos).mpr (by linarith)
  have hend (i : ℕ) (hi : i < K) : (i : ℝ) * h + h ≤ 1 := by
    have : ((i : ℝ) + 1) ≤ K := by exact_mod_cast hi
    calc (i : ℝ) * h + h = (i + 1) * h := by ring
      _ ≤ K * h := by gcongr
      _ = 1 := hKh
  have cell (i : ℕ) (hi : i < K) := H k (i * h) h (by positivity) hh (hend i hi) hh2 hkh
  choose! Q h1 h2 h3 h4 using cell
  have tube (i : ℕ) (hi : i < K) := HC _ _ _ hT _ _ dens_one' k (i * h) h hk1 (by positivity) hh
    (hend i hi) hh2 hkh hsε
  choose! F f1 f2 f3 using tube
  let B (i : ℕ) : Set (Fin k → ℝ) := {Y | ε * √K ≤ Q i Y} ∪ F i
  have hBp (i : ℕ) (hi : i < K) : (iidLaw uniformLaw k).real (B i) ≤ ε / K := by
    refine (measureReal_union_le _ _).trans ?_
    have g1 : (iidLaw uniformLaw k).real {Y | ε * √K ≤ Q i Y} ≤ ε / (2 * K) := by
      have g2 := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw uniformLaw k)
        (f := fun Y => Q i Y ^ 4)
        (ae_of_all _ fun Y => pow_nonneg (h2 i hi Y) 4) (h3 i hi 4).1 ((ε * √K) ^ 4)
      have g3 : (iidLaw uniformLaw k).real {Y | ε * √K ≤ Q i Y} ≤
          (iidLaw uniformLaw k).real {Y | (ε * √K) ^ 4 ≤ Q i Y ^ 4} :=
        measureReal_mono fun Y (hY : ε * √K ≤ Q i Y) =>
          show (ε * √K) ^ 4 ≤ Q i Y ^ 4 from pow_le_pow_left₀ (by positivity) hY 4
      have g4 : (ε * √K) ^ 4 = ε ^ 4 * K ^ 2 := by
        rw [mul_pow, show √(K : ℝ) ^ 4 = (√(K : ℝ) * √K) ^ 2 by ring, hsK2]
      have g5 : ε ^ 4 * K ^ 2 * (iidLaw uniformLaw k).real {Y | ε * √K ≤ Q i Y} ≤ M 4 := by
        rw [← g4]
        exact (mul_le_mul_of_nonneg_left g3 (by positivity)).trans (g2.trans (h3 i hi 4).2)
      rw [div_le_iff₀ (by positivity)] at hKM
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left (a := ε ^ 4 * K) ?_ (by positivity)
      linarith
    have g2 : (iidLaw uniformLaw k).real (F i) ≤ ε / (2 * K) := by
      have := f2 i hi
      rw [dens_one] at this
      refine this.trans_eq ?_
      field_simp
    calc _ ≤ ε / (2 * K) + ε / (2 * K) := add_le_add g1 g2
      _ = ε / K := by field_simp; ring
  refine ⟨⋃ i ∈ Finset.range K, B i, ?_, ?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε / K)
      fun i hi => hBp i (Finset.mem_range.mp hi)).trans_eq ?_)
    simp; field_simp
  have h6 : ∀ᵐ Y ∂iidLaw uniformLaw k, ∀ i : ℕ, i < K → ∀ v,
      HasEnergyOn (cellCurve v Y (i * h) h) 0 1 1 →
        (ups v Y (cellAt h i) : ℝ) ≤ √(k * h) * Q i Y := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i < K
    · exact (h4 i hi).mono fun Y hY _ => hY
    · exact ae_of_all _ fun Y hi' => absurd hi' hi
  filter_upwards [h6, ae_inj k] with Y hY hinj hYF i hi c d hc hd
  have hYB : Y ∉ B i := fun h => hYF (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, h⟩)
  have hQ : Q i Y < ε * √K := not_le.mp fun h => hYB (.inl h)
  have hG := f3 i hi Y fun h => hYB (.inr h)
  rw [times_one] at hG
  -- the slopes
  have s0 : |(d - k) * h| ≤ √(k * h) / 2 := by
    have g1 : |d - k| ≤ 2 * A * √k := by
      have := abs_sub (c + d - k) c
      rw [show c + d - k - c = d - k by ring] at this; linarith
    rw [abs_mul, abs_of_pos hh]
    calc |d - k| * h ≤ 2 * A * √k * h := by gcongr
      _ = 4 * A * (√(k * h) * √K * h / 2) := by rw [hsk]; ring
      _ ≤ √K * (√(k * h) * √K * h / 2) := by gcongr
      _ = √(k * h) * (√K * √K * h) / 2 := by ring
      _ = _ := by rw [hsK2, hKh, mul_one]
  have en0 : HasEnergyOn (cellCurve (line c d) Y (i * h) h) 0 1 1 :=
    slope_energy hh hkh (s0.trans (by linarith))
  refine ⟨(hY i hi _ en0).trans ?_, fun c' d' hc' hd' => ?_⟩
  · calc √((k : ℝ) * h) * Q i Y ≤ √((k : ℝ) * h) * (ε * √K) := by gcongr
      _ = ε * (√((k : ℝ) * h) * √K) := by ring
      _ = ε * √k := by rw [hsk]
  change |line (c' - c) (d' - d) (i * h)| ≤ _ at hc'
  change |line (c' - c) (d' - d) (i * h + h)| ≤ _ at hd'
  have s1 : |(d' - d) * h| ≤ √(k * h) / 2 := by
    have g1 : (d' - d) * h = line (c' - c) (d' - d) (i * h + h) -
        line (c' - c) (d' - d) (i * h) := by unfold line; ring
    rw [g1]
    refine (abs_sub _ _).trans ((add_le_add hd' hc').trans ?_)
    rw [← hsk]
    calc _ = 2 * (η * (√((k : ℝ) * h) * √K)) := by ring
      _ ≤ 2 * (1 / (4 * √K) * (√((k : ℝ) * h) * √K)) := by gcongr
      _ = _ := by field_simp; norm_num
  have en1 : HasEnergyOn (cellCurve (line c' d') Y (i * h) h) 0 1 1 := by
    refine slope_energy hh hkh ?_
    rw [show (d' - k) * h = (d' - d) * h + (d - k) * h by ring]
    exact (abs_add_le _ _).trans (by linarith)
  refine (cell_near hinj ha hh hkh hG en0 en1 hc' hd').trans ?_
  have g1 : η * √k / a ^ 2 ≤ ε * √k / K / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc η * √k ≤ a ^ 2 * ε / (2 * K) * √k := by gcongr
      _ = _ := by field_simp
  have g2 : 2 * (ε / (4 * √K)) * √(k * h) = ε * √k / K / 2 := by
    rw [← hsk, ← hsK2]; field_simp; norm_num
  linarith

end TwoNormal.Count
