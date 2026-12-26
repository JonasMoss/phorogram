module

public import RegularSecond.LineValues.Chain

/-! # All stages together: geometry and pointwise sums -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues

/-- Sums of functions with summable integrals. -/
theorem series_facts {e : ℕ → ℝ → ℝ} (hc : ∀ i, Continuous (e i)) (hi : ∀ i, Integrable (e i))
    (hs : ∀ x, Summable fun i => e i x) (h1 : Summable fun i => ∫ x, |e i x|) :
    Integrable (fun x => ∑' i, e i x) ∧ HasSum (fun i => ∫ x, e i x) (∫ x, ∑' i, e i x) := by
  refine ⟨⟨?_, ?_⟩, hasSum_integral_of_summable_integral_norm hi h1⟩
  · refine (measurable_of_tendsto_metrizable (f := fun n x => ∑ i ∈ Finset.range n, e i x)
      (fun n => (continuous_finsetSum _ fun i _ => hc i).measurable) ?_).aestronglyMeasurable
    exact tendsto_pi_nhds.mpr fun x => (hs x).hasSum.tendsto_sum_nat
  · have h2 (i : ℕ) : ∫⁻ x, ‖e i x‖ₑ = ENNReal.ofReal (∫ x, |e i x|) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hi i).abs (.of_forall fun _ => abs_nonneg _)]
      congr 1; ext x; rw [← Real.eNorm_abs, Real.eNorm_of_nonneg (abs_nonneg _)]
    calc _ ≤ ∫⁻ x, ∑' i, ‖e i x‖ₑ := lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm
      _ = ∑' i, ENNReal.ofReal (∫ x, |e i x|) := by
        rw [lintegral_tsum fun i => (hc i).eNorm.measurable.aemeasurable]; simp_rw [h2]
      _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => abs_nonneg _) h1]
        exact ENNReal.ofReal_lt_top

/-- A bounded function on [0,1]. -/
theorem integral_unit_le {u : ℝ → ℝ} {K : ℝ} (h0 : ∀ x ∉ Icc (0:ℝ) 1, u x = 0) (hK : ∀ x, |u x| ≤ K) :
    ∫ x, |u x| ≤ K := by
  have i2 : Integrable ((Icc (0:ℝ) 1).indicator fun _ => K) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) i2 (.of_forall fun x => ?_)).trans ?_
  · by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hx]; exact hK x
    · rw [indicator_of_notMem hx]; simp only [h0 x hx, abs_zero]; exact le_rfl
  · rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul]
    linarith

theorem integral_abs_le {u : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hu : Continuous u)
    (h0 : ∀ x ∉ Icc (0:ℝ) 1, u x = 0) (h2 : ∫ x, u x ^ 2 ≤ d ^ 2) : ∫ x, |u x| ≤ d := by
  have i2 : Integrable ((Icc (0:ℝ) 1).indicator fun _ => d) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have i1 : Integrable fun x => u x ^ 2 := (memLp_of_supp (R := 1) hu fun x hx => h0 x fun hc => by
    rw [abs_of_nonneg hc.1] at hx; linarith [hc.2]).integrable_sq
  calc _ ≤ ∫ x, (1 / (2 * d) * u x ^ 2 + 1 / 2 * (Icc (0:ℝ) 1).indicator (fun _ => d) x) := by
        refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          ((i1.const_mul _).add (i2.const_mul _)) (.of_forall fun x => ?_)
        by_cases hx : x ∈ Icc (0:ℝ) 1
        · simp only [indicator_of_mem hx]
          have e : 1 / (2 * d) * u x ^ 2 + 1 / 2 * d - |u x| = 1 / (2 * d) * (|u x| - d) ^ 2 := by
            rw [← sq_abs (u x)]; field_simp; ring
          have : 0 ≤ 1 / (2 * d) * (|u x| - d) ^ 2 := by positivity
          linarith
        · simp only [indicator_of_notMem hx, h0 x hx]; norm_num
    _ = 1 / (2 * d) * (∫ x, u x ^ 2) + 1 / 2 * d := by
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
          integral_indicator measurableSet_Icc, setIntegral_const,
          Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul]; ring
    _ ≤ 1 / (2 * d) * d ^ 2 + 1 / 2 * d := by gcongr
    _ = d := by field_simp; ring

variable {c : ℝ} {s : ℕ → State c} {r r' : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {N n : ℕ → ℕ}

section
variable (H : Chain c s r r' p N n)
include H

theorem Chain.st (i : ℕ) : Stage (∫ x, (s i).g' x ^ 2) (s i).ρ (s i).tol (r i) (r' i) (p i) (N i) (n i) :=
  (H.link i).stage

theorem Chain.tol_le (i j : ℕ) : (s (i + j)).tol ≤ (s i).tol * (1 / 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (H.link (i + j)).half
    calc _ ≤ (s (i + j)).tol / 2 := this
      _ ≤ (s i).tol * (1 / 2) ^ j / 2 := by gcongr
      _ = _ := by rw [pow_succ]; ring

theorem Chain.tol_sum (i : ℕ) : Summable (fun j => (s (j + i)).tol) ∧
    ∑' j, (s (j + i)).tol ≤ 2 * (s i).tol := by
  have gs := summable_geometric_two.mul_left (s i).tol
  have b (j : ℕ) : (s (j + i)).tol ≤ (s i).tol * (1 / 2) ^ j := by rw [add_comm]; exact H.tol_le i j
  have ds := Summable.of_nonneg_of_le (fun j => (s (j + i)).tol0.le) b gs
  refine ⟨ds, (ds.tsum_le_tsum b gs).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_two]; linarith

theorem Chain.ρ_succ (i : ℕ) : (s (i + 1)).ρ = p i / 2 ∧ (s (i + 1)).ρ ≤ (s i).ρ := by
  have h1 := (H.link i).nextρ
  have := (H.st i).pρ
  have := (s i).ρ0
  exact ⟨h1, by rw [h1]; linarith⟩

theorem Chain.ρ_anti : Antitone fun i => (s i).ρ := antitone_nat_of_succ_le fun i => (H.ρ_succ i).2

/-- Later increments are closer to 0. -/
theorem Chain.later {i l : ℕ} (hl : i < l) {x : ℝ} (hx : x ∈ Icc (p l) ((s l).ρ / 2)) :
    x ∈ Icc 0 (p i / 2) := by
  have h1 := H.ρ_anti (show i + 1 ≤ l from hl)
  simp only [(H.ρ_succ i).1] at h1
  have := (H.st i).p0
  have := (H.st l).p0
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem Chain.unit (l : ℕ) {x : ℝ} (hx : x ∈ Icc (p l) ((s l).ρ / 2)) : x ∈ Icc (0:ℝ) 1 :=
  ⟨(H.st l).p0.le.trans hx.1, by linarith [hx.2, (s l).ρ1, (s l).ρ0]⟩

/-- The increments do not overlap. -/
theorem Chain.single (x : ℝ) : ∃ l₀, ∀ l ≠ l₀, r' l x = 0 := by
  by_cases h : ∃ l, r' l x ≠ 0
  · obtain ⟨l₀, h0⟩ := h
    have m0 : x ∈ Icc (p l₀) ((s l₀).ρ / 2) := by by_contra hc; exact h0 ((H.st l₀).supp' x hc)
    refine ⟨l₀, fun l hl => ?_⟩
    by_contra h1
    have m1 : x ∈ Icc (p l) ((s l).ρ / 2) := by by_contra hc; exact h1 ((H.st l).supp' x hc)
    rcases lt_or_gt_of_ne hl with h2 | h2
    · linarith [(H.later h2 m0).2, m1.1, (H.st l).p0]
    · linarith [(H.later h2 m1).2, m0.1, (H.st l₀).p0]
  · push Not at h
    exact ⟨0, fun l _ => h l⟩

theorem Chain.sum' (x : ℝ) : Summable (fun l => r' l x) ∧ Summable (fun l => r' l x ^ 2) ∧
    (∑' l, r' l x) ^ 2 = ∑' l, r' l x ^ 2 := by
  obtain ⟨l₀, h⟩ := H.single x
  have h2 : ∀ l ≠ l₀, r' l x ^ 2 = 0 := fun l hl => by rw [h l hl]; norm_num
  have h3 := hasSum_single l₀ h
  have h4 := hasSum_single l₀ h2
  exact ⟨h3.summable, h4.summable, by rw [h3.tsum_eq, h4.tsum_eq]⟩

theorem Chain.sum (i : ℕ) (x : ℝ) : Summable (fun l => r (l + i) x) ∧
    |∑' l, r (l + i) x| ≤ 2 * (s i).tol := by
  obtain ⟨h1, h2⟩ := H.tol_sum i
  have b (l : ℕ) : ‖r (l + i) x‖ ≤ (s (l + i)).tol := (H.st (l + i)).sup x
  have h3 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) b h1
  refine ⟨h3.of_norm, ?_⟩
  exact (norm_tsum_le_tsum_norm h3).trans ((h3.tsum_le_tsum b h1).trans h2)

theorem Chain.g_eq (i : ℕ) (x : ℝ) : (s i).g x = (s 0).g x + ∑ l ∈ Finset.range i, r l x := by
  induction i with
  | zero => simp
  | succ i ih => rw [congrFun (H.link i).next x, ih, Finset.sum_range_succ]; ring

theorem Chain.energy_eq (i : ℕ) : ∫ x, (s i).g' x ^ 2 =
    (∫ x, (s 0).g' x ^ 2) + ∑ l ∈ Finset.range i, ∫ x, r' l x ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih => rw [(H.link i).next', (s i).energy_add (H.st i), ih, Finset.sum_range_succ]; ring

/-- The rest after stage i. -/
def _root_.OracleCount.RegularSecond.LineValues.tail (r : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  ∑' l, r (l + (i + 1)) x

theorem Chain.tail_cont (i : ℕ) : Continuous (tail r i) :=
  continuous_tsum (fun l => (H.st (l + (i + 1))).smooth.cont) (H.tol_sum (i + 1)).1
    fun l x => (H.st (l + (i + 1))).sup x

theorem Chain.tail_zero (i : ℕ) : ∀ x ∉ Icc 0 (p i / 2), tail r i x = 0 := by
  intro x hx
  rw [tail]
  have (l : ℕ) : r (l + (i + 1)) x = 0 :=
    (H.st _).supp x fun hc => hx (H.later (by omega) hc)
  simp [this]

theorem Chain.split (i : ℕ) (x : ℝ) : (s 0).g x + ∑' l, r l x = (s i).g x + r i x + tail r i x := by
  have h1 := (H.sum 0 x).1.sum_add_tsum_nat_add (i + 1)
  simp only [add_zero] at h1
  rw [tail, H.g_eq i, ← h1, Finset.sum_range_succ]; ring

/-- The rest changes the bias by a negligible amount. -/
theorem Chain.tail_bias (i : ℕ) {h : ℝ} (hh : 0 < h) (a : ℝ) : 0 ≤ bias (tail r i) h a ∧
    bias (tail r i) h a ≤ (s i).tol * scale (N i) := by
  have hp := (H.st i).p0
  have hp1 : p i / 2 ≤ 1 := by linarith [(H.st i).pρ, (s i).ρ1, (s i).ρ0]
  have z (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : tail r i x = 0 :=
    H.tail_zero i x fun hc => hx ⟨hc.1, hc.2.trans hp1⟩
  have hm : MemLp (tail r i) 2 volume := memLp_of_supp (R := 1) (H.tail_cont i) fun x hx =>
    z x fun hc => by rw [abs_of_nonneg hc.1] at hx; linarith [hc.2]
  refine ⟨bias_nonneg _ _ _, (bias_le_sq hm hh a).trans ?_⟩
  have t0 := (s (i + 1)).tol0
  have := integral_unit_le (u := fun x => tail r i x ^ 2) (K := (2 * (s (i + 1)).tol) ^ 2)
    (fun x hx => by simp only [z x hx]; norm_num) fun x => by
      rw [abs_pow]; gcongr; exact (H.sum (i + 1) x).2
  simp only [abs_of_nonneg (sq_nonneg (tail r i _))] at this
  refine this.trans ?_
  have := (H.link i).tiny
  nlinarith [(s (i + 1)).tol1]

end

end OracleCount.RegularSecond.LineValues
