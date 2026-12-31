module
public import HistogramAIC.PathBound
public import Penalised.FastScanRescale
import Mathlib.Tactic

/-! Two-sided Brownian motion minus a|u|^r, r > 1/2, is bounded by an integrable variable. The proof
uses the blocks [0, 2^k], Brownian scaling and the moments of the unit oscillation. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised.Local Penalised.Extreme.Fast.ScanRescale

/-- Oscillation of the path over [0, 2^k], scaled to the unit interval. -/
def blockOsc (k : ℕ) (W : Path) : ℝ := osc (scale ((1/2)^k) W)

theorem le_osc (W : Path) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |W x - W 0| ≤ osc W :=
  le_ciSup (f := fun x : Icc (0:ℝ) 1 => |W x - W 0|)
    (isCompact_range (show Continuous (fun x : Icc (0:ℝ) 1 => |W x - W 0|) by fun_prop)).bddAbove
    ⟨x, hx⟩

theorem osc_nonneg (W : Path) : 0 ≤ osc W :=
  (abs_nonneg _).trans (le_osc W (left_mem_Icc.mpr zero_le_one))

theorem block_ge (W : Path) (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 2^k) :
    |W x - W 0| ≤ √(2^k) * blockOsc k W := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have h := le_osc (scale ((1/2)^k) W) (x := x / 2^k) ⟨by positivity, (div_le_one h2).mpr hx⟩
  have e1 : max (x/2^k) 0 / (1/2)^k = x := by
    rw [max_eq_left (by positivity), one_div, inv_pow]; field_simp
  have e2 : √((1/2:ℝ)^k) = (√(2^k))⁻¹ := by rw [one_div, inv_pow, Real.sqrt_inv]
  have e3 : |scale ((1/2)^k) W (x/2^k) - scale ((1/2)^k) W 0| = (√(2^k))⁻¹ * |W x - W 0| := by
    simp only [scale, ContinuousMap.coe_mk, e1, e2, max_self, zero_div, sub_self, mul_zero, sub_zero,
      abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [e3] at h
  have h3 : 0 < √((2:ℝ)^k) := Real.sqrt_pos.mpr h2
  exact (inv_mul_le_iff₀ h3).mp h

variable {a r : ℝ}

/-- The k-th term of the bound. -/
def term (b : ℝ) (m k : ℕ) (W : Path) : ℝ := (b⁻¹)^m * blockOsc k W ^ (m+1) * (1/2)^k

def series (b : ℝ) (m : ℕ) (W : Path) : ℝ≥0∞ := ∑' k, ENNReal.ofReal (term b m k W)

theorem term_nonneg {b : ℝ} (hb : 0 < b) (m k : ℕ) (W : Path) : 0 ≤ term b m k W := by
  have := osc_nonneg (scale ((1/2)^k) W)
  unfold term blockOsc; positivity

theorem series_int {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun W => (series b m W).toReal) wiener ∧ ∀ᵐ W ∂wiener, series b m W ≠ ∞ := by
  have hs (k : ℕ) : MeasurePreserving (scale ((1/2)^k)) wiener wiener := scale_law (by positivity)
  have hi (k : ℕ) : Integrable (term b m k) wiener :=
    (((hs k).integrable_comp_of_integrable (osc_pow_int (m+1))).const_mul _).mul_const _
  have hm (k : ℕ) := (hi k).aemeasurable.ennreal_ofReal
  have he (k : ℕ) : ∫ W, term b m k W ∂wiener =
      (b⁻¹)^m * (∫ W, osc W ^ (m+1) ∂wiener) * (1/2)^k := by
    unfold term blockOsc
    rw [integral_mul_const, integral_const_mul]
    congr 2
    have h := integral_map (μ := wiener) (hs k).measurable.aemeasurable
      (f := fun W => osc W ^ (m+1)) (by rw [(hs k).map_eq]; exact (osc_pow_int _).1)
    rw [(hs k).map_eq] at h
    exact h.symm
  have hsum : Summable fun k => ∫ W, term b m k W ∂wiener := by
    simp_rw [he]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).mul_left _
  have hfin : ∫⁻ W, series b m W ∂wiener < ∞ := by
    unfold series
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall (term_nonneg hb m _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (term_nonneg hb m k)) hsum]
    exact ENNReal.ofReal_lt_top
  have hmeas : AEMeasurable (series b m) wiener := AEMeasurable.tsum hm
  exact ⟨integrable_toReal_of_lintegral_ne_top hmeas hfin.ne,
    (ae_lt_top' hmeas hfin.ne).mono fun _ h => h.ne⟩

theorem term_le {b : ℝ} {m : ℕ} {W : Path} (h : series b m W ≠ ∞) (k : ℕ) :
    term b m k W ≤ (series b m W).toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal h]
  exact _root_.le_tsum (fun k => ENNReal.ofReal (term b m k W)) k

/-- If A O exceeds B then A O ≤ A O (A O / B)^m. -/
theorem young {A B O : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hO : 0 ≤ O) (m : ℕ) :
    A * O ≤ B + A * O * (A * O / B)^m := by
  rcases le_total (A*O) B with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h1 : 1 ≤ (A*O/B)^m := one_le_pow₀ ((one_le_div hB).mpr h)
    nlinarith [mul_nonneg hA hO]

/-- On the block [0, 2^k] the path is at most b 2^(k r) plus the k-th term. -/
theorem block_young {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 3/2 ≤ m * (r - 1/2)) (W : Path) (k : ℕ) :
    √(2^k) * blockOsc k W ≤ b * ((2:ℝ)^k)^r + term b m k W := by
  have hO : 0 ≤ blockOsc k W := osc_nonneg _
  have h2 : (0:ℝ) < 2^k := by positivity
  have h1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  refine (young (Real.sqrt_nonneg _) (B := b * ((2:ℝ)^k)^r) (by positivity) hO m).trans ?_
  gcongr
  have e : √(2^k) * blockOsc k W * (√(2^k) * blockOsc k W / (b * ((2:ℝ)^k)^r))^m =
      (b⁻¹)^m * blockOsc k W ^ (m+1) * (((2:ℝ)^k)^(1/2 - m*(r-1/2) : ℝ)) := by
    have e1 : √((2:ℝ)^k) * (√(2^k) / ((2:ℝ)^k)^r)^m = ((2:ℝ)^k)^(1/2 - m*(r-1/2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub h2, ← Real.rpow_natCast _ m, ← Real.rpow_mul h2.le,
        ← Real.rpow_add h2]
      congr 1; ring
    rw [← e1, div_pow, div_pow, mul_pow, mul_pow, inv_pow, pow_succ]
    field_simp
  rw [e, term]
  gcongr
  calc ((2:ℝ)^k)^(1/2 - m*(r-1/2) : ℝ) ≤ ((2:ℝ)^k)^(-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = (1/2)^k := by rw [Real.rpow_neg_one, one_div, inv_pow]

/-- For every power r > 1/2 and every a > 0 a two-sided Brownian path is at most a|u|^r plus an
integrable variable. -/
theorem power_bound (ha : 0 < a) (hr : 1/2 < r) : ∃ E : Pair → ℝ, Integrable E law ∧
    ∀ᵐ p ∂law, ∀ u, |W p u - W p 0| ≤ E p + a * |u|^r := by
  obtain ⟨m, hm⟩ := exists_nat_ge (3/2 / (r-1/2))
  have hm : 3/2 ≤ m * (r-1/2) := (div_le_iff₀ (by linarith)).mp hm
  set b := a / 2^r with hbdef
  have hb : 0 < b := by positivity
  have half {w : Path} (hw : series b m w ≠ ∞) {x : ℝ} (hx : 0 ≤ x) :
      |w x - w 0| ≤ (series b m w).toReal + b + a * x^r := by
    have key (k : ℕ) (h1 : x ≤ 2^k) := ((block_ge w k hx h1).trans (block_young hb hm w k)).trans
      (add_le_add le_rfl (term_le hw k))
    have hx0 : 0 ≤ a * x^r := by positivity
    rcases le_or_gt x 1 with h1 | h1
    · have h := key 0 (by simpa using h1)
      simp only [pow_zero, Real.one_rpow, mul_one] at h
      linarith
    · obtain ⟨k, h2, h3⟩ := exists_nat_pow_near h1.le (by norm_num : (1:ℝ) < 2)
      have h := key (k+1) h3.le
      have h4 : b * ((2:ℝ)^(k+1))^r ≤ a * x^r := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), hbdef]
        calc a / 2^r * (((2:ℝ)^k)^r * 2^r) = a * ((2:ℝ)^k)^r := by field_simp
          _ ≤ _ := by gcongr
      linarith
  refine ⟨fun p => ((series b m p.1).toReal + b) + ((series b m p.2).toReal + b),
    (((series_int hb m).1.add (integrable_const b)).comp_fst wiener).add
      (((series_int hb m).1.add (integrable_const b)).comp_snd wiener), ?_⟩
  filter_upwards [(measurePreserving_fst (μ := wiener) (ν := wiener)).quasiMeasurePreserving.ae
      (series_int hb m).2,
    (measurePreserving_snd (μ := wiener) (ν := wiener)).quasiMeasurePreserving.ae
      (series_int hb m).2] with p h1 h2 u
  have h3 : 0 ≤ (series b m p.1).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (series b m p.2).toReal := ENNReal.toReal_nonneg
  unfold W
  rcases le_total 0 u with h | h
  · have := half h1 h
    simp only [max_eq_left h, max_eq_right (neg_nonpos.mpr h), neg_zero, max_self, add_sub_add_right_eq_sub,
      abs_of_nonneg h]
    linarith
  · have := half h2 (neg_nonneg.mpr h)
    simp only [max_eq_right h, max_eq_left (neg_nonneg.mpr h), neg_zero, max_self, add_sub_add_left_eq_sub,
      abs_of_nonpos h]
    linarith

end OracleCount.HistogramAIC.Linear
