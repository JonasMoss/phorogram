module

public import LineSlope.Energy
public import LineSlope.Grid
public import SlopeRule.DataCap

/-! # A bound on the bins from the data, on the line

`lineWidth a X s` is computed from the sample X and any slope s. The score adds the squared distance
of s to a pilot slope, an unbiased estimate of the energy between two bandwidths, and n^{-1/6}.
`line_cap_sample` compares every minimizer with the oracle on one sample. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineSlope
open GeneralPilot SharpRisk LineRisk FrequencyRule
variable {f s : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {w τ b : ℝ}

/-! ### The rule -/

/-- The bandwidth n^{-1/6} of the pilot slope. -/
def pilotWidth (n : ℕ) : ℝ := 1 / √(cbrt n)

/-- The bandwidth n^{-1/3}. Errors of the slope below this scale do not matter. -/
def fineWidth (n : ℕ) : ℝ := 1 / cbrt n

/-- The estimated error of the slope s at the scale n^{-1/3}. -/
def lineScore {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ :=
  (∫ x, (s x - gaussSlope (pilotWidth n) X x) ^ 2) +
    max (lineEnergy (pilotWidth n) (fineWidth n) X) 0 + 1 / √(cbrt n)

/-- The largest j with 2^j ≤ score^{-1/8}, or 0. -/
def lineLevel {n : ℕ} (X : Fin n → ℝ) (s : ℝ → ℝ) : ℕ :=
  Nat.log 2 ⌊lineScore X s ^ (-(1/8):ℝ)⌋₊

/-- The bound on the length of the bins, with a constant factor a ≥ 1. -/
def lineWidth {n : ℕ} (a : ℝ) (X : Fin n → ℝ) (s : ℝ → ℝ) : ℝ :=
  a * 2 ^ lineLevel X s * (1 / cbrt n)

theorem lineScore_ge (X : Fin n → ℝ) (s : ℝ → ℝ) : 1 / √(cbrt n) ≤ lineScore X s := by
  have h1 : 0 ≤ ∫ x, (s x - gaussSlope (pilotWidth n) X x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have := le_max_right (lineEnergy (pilotWidth n) (fineWidth n) X) 0
  unfold lineScore; linarith

theorem lineScore_pos (hn : 1 ≤ n) (X : Fin n → ℝ) (s : ℝ → ℝ) : 0 < lineScore X s := by
  have := cbrt_ge_one hn
  exact lt_of_lt_of_le (by positivity) (lineScore_ge X s)

private theorem rpow_eighth {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b ≤ a ^ (-(1/8):ℝ) ↔ b ^ 8 * a ≤ 1 := by
  have h1 : 0 < a ^ (-(1/8):ℝ) := Real.rpow_pos_of_pos ha _
  have h2 : (a ^ (-(1/8):ℝ)) ^ 8 = a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_neg_one]; norm_num
  rw [← pow_le_pow_iff_left₀ hb.le h1.le (by norm_num : 8 ≠ 0), h2, ← one_div, le_div_iff₀ ha]

theorem lineLevel_spec (hn : 1 ≤ n) (X : Fin n → ℝ) (s : ℝ → ℝ) :
    lineLevel X s = 0 ∨ ((2:ℝ) ^ lineLevel X s) ^ 8 * lineScore X s ≤ 1 := by
  rcases Nat.eq_zero_or_pos (lineLevel X s) with h0 | h0
  · exact Or.inl h0
  refine Or.inr ((rpow_eighth (lineScore_pos hn X s) (by positivity)).mp ?_)
  have hk : ⌊lineScore X s ^ (-(1/8):ℝ)⌋₊ ≠ 0 := by
    intro h1; rw [lineLevel, h1] at h0; simp at h0
  have h2 : 2 ^ lineLevel X s ≤ ⌊lineScore X s ^ (-(1/8):ℝ)⌋₊ := Nat.pow_log_le_self 2 hk
  calc (2:ℝ) ^ lineLevel X s ≤ ⌊lineScore X s ^ (-(1/8):ℝ)⌋₊ := by exact_mod_cast h2
    _ ≤ _ := Nat.floor_le (Real.rpow_nonneg (lineScore_pos hn X s).le _)

theorem lineLevel_ge (hn : 1 ≤ n) {j : ℕ} (hj : ((2:ℝ) ^ j) ^ 8 * lineScore X s ≤ 1) :
    j ≤ lineLevel X s := by
  have h1 := (rpow_eighth (lineScore_pos hn X s) (by positivity)).mpr hj
  exact Nat.le_log_of_pow_le (by norm_num) (Nat.le_floor (by exact_mod_cast h1))

theorem lineLevel_root (hn : 1 ≤ n) (X : Fin n → ℝ) (s : ℝ → ℝ) :
    ((2:ℝ) ^ lineLevel X s) ^ 8 ≤ √(cbrt n) := by
  have hT := cbrt_ge_one hn
  rcases lineLevel_spec hn X s with h0 | h0
  · rw [h0]; simpa using Real.one_le_sqrt.mpr hT
  have hS : 0 < √(cbrt n) := by positivity
  have h1 := (mul_le_mul_of_nonneg_left (lineScore_ge X s)
    (by positivity : 0 ≤ ((2:ℝ) ^ lineLevel X s) ^ 8)).trans h0
  rwa [mul_one_div, div_le_one hS] at h1

/-! ### Errors of the slope below the scale b -/

theorem histogram_mem (X : Fin n → ℝ) (B : Bins) : MemLp (histogram X B) 2 volume := by
  have h (e : ℝ × ℝ) : MemLp ((Ico e.1 e.2).indicator fun _ => sampleHeight X e.1 e.2) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet _ (Or.inr (by simp))
  exact memLp_finsetSum B fun e _ => h e

theorem histogram_mul {v : ℝ → ℝ} (hv : MemLp v 2 volume) (X : Fin n → ℝ) (B : Bins) :
    ∫ x, histogram X B x * v x = ∑ e ∈ B, sampleHeight X e.1 e.2 * ∫ x in Ico e.1 e.2, v x := by
  have h (e : ℝ × ℝ) : MemLp ((Ico e.1 e.2).indicator fun _ => sampleHeight X e.1 e.2) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet _ (Or.inr (by simp))
  have hi (e : ℝ × ℝ) : Integrable fun x =>
      (Ico e.1 e.2).indicator (fun _ => sampleHeight X e.1 e.2) x * v x := (h e).integrable_mul hv
  simp only [histogram, Finset.sum_mul]
  rw [integral_finsetSum _ fun e _ => hi e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ico]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [indicator]; split <;> simp

/-- The part of the slope below the scale b, tested against the gap. -/
theorem fine_parts (h : LineH1 f) (hb : 0 < b) (hB : LineFit X B) (hC : LineFit X C) :
    (∫ x, lineGap X B x * (smoothed b (deriv f) x - deriv f x)) -
        ∫ x, lineGap X C x * (smoothed b (deriv f) x - deriv f x) ≤
      (√(lineLoss f X B) + √(lineLoss f X C)) * √(∫ x, (smoothed b f x - f x) ^ 2) := by
  have hf := (slopePair h).usq
  have hg := smoothed_lineH1 h hb
  have hl := (slopePair hg).usq
  have hr : MemLp (fun x => smoothed b f x - f x) 2 volume := hl.sub hf
  have hd := deriv_memLp h
  have hs := (smoothed_memLp hb (measurable_deriv f) hd).1
  have key {A : Bins} (hA : LineFit X A) :
      ∫ x, lineGap X A x * (smoothed b (deriv f) x - deriv f x) =
        (∫ x, (histogram X A x - f x) * (smoothed b f x - f x)) +
          ((∫ x, f x * (smoothed b f x - f x)) -
            ((∑ i, smoothed b f (X i)) / n - (∑ i, f (X i)) / n)) := by
    have hG := lineGap_memLp hA
    have hH := histogram_mem X A
    have k1 := gap_parts hg hA
    have k2 := gap_parts h hA
    rw [smoothed_deriv h hb, ← histogram_mul hl] at k1
    rw [← histogram_mul hf] at k2
    have i1 : Integrable fun x => lineGap X A x * smoothed b (deriv f) x := hG.integrable_mul hs
    have i2 : Integrable fun x => lineGap X A x * deriv f x := hG.integrable_mul hd
    have i3 : Integrable fun x => histogram X A x * smoothed b f x := hH.integrable_mul hl
    have i4 : Integrable fun x => histogram X A x * f x := hH.integrable_mul hf
    have i5 : Integrable fun x => (histogram X A x - f x) * (smoothed b f x - f x) :=
      (hH.sub hf).integrable_mul hr
    have i6 : Integrable fun x => f x * (smoothed b f x - f x) := hf.integrable_mul hr
    have e1 : ∫ x, lineGap X A x * (smoothed b (deriv f) x - deriv f x) =
        (∫ x, lineGap X A x * smoothed b (deriv f) x) - ∫ x, lineGap X A x * deriv f x := by
      rw [← integral_sub i1 i2]; exact integral_congr_ae (ae_of_all _ fun x => mul_sub _ _ _)
    have e2 : (∫ x, histogram X A x * smoothed b f x) - ∫ x, histogram X A x * f x =
        (∫ x, (histogram X A x - f x) * (smoothed b f x - f x)) +
          ∫ x, f x * (smoothed b f x - f x) := by
      rw [← integral_sub i3 i4, ← integral_add i5 i6]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    rw [e1, k1, k2]; linarith
  have cs {A : Bins} : |∫ x, (histogram X A x - f x) * (smoothed b f x - f x)| ≤
      √(lineLoss f X A) * √(∫ x, (smoothed b f x - f x) ^ 2) :=
    cauchy_line ((histogram_mem X A).sub hf) hr
  rw [key hB, key hC]
  linarith [(abs_le.mp (cs (A := B))).2, (abs_le.mp (cs (A := C))).1]

/-- **Comparison on one sample.** The error of the slope counts only above the scale b. -/
theorem line_compare_low (h : LineH1 f) (hs : MemLp s 2 volume) {S κ : ℝ} {D : ℝ → ℝ}
    (hD : ErrBound f X w S D) (hw : 0 ≤ w) (hB : LineShort X w B) (hC : LineShort X w C)
    (hBC : lineCrit X s B ≤ lineCrit X s C + τ) (hb : 0 < b) (hκ : 0 < κ) :
    (1 - κ) * lineLoss f X B ≤ (1 + κ) * lineLoss f X C +
      2 / κ * (∫ x, (smoothed b f x - f x) ^ 2) + (τ +
      4 * (√(8 * w * S + 8 * w ^ 4 * ∫ x, deriv f x ^ 2) *
        √(∫ x, (s x - smoothed b (deriv f) x) ^ 2))) := by
  have hd := deriv_memLp h
  have hl := (smoothed_memLp hb (measurable_deriv f) hd).1
  set r := ∫ x, (smoothed b f x - f x) ^ 2
  have hr : 0 ≤ r := integral_nonneg fun _ => sq_nonneg _
  have e {A : Bins} (hA : LineFit X A) : lineCrit X (deriv f) A = lineCrit X s A +
      2 * (∫ x, lineGap X A x * (s x - smoothed b (deriv f) x)) +
      2 * ∫ x, lineGap X A x * (smoothed b (deriv f) x - deriv f x) := by
    have hg := lineGap_memLp hA
    have i1 : Integrable fun x => lineGap X A x * s x := hg.integrable_mul hs
    have i2 : Integrable fun x => lineGap X A x * deriv f x := hg.integrable_mul hd
    have i3 : Integrable fun x => lineGap X A x * smoothed b (deriv f) x := hg.integrable_mul hl
    have k1 : ∫ x, lineGap X A x * (s x - smoothed b (deriv f) x) =
        (∫ x, lineGap X A x * s x) - ∫ x, lineGap X A x * smoothed b (deriv f) x := by
      rw [← integral_sub i1 i3]; exact integral_congr_ae (ae_of_all _ fun x => mul_sub _ _ _)
    have k2 : ∫ x, lineGap X A x * (smoothed b (deriv f) x - deriv f x) =
        (∫ x, lineGap X A x * smoothed b (deriv f) x) - ∫ x, lineGap X A x * deriv f x := by
      rw [← integral_sub i3 i2]; exact integral_congr_ae (ae_of_all _ fun x => mul_sub _ _ _)
    rw [k1, k2, lineCrit, lineCrit]; ring
  have cs {A : Bins} (hA : LineShort X w A) :
      |∫ x, lineGap X A x * (s x - smoothed b (deriv f) x)| ≤
        √(8 * w * S + 8 * w ^ 4 * ∫ x, deriv f x ^ 2) *
          √(∫ x, (s x - smoothed b (deriv f) x) ^ 2) :=
    (cauchy_line (lineGap_memLp hA.1) (hs.sub hl)).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (gap_norm h hw hD hA)) (Real.sqrt_nonneg _))
  have hy (A : Bins) : 2 * (√(lineLoss f X A) * √r) ≤ κ * lineLoss f X A + 1 / κ * r := by
    have h1 : 0 ≤ 1 / κ * (κ * √(lineLoss f X A) - √r) ^ 2 := by positivity
    have h2 : 1 / κ * (κ * √(lineLoss f X A) - √r) ^ 2 =
        κ * √(lineLoss f X A) ^ 2 + 1 / κ * √r ^ 2 - 2 * (√(lineLoss f X A) * √r) := by
      field_simp; ring
    rw [h2, Real.sq_sqrt (lineLoss_nonneg _ _ _), Real.sq_sqrt hr] at h1
    linarith
  have k1 := (abs_le.mp (cs hB)).2
  have k2 := (abs_le.mp (cs hC)).1
  have k3 := fine_parts h hb hB.1 hC.1
  have k5 := lineLoss_slope h hB.1
  have k6 := lineLoss_slope h hC.1
  rw [e hB.1] at k5
  rw [e hC.1] at k6
  have k7 : 2 / κ * r = 2 * (1 / κ * r) := by ring
  rw [k7]
  linarith [hy B, hy C]

/-! ### Distances in L² -/

theorem dist_three {a b c d : ℝ → ℝ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    (hc : MemLp c 2 volume) (hd : MemLp d 2 volume) : ∫ x, (a x - d x) ^ 2 ≤
      3 * ((∫ x, (a x - b x) ^ 2) + (∫ x, (b x - c x) ^ 2) + ∫ x, (c x - d x) ^ 2) := by
  have i1 : Integrable fun x => (a x - b x) ^ 2 := (ha.sub hb).integrable_sq
  have i2 : Integrable fun x => (b x - c x) ^ 2 := (hb.sub hc).integrable_sq
  have i3 : Integrable fun x => (c x - d x) ^ 2 := (hc.sub hd).integrable_sq
  rw [← integral_add₃ i1 i2 i3, ← integral_const_mul]
  refine integral_mono (ha.sub hd).integrable_sq (((i1.add i2).add i3).const_mul 3) fun x => ?_
  dsimp only
  nlinarith [sq_nonneg (a x - b x - (b x - c x)), sq_nonneg (b x - c x - (c x - d x)),
    sq_nonneg (a x - b x - (c x - d x))]

theorem dist_comm (a b : ℝ → ℝ) : ∫ x, (a x - b x) ^ 2 = ∫ x, (b x - a x) ^ 2 :=
  integral_congr_ae (ae_of_all _ fun _ => sub_sq_comm _ _)

/-! ### One sample -/

/-- The bound for (1 - κ) n^{2/3} times the loss. The random terms are the loss `o` of the oracle,
the squared loss `y` of equal bins, the count errors `v'` at high levels and `v` at all levels, the
error `e` of the slope, the noise `N` of the pilot and the squared error `d` of the energy. -/
def lineEnv (a T κ δ ε c J R r ω t o y v' v e N d : ℝ) : ℝ :=
  (1 + κ) * (T ^ 2 * o + 4 * v' + κ * y + (3 * (e + N + R) + ω + (2 + d) / √T) * c / κ) +
    2 / κ * (T ^ 2 * r) + T ^ 2 * t + 16 * δ * (a * v + a ^ 4 * J) +
    2 / δ * (3 * (ε * (3 + d) + (1 + 1 / ε) * (3 * (e + N + R) + ω) + (1 + √T) * N))

private theorem young4 {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 < θ) :
    4 * (√a * √b) ≤ 2 * θ * a + 2 / θ * b := by
  have h1 : 0 ≤ 2 / θ * (θ * √a - √b) ^ 2 := by positivity
  have h2 : 2 / θ * (θ * √a - √b) ^ 2 = 2 * θ * √a ^ 2 - 4 * (√a * √b) + 2 / θ * √b ^ 2 := by
    field_simp; ring
  rw [h2, Real.sq_sqrt ha, Real.sq_sqrt hb] at h1
  linarith

/-- **The comparison on one sample**, with the bound from the data. -/
theorem line_cap_sample {a : ℝ} (ha : 1 ≤ a) (h : LineH1 f) (hn : 2 ≤ n) (hs : MemLp s 2 volume)
    {S κ δ ε e v v' : ℝ} {D : ℝ → ℝ} (hS : 0 ≤ S) (hD : ErrBound f X (lineWidth a X s) S D)
    (hκ : 0 < κ) (hδ : 0 < δ) (hε : 0 < ε) (he : ∫ x, (s x - deriv f x) ^ 2 ≤ e) {T₀ : ℕ}
    (hv : cbrt n ^ 3 * (S / 2 ^ lineLevel X s) ≤ v) (hv0 : 0 ≤ v')
    (hv' : T₀ ≤ lineLevel X s → cbrt n ^ 3 * (S / 2 ^ lineLevel X s) ≤ v')
    (hB : LineSlopeRat X (lineWidth a X s) s τ B) :
    (1 - κ) * (cbrt n ^ 2 * lineLoss f X B) ≤
      lineEnv a (cbrt n) κ δ ε ((2 ^ T₀) ^ 8) (∫ x, deriv f x ^ 2)
        (∫ x, (smoothed (pilotWidth n) (deriv f) x - deriv f x) ^ 2)
        (∫ x, (smoothed (fineWidth n) f x - f x) ^ 2)
        (bandEnergy (pilotWidth n) (fineWidth n) f) τ (lineOracle f X)
        (cbrt n ^ 4 * lineLoss f X (cellBins (gridWidth n : ℝ) X) ^ 2) v' v e
        (∫ x, (gaussSlope (pilotWidth n) X x - smoothed (pilotWidth n) (deriv f) x) ^ 2)
        (cbrt n * (lineEnergy (pilotWidth n) (fineWidth n) X -
          bandEnergy (pilotWidth n) (fineWidth n) f) ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  have hT1 := cbrt_ge_one hn1
  have hgw := (gridWidth_spec hn1)
  have hp : 0 < pilotWidth n := by unfold pilotWidth; positivity
  have hh : 0 < fineWidth n := by unfold fineWidth; positivity
  have hsp := lineLevel_spec hn1 X s
  have hge := fun hj => lineLevel_ge (X := X) (s := s) hn1 (j := T₀) hj
  have hA1 := lineScore_ge X s
  have hA0 := lineScore_pos hn1 X s
  have eA : lineScore X s = (∫ x, (s x - gaussSlope (pilotWidth n) X x) ^ 2) +
    max (lineEnergy (pilotWidth n) (fineWidth n) X) 0 + 1 / √(cbrt n) := rfl
  have ew : lineWidth a X s = a * 2 ^ lineLevel X s / cbrt n := by rw [lineWidth, mul_one_div]
  rw [ew] at hD hB
  set T := cbrt n
  have hT : 0 < T := by linarith
  set p := pilotWidth n
  set η := fineWidth n
  set A := lineScore X s
  set b := (2:ℝ) ^ lineLevel X s with hb
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  set w := a * b / T with hw
  have hw0 : 0 < w := by positivity
  set J := ∫ x, deriv f x ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hd := deriv_memLp h
  have m1 := gaussSlope_memLp hp X
  have m2 := (smoothed_memLp hp (measurable_deriv f) hd).1
  have m3 := (smoothed_memLp hh (measurable_deriv f) hd).1
  set R := ∫ x, (smoothed p (deriv f) x - deriv f x) ^ 2
  have hR : 0 ≤ R := integral_nonneg fun _ => sq_nonneg _
  set r := ∫ x, (smoothed η f x - f x) ^ 2
  have hr : 0 ≤ r := integral_nonneg fun _ => sq_nonneg _
  set N := ∫ x, (gaussSlope p X x - smoothed p (deriv f) x) ^ 2
  have hN : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  set ω := bandEnergy p η f with hω
  have hω0 : 0 ≤ ω := bandEnergy_nonneg _ _ _
  set q := lineEnergy p η X
  set Δ := |q - ω| with hΔ
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  have hS0 : 0 < √T := by positivity
  have hSS : √T ^ 2 = T := Real.sq_sqrt hT.le
  set D₀ := ∫ x, (s x - gaussSlope p X x) ^ 2
  have hD0 : 0 ≤ D₀ := integral_nonneg fun _ => sq_nonneg _
  have d1 : D₀ ≤ 3 * (e + N + R) := by
    have h1 := dist_three hs hd m2 m1
    rw [dist_comm (deriv f), dist_comm (smoothed p (deriv f)) (gaussSlope p X)] at h1
    linarith
  set E := ∫ x, (s x - smoothed η (deriv f) x) ^ 2
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have d2 : E ≤ 3 * (D₀ + N + ω) := dist_three hs m1 m2 m3
  -- The error of the energy.
  set d := T * (q - ω) ^ 2 with hddef
  have hd0 : 0 ≤ d := by positivity
  have s1 : √T * Δ ≤ 1 + d := by
    have : d = (√T * Δ) ^ 2 := by rw [mul_pow, hSS, hΔ, sq_abs]
    rw [this]; nlinarith [sq_nonneg (√T * Δ - 1)]
  have s2 : Δ ≤ (1 + d) / √T := by rw [le_div_iff₀ hS0]; linarith
  have hq0 := le_max_right q 0
  have hrt : 0 < 1 / √T := by positivity
  have s3 : ω ≤ A + Δ := by
    have h1 := neg_abs_le (q - ω)
    have h2 := le_max_left q 0
    rw [eA]; linarith
  have s4 : A ≤ 3 * (e + N + R) + ω + (2 + d) / √T := by
    have h1 := le_abs_self (q - ω)
    have h2 : max q 0 ≤ ω + Δ := max_le (by linarith) (by positivity)
    have h3 : (2 + d) / √T = (1 + d) / √T + 1 / √T := by ring
    rw [eA, h3]; linarith
  have hbA : b = 1 ∨ b ^ 8 * A ≤ 1 := by
    rcases hsp with h0 | h0
    · left; rw [hb, h0, pow_zero]
    · exact Or.inr h0
  have c1 := SlopeRule.cap_seen (κ := ε) (Δ := 0) hbA hS0 hA1 hε le_rfl hD0 (by rw [eA]; linarith)
  have c2 := SlopeRule.cap_seen (κ := ε) hbA hS0 hA1 hε hΔ0 hω0 s3
  have c3 := SlopeRule.cap_noise hb1 hbA hS0 hA1 hN
  have g3 : b ^ 4 * E ≤ 3 * (ε * (3 + d) + (1 + 1 / ε) * (3 * (e + N + R) + ω) +
      (1 + √T) * N) := by
    have h1 := mul_le_mul_of_nonneg_left d2 (by positivity : 0 ≤ b ^ 4)
    have h2 := mul_le_mul_of_nonneg_left s1 hε.le
    have h3 := mul_le_mul_of_nonneg_left d1 (by positivity : 0 ≤ 1 + 1 / ε)
    rw [mul_zero, add_zero] at c1
    calc _ ≤ 3 * (b ^ 4 * D₀ + b ^ 4 * N + b ^ 4 * ω) := by linarith
      _ ≤ _ := by linarith
  set A' := 3 * (e + N + R) + ω + (2 + d) / √T
  have hA' : 0 ≤ A' := hA0.le.trans s4
  set y := T ^ 4 * lineLoss f X (cellBins (gridWidth n : ℝ) X) ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have ho := lineOracle_nonneg f X
  -- The competitor.
  have comp (ζ : ℝ) (hζ : 0 < ζ) : ∃ C, LineShort X w C ∧ RatKnots C ∧ T ^ 2 * lineLoss f X C ≤
      T ^ 2 * lineOracle f X + 4 * v' + κ * y + A' * (2 ^ T₀) ^ 8 / κ + ζ := by
    by_cases hj : ((2:ℝ) ^ T₀) ^ 8 * A ≤ 1
    · have hvv := hv' (hge hj)
      have : Nonempty {C : Bins // LineFit X C} := ⟨⟨B, hB.1.1⟩⟩
      have hζ' : 0 < ζ / (2 * T ^ 2) := by positivity
      obtain ⟨⟨Q, hQ⟩, hQl⟩ := exists_lt_of_ciInf_lt (show lineOracle f X <
        lineOracle f X + ζ / (2 * T ^ 2) by linarith)
      obtain ⟨Q', hQ', hlt⟩ := hQ.exists_rational h.density.integrable h.density.sq hζ'
      refine ⟨_, refine_short hw0 hQ', refine_rat (ratBins_knots Q'), ?_⟩
      have h2 := refine_loss h hw0 hD hQ'
      have h3 : lineLoss f X (refine w (ratBins Q')) ≤
          lineOracle f X + ζ / T ^ 2 + 4 / w * S := by
        have : ζ / T ^ 2 = ζ / (2 * T ^ 2) + ζ / (2 * T ^ 2) := by field_simp; ring
        dsimp only at hQl
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ T ^ 2)
      have e4 : T ^ 2 * (lineOracle f X + ζ / T ^ 2 + 4 / w * S) =
          T ^ 2 * lineOracle f X + ζ + 4 * (T ^ 3 * (S / b)) / a := by
        rw [hw]; field_simp
      have h5 : 4 * (T ^ 3 * (S / b)) / a ≤ 4 * v' :=
        (div_le_self (by positivity) ha).trans (by linarith)
      have h6 : 0 ≤ A' * (2 ^ T₀) ^ 8 / κ := by positivity
      have h7 : 0 ≤ κ * y := by positivity
      rw [e4] at h4
      linarith
    · refine ⟨_, cellBins_short hgw.1 (hgw.2.1.trans ?_) X, cellBins_rat _ X, ?_⟩
      · rw [hw]; gcongr; exact one_le_mul_of_one_le_of_one_le ha hb1
      · have h1 : 1 / κ ≤ A' * (2 ^ T₀) ^ 8 / κ := by
          gcongr
          refine (not_le.mp hj).le.trans ?_
          rw [mul_comm]
          gcongr
        set l := lineLoss f X (cellBins (gridWidth n : ℝ) X)
        have h3 : T ^ 2 * l ≤ κ * (T ^ 4 * l ^ 2) + 1 / κ := by
          have k1 : 0 ≤ 1 / κ * (κ * (T ^ 2 * l) - 1) ^ 2 := by positivity
          have k2 : 1 / κ * (κ * (T ^ 2 * l) - 1) ^ 2 =
              κ * (T ^ 4 * l ^ 2) + 1 / κ - 2 * (T ^ 2 * l) := by field_simp; ring
          have k3 : 0 ≤ T ^ 2 * l := mul_nonneg (by positivity) (lineLoss_nonneg _ _ _)
          linarith
        have h4 : 0 ≤ T ^ 2 * lineOracle f X := by positivity
        linarith
  -- The slope terms.
  have hθ : 0 < δ * T ^ 2 / b ^ 4 := by positivity
  have hY := young4 (a := 8 * w * S + 8 * w ^ 4 * J) (by positivity) hE hθ
  have g5 : T ^ 2 * (4 * (√(8 * w * S + 8 * w ^ 4 * J) * √E)) ≤
      16 * δ * (a * v + a ^ 4 * J) + 2 / δ * (3 * (ε * (3 + d) +
        (1 + 1 / ε) * (3 * (e + N + R) + ω) + (1 + √T) * N)) := by
    have h1 := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ T ^ 2)
    have e1 : T ^ 2 * (2 * (δ * T ^ 2 / b ^ 4) * (8 * w * S + 8 * w ^ 4 * J) +
        2 / (δ * T ^ 2 / b ^ 4) * E) =
        16 * δ * (a * (T ^ 3 * (S / b) / b ^ 2) + a ^ 4 * J) + 2 / δ * (b ^ 4 * E) := by
      rw [hw]; field_simp; ring
    rw [e1] at h1
    have h2 : T ^ 3 * (S / b) / b ^ 2 ≤ v :=
      (div_le_self (by positivity) (one_le_pow₀ hb1)).trans hv
    have h3 := mul_le_mul_of_nonneg_left g3 (by positivity : 0 ≤ 2 / δ)
    have h4 : 16 * δ * (a * (T ^ 3 * (S / b) / b ^ 2) + a ^ 4 * J) ≤
        16 * δ * (a * v + a ^ 4 * J) := by gcongr
    linarith
  refine le_of_forall_pos_le_add fun ζ hζ => ?_
  obtain ⟨C, hC, hCr, hCl⟩ := comp (ζ / (1 + κ)) (by positivity)
  have k := line_compare_low h hs hD hw0.le hB.1 hC (hB.2 C hC hCr) hh hκ
  have k1 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ T ^ 2)
  have k2 := mul_le_mul_of_nonneg_left hCl (by positivity : 0 ≤ 1 + κ)
  have e2 : (1 + κ) * (T ^ 2 * lineOracle f X + 4 * v' + κ * y + A' * (2 ^ T₀) ^ 8 / κ +
      ζ / (1 + κ)) = (1 + κ) * (T ^ 2 * lineOracle f X + 4 * v' + κ * y +
        A' * (2 ^ T₀) ^ 8 / κ) + ζ := by field_simp
  rw [e2] at k2
  have e3 : T ^ 2 * (2 / κ * r) = 2 / κ * (T ^ 2 * r) := by ring
  unfold lineEnv
  linarith

end OracleCount.LineSlope
