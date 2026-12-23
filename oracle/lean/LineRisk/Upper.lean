module

public import LineRisk.Middle
public import LineRisk.Tails

/-! # The upper bound for all fine knot sets at once

For a large L the chain uses the mesh in [-L,L] and bins of length about w = A n^{-1/3} outside. The
tail bins cost at most A² ∫ f'² + P/A over the tail, up to constants, which is small for large L. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f φ γ : ℝ → ℝ} {o W : ℝ}

/-- The middle chain with the limit of its mean. -/
theorem middle_limit (h : LineH1 f) (hD : Dens φ γ) (hW : 0 < W)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = W*f (o+W*y)) {d : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ,
      Integrable U (sampleLaw n (tailLaw f)) ∧
      W * ((n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw f)) ≤
        sharpC * (∫ x in (1/4:ℝ)..3/4, (φ x * |γ x|)^(2/3:ℝ)) + δ ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ (S : Set ℝ) (ρ : ℝ → ℝ), Down S ρ (d n) o W →
        ρ (o+W*((midL (blocks q n):ℝ)/blocks q n)) ≤ ρ (o+W*((midR (blocks q n):ℝ)/blocks q n)) ∧
        ∃ C, Patch (· ∈ S) (ρ (o+W*((midL (blocks q n):ℝ)/blocks q n)))
          (ρ (o+W*((midR (blocks q n):ℝ)/blocks q n))) C ∧ lossOf f X C ≤ U X := by
  obtain ⟨A, -, hA⟩ := middle_upper
  set ℓ := sharpC * ∫ x in (1/4:ℝ)..3/4, (φ x * |γ x|)^(2/3:ℝ)
  obtain ⟨q, h1, hq⟩ := (((mid_mesh_limit hD).eventually_lt_const
    (show ℓ < ℓ + δ/3 by linarith)).and (eventually_gt_atTop 0)).exists
  refine ⟨q, hq, ?_⟩
  have hc : Tendsto (fun ε : ℝ => (1+3*ε)*(ℓ+δ/3)) (𝓝[>] 0) (𝓝 (ℓ+δ/3)) := by
    have : Tendsto (fun ε : ℝ => (1+3*ε)*(ℓ+δ/3)) (𝓝 0) (𝓝 ((1+3*0)*(ℓ+δ/3))) :=
      Continuous.tendsto (by fun_prop) 0
    simpa using this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, he, hε1, hε⟩ := ((hc.eventually_lt_const
    (show ℓ + δ/3 < ℓ + 2*δ/3 by linarith)).and
    ((eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/3))).and self_mem_nhdsWithin)).exists
  have hε0 : 0 < ε := hε
  have hm : 0 < q*q := Nat.mul_pos hq hq
  have hdW : Tendsto (fun n : ℕ => d n/W * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
    have := hd.div_const W
    rw [zero_div] at this
    exact this.congr fun n => by ring
  have h0' (n : ℕ) : 0 ≤ d n/W := div_nonneg (h0 n) hW.le
  have hle : ∀ᶠ n : ℕ in atTop, d n/W ≤ d n/W * (n:ℝ)^(1/3:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_right (h0' n)
      (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  have hfine : ∀ᶠ n : ℕ in atTop, d n/W * ((blocks q n:ℝ)*((q*q:ℕ):ℝ)) ≤ ε := by
    have h := (hdW.mul (blocks_ratio q)).mul_const ((q*q:ℕ):ℝ)
    rw [zero_mul, zero_mul] at h
    filter_upwards [h.eventually_lt_const hε0, eventually_gt_atTop 0] with n h1 hn
    have ht : (n:ℝ)^(1/3:ℝ) ≠ 0 := by
      have : (0:ℝ) < n := by exact_mod_cast hn
      positivity
    refine (le_of_eq ?_).trans h1.le
    field_simp
  set Q := 2 + ∫ x in (0:ℝ)..1, γ x ^ 2
  have hQ : 0 ≤ Q := by
    have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one (α := ℝ))
      fun x => sq_nonneg (γ x)
    positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, Q * (d n/W) ≤ 1/2 := by
    have h := hdW.const_mul Q
    rw [mul_zero] at h
    filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num), hle] with n h1 h2
    exact (mul_le_mul_of_nonneg_left h2 hQ).trans h1.le
  have h8 : ∀ᶠ n : ℕ in atTop, d n/W ≤ 1/8 := by
    filter_upwards [hdW.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num), hle] with n h1 h2
    exact h2.trans h1.le
  filter_upwards [(midSum_tendsto hD hq hq).eventually_lt_const h1, eventually_ge_atTop 2, hfine,
    hsmall, h8, (blocks_atTop hq).eventually_ge_atTop 4, (knots_err hdW q (q*q) hq ε A Q
      (∫ x in (-1:ℝ)..1, γ x ^ 2)).eventually_lt_const (show 0 < δ/3 by linarith)]
    with n h2 hn h3 h3' h8 hN4 h4
  have hn0 : 0 < n := by omega
  have hN := blocks_pos hq hn0
  have hNm : (0:ℝ) < (blocks q n:ℝ)*((q*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hN hm
  obtain ⟨U, hUi, hUe, hU⟩ := hA h hD hW hφ n (blocks q n) (q*q) (d n) ε hn hN4 hm (h0 n) h8 h3'
    hε0 hε1 (by rw [mul_one_div, le_div_iff₀ hNm]; exact h3)
  refine ⟨U, hUi, ?_, hU⟩
  have ht : (0:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by positivity
  have h5 := div_le_div_of_nonneg_right hUe ht
  rw [scaled_eq hn0, ← mul_div_assoc]
  rw [add_div, mul_div_assoc (1+3*ε)] at h5
  have h6 : (1+3*ε) * ((∑ J ∈ mid (blocks q n),
      ∫ X, blockOpt φ X (blocks q n) (q*q) J ∂iidLaw (densLaw φ) n) / (n:ℝ)^(1/3:ℝ)) ≤
      (1+3*ε)*(ℓ+δ/3) := mul_le_mul_of_nonneg_left h2.le (by linarith)
  linarith

/-- The integrand of the limit is integrable. -/
theorem risk_integrable (h : LineH1 f) : Integrable fun x => (f x * |deriv f x|)^(2/3:ℝ) := by
  have hm : Measurable fun x => (f x * |deriv f x|)^(2/3:ℝ) :=
    ((lineH1_cont h).measurable.mul
      (continuous_abs.measurable.comp (measurable_deriv f))).pow_const _
  refine (h.density.integrable.add h.deriv_sq).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 := rpow_young (h.density.nonneg x) (abs_nonneg (deriv f x))
  rw [sq_abs] at h1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (h.density.nonneg x) (abs_nonneg _)) _)]
  exact h1

theorem risk_nonneg (h : LineH1 f) (x : ℝ) : 0 ≤ (f x * |deriv f x|)^(2/3:ℝ) :=
  Real.rpow_nonneg (mul_nonneg (h.density.nonneg x) (abs_nonneg _)) _

/-- The tail bins cost little when L is large. -/
theorem exists_middle (h : LineH1 f) (A A' : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ 36*A^2*outside (fun x => deriv f x ^ 2) (L/2) +
      4*A'/A*outside f (L/2) < δ := by
  have h1 : Tendsto (fun L : ℝ => L/2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have h2 := (((outside_tendsto h.deriv_sq).comp h1).const_mul (36*A^2)).add
    (((outside_tendsto h.density.integrable).comp h1).const_mul (4*A'/A))
  rw [mul_zero, mul_zero, add_zero] at h2
  obtain ⟨L, h3, h4⟩ := ((h2.eventually_lt_const hδ).and (eventually_ge_atTop 1)).exists
  exact ⟨L, h4, h3⟩

/-- **Upper bound for all fine sets.** For each δ there is an integrable variable with scaled mean
at most the limit plus δ that bounds the best loss for every fine set S. -/
theorem line_upper (h : LineH1 f) {A : ℝ} (hA : 0 < A) {d K : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n)
    (hK : Tendsto K atTop atTop)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ, Integrable U (sampleLaw n (tailLaw f)) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw f) ≤ lineLimit f + δ ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ S : Set ℝ,
        LineFine S (d n) (K n) (A * (n:ℝ)^(-(1/3):ℝ)) → lineKnotLoss f X S ≤ U X := by
  obtain ⟨A', -, htail⟩ := tails_upper
  obtain ⟨L, hL1, hL⟩ := exists_middle h A A' (half_pos hδ)
  have hL0 : 0 < L := by linarith
  have hW : 0 < 4*L := by positivity
  obtain ⟨φ, γ, hD, hφ, hγ⟩ := exists_embed h (-(2*L)) hW
  have hconst := mid_const h hW hφ hγ
  rw [show -(2*L)+4*L*(1/4) = -L by ring, show -(2*L)+4*L*(3/4) = L by ring] at hconst
  have hlim : sharpC * (∫ x in -L..L, (f x * |deriv f x|)^(2/3:ℝ)) ≤ lineLimit f :=
    mul_le_mul_of_nonneg_left (interval_le_integral (risk_integrable h) (risk_nonneg h)
      (by linarith)) sharpC_nonneg
  obtain ⟨q, hq, hmid⟩ := middle_limit h hD hW hφ h0 hd (show 0 < 4*L*(δ/2) by positivity)
  have hcb : Tendsto (fun n : ℕ => A * (n:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      tendsto_natCast_atTop_atTop).const_mul A
    rwa [mul_zero] at this
  have hs : ∀ᶠ n : ℕ in atTop, 3*(A * (n:ℝ)^(-(1/3):ℝ)) * ((∫ x, f x ^ 2) + 1) ≤ 1/4 := by
    have := (hcb.const_mul 3).mul_const ((∫ x, f x ^ 2) + 1)
    rw [mul_zero, zero_mul] at this
    exact (this.eventually_lt_const (by norm_num)).mono fun n h => h.le
  filter_upwards [hmid, hs, hcb.eventually_lt_const (show 0 < L/4 by positivity),
    hd.eventually_lt_const hA, hK.eventually_ge_atTop (2*L), eventually_ge_atTop 2,
    (blocks_atTop hq).eventually_ge_atTop 16] with n h1 h2 h3 h4 h5 hn hN
  obtain ⟨U, hUi, hUe, hU⟩ := h1
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set w := A * (n:ℝ)^(-(1/3):ℝ) with hwdef
  have hw : 0 < w := by positivity
  have hdw : d n ≤ w := by
    have ht : (0:ℝ) < (n:ℝ)^(1/3:ℝ) := by positivity
    rw [hwdef, Real.rpow_neg hn'.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h4.le
  set N := blocks q n
  have hN' : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : 1/(N:ℝ) ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) hN'
  have hN0 : 0 < N := by omega
  have hl := midL_mem hN0
  have hr := midR_mem hN0
  set cL := -(2*L)+4*L*((midL N:ℝ)/N)
  set cR := -(2*L)+4*L*((midR N:ℝ)/N)
  have hcL : cL ≤ -(L/2) - w := by
    have : (midL N:ℝ)/N ≤ 5/16 := by linarith [hl.2]
    have := mul_le_mul_of_nonneg_left this hW.le
    simp only [cL]; linarith
  have hcR : L/2 + w ≤ cR := by
    have : 11/16 ≤ (midR N:ℝ)/N := by linarith [hr.1]
    have := mul_le_mul_of_nonneg_left this hW.le
    simp only [cR]; linarith
  obtain ⟨T, hTi, hTe, hT⟩ := htail h n hn (L/2) w cL cR (by positivity) hw h2 hcR
    (by linarith)
  refine ⟨fun X => U X + T X, hUi.add hTi, ?_, ?_⟩
  · rw [integral_add hUi hTi, mul_add]
    have e1 : (n:ℝ)^(2/3:ℝ) * w^2 = A^2 := by
      rw [hwdef, mul_pow, ← Real.rpow_natCast ((n:ℝ)^(-(1/3):ℝ)), ← Real.rpow_mul hn'.le,
        mul_left_comm, ← Real.rpow_add hn']
      norm_num
    have e2 : (n:ℝ)^(2/3:ℝ) / (n*w) = 1/A := by
      have h6 : (n:ℝ) * (n:ℝ)^(-(1/3):ℝ) = (n:ℝ)^(2/3:ℝ) := by
        nth_rw 1 [← Real.rpow_one (n:ℝ)]
        rw [← Real.rpow_add hn']; norm_num
      rw [hwdef, mul_left_comm, h6]
      have : (n:ℝ)^(2/3:ℝ) ≠ 0 := by positivity
      field_simp
    have h6 := mul_le_mul_of_nonneg_left hTe (show 0 ≤ (n:ℝ)^(2/3:ℝ) by positivity)
    have h7 : (n:ℝ)^(2/3:ℝ) * (36*w^2*outside (fun x => deriv f x ^ 2) (L/2) +
        4*A'*outside f (L/2)/(n*w)) = 36*A^2*outside (fun x => deriv f x ^ 2) (L/2) +
        4*A'/A*outside f (L/2) := by
      calc _ = 36*((n:ℝ)^(2/3:ℝ) * w^2)*outside (fun x => deriv f x ^ 2) (L/2) +
            4*A'*((n:ℝ)^(2/3:ℝ) / (n*w))*outside f (L/2) := by ring
        _ = _ := by rw [e1, e2]; ring
    rw [h7] at h6
    rw [hconst] at hUe
    have h8 : 4*L*((n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw f)) ≤
        4*L*(sharpC * (∫ x in -L..L, (f x * |deriv f x|)^(2/3:ℝ)) + δ/2) :=
      hUe.trans_eq (by ring)
    have h9 := le_of_mul_le_mul_left h8 hW
    linarith
  · filter_upwards [hU, hT] with X hX hX' S hS
    obtain ⟨ρ, hρ⟩ := exists_down hS hdw
    have hdown : Down S ρ (d n) (-(2*L)) (4*L) := fun y hy => by
      obtain ⟨a1, a2, -, a3⟩ := hρ (-(2*L)+4*L*y)
      have b1 := mul_le_mul_of_nonneg_left hy.1 hW.le
      have b2 := mul_le_mul_of_nonneg_left hy.2 hW.le
      exact ⟨a1, a2, a3 (by linarith) (by linarith)⟩
    obtain ⟨c1, C, hC, hl⟩ := hX S ρ hdown
    have hT := hX' ρ fun z => ⟨(hρ z).2.1, (hρ z).2.2.1⟩
    have hnat : Tendsto (fun i : ℕ => 2*(i:ℝ)*w) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const hw
    have hnat' : Tendsto (fun i : ℕ => -(2*(i:ℝ)*w)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hnat
    -- a bound for the left chain; the right chain has the rest
    have hbdd : BddAbove (range fun M => ∑ i ∈ Finset.range M,
        binLossOf f X (ρ (cL-2*(i+1:ℕ)*w)) (ρ (cL-2*(i:ℕ)*w))) :=
      ⟨T X, by rintro _ ⟨M, rfl⟩; simpa using hT M 0⟩
    set TL := ⨆ M, ∑ i ∈ Finset.range M, binLossOf f X (ρ (cL-2*(i+1:ℕ)*w)) (ρ (cL-2*(i:ℕ)*w))
    have hTR (M' : ℕ) : ∑ i ∈ Finset.range M', binLossOf f X (ρ (cR+2*(i:ℕ)*w))
        (ρ (cR+2*(i+1:ℕ)*w)) ≤ T X - TL := by
      have : TL ≤ T X - ∑ i ∈ Finset.range M', binLossOf f X (ρ (cR+2*(i:ℕ)*w))
        (ρ (cR+2*(i+1:ℕ)*w)) := ciSup_le fun M => by linarith [hT M M']
      linarith
    have e0L : ρ (cL-2*((0:ℕ):ℝ)*w) = ρ cL := by simp
    have e0R : ρ (cR+2*((0:ℕ):ℝ)*w) = ρ cR := by simp
    have hfin := knotLoss_le_parts (S := S) (X := X) h.density.integrable h.density.sq
      (s := fun i => ρ (cR+2*(i:ℕ)*w)) (t := fun i => ρ (cL-2*(i:ℕ)*w)) (C := C)
      (TL := TL) (TR := T X - TL)
      (fun i => by
        have a1 := (hρ (cR+2*(i+1:ℕ)*w)).2.2.1
        have a2 := (hρ (cR+2*(i:ℕ)*w)).2.1
        push_cast at a1 ⊢; linarith)
      (fun i => by
        have a1 := (hρ (cL-2*(i+1:ℕ)*w)).2.1
        have a2 := (hρ (cL-2*(i:ℕ)*w)).2.2.1
        push_cast at a1 ⊢; linarith)
      (fun i => (hρ _).1) (fun i => (hρ _).1)
      (tendsto_atTop_mono (fun i => by linarith [(hρ (cR+2*(i:ℕ)*w)).2.2.1])
        (tendsto_atTop_add_const_left _ (cR-w) hnat))
      (tendsto_atBot_mono (fun i => by linarith [(hρ (cL-2*(i:ℕ)*w)).2.1])
        (tendsto_atBot_add_const_left _ cL hnat'))
      (by simp only [e0L, e0R]; exact c1) (by simp only [e0L, e0R]; exact hC)
      (fun M => le_ciSup hbdd M) hTR
    linarith

end OracleCount.LineRisk
