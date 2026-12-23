module

public import FewKnots.Basic

/-! # The best step functions with K steps

`best_steps_lower`: for large K every partition of [0,1] into at most K bins has squared bias at
least (I³/12 - ε)/K², with I = ∫ |f'|^(2/3).

Suppose this fails for a sequence of partitions. At almost every x the bin that contains x has a
scaled bias plus price of at least I² |f'(x)|^(2/3)/4 in the limit (`point_lower`). Fatou's lemma
gives the integral of this bound. No approximation of f' is needed. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.FewKnots
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {x a I : ℝ} {B : Bins} {F : ℝ × ℝ → ℝ}

/-! ### Step functions on a partition -/

/-- The function with value F e on the bin e. -/
def binFn (B : Bins) (F : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ e ∈ B, (Ico e.1 e.2).indicator (fun _ => F e) x

theorem binFn_measurable (B : Bins) (F : ℝ × ℝ → ℝ) : Measurable (binFn B F) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem binFn_integrable (B : Bins) (F : ℝ × ℝ → ℝ) : Integrable (binFn B F) unitVol :=
  integrable_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_Ico

theorem binFn_integral (hB : FreePartition B) (F : ℝ × ℝ → ℝ) :
    ∫ x, binFn B F x ∂unitVol = ∑ e ∈ B, (e.2 - e.1) * F e := by
  unfold binFn
  rw [integral_finsetSum _ fun _ _ => (integrable_const _).indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hB.proper e he
  rw [integral_indicator_const _ measurableSet_Ico, unitVol_Ico h1 h2.le h3, smul_eq_mul]

theorem binFn_eq (hB : FreePartition B) {e : ℝ × ℝ} (he : e ∈ B) (hx : x ∈ Ico e.1 e.2) :
    binFn B F x = F e := by
  rw [binFn, Finset.sum_eq_single e, indicator_of_mem hx]
  · intro d hd hne
    refine indicator_of_notMem (fun h => ?_) _
    rcases hB.sep d hd e he with h1 | h1 | h1
    · exact hne h1
    · exact absurd (h.2.trans_le h1) (not_lt.2 hx.1)
    · exact absurd (hx.2.trans_le h1) (not_lt.2 h.1)
  · exact fun h => absurd he h

/-! ### One point -/

/-- Scaled bias plus price of a bin, per unit length. -/
def binPrice (f : ℝ → ℝ) (I K : ℝ) (e : ℝ × ℝ) : ℝ :=
  K^2 * SharpRisk.bias f e.1 e.2 / (e.2 - e.1) + I^3/6 / (K * (e.2 - e.1))

/-- A lower bound for all bins around x, for large K. -/
theorem point_lower (hf : Continuous f) (hd : HasDerivAt f a x) (hI : 0 ≤ I) {b : ℝ}
    (hb0 : 0 < b) (hb : b < |a|^(2/3:ℝ)) : ∀ᶠ K : ℝ in atTop, ∀ e : ℝ × ℝ, 0 ≤ e.1 → e.2 ≤ 1 →
      x ∈ Ico e.1 e.2 → I^2*b/4 ≤ binPrice f I K e := by
  have h1 : 0 < (a^2 - b^3)/12 := by
    have := pow_lt_pow_left₀ hb hb0.le three_ne_zero
    rw [cube_rpow] at this; linarith
  obtain ⟨ρ, hρ, h2⟩ := bias_small hf hd h1
  have h2 (l r : ℝ) (c1 : l ≤ x) (c2 : x ≤ r) (c3 : l < r) (c4 : r - l ≤ ρ) :
      b^3/12 * (r-l)^3 ≤ SharpRisk.bias f l r := by
    have := h2 l r c1 c2 c3 c4
    rwa [show a^2/12 - (a^2 - b^3)/12 = b^3/12 by ring] at this
  have hκ : 0 < b^3/12 * (ρ/2)^3 := by positivity
  filter_upwards [eventually_gt_atTop 0, ((tendsto_pow_atTop two_ne_zero).atTop_mul_const
    hκ).eventually_ge_atTop (I^2*b/4)] with K hK h3 e he1 he2 hx
  have hw : 0 < e.2 - e.1 := sub_pos.2 (hx.1.trans_lt hx.2)
  have hp : 0 ≤ I^3/6 / (K * (e.2 - e.1)) := by positivity
  rcases le_or_gt (e.2 - e.1) ρ with h4 | h4
  · have h5 := h2 e.1 e.2 hx.1 hx.2.le (sub_pos.1 hw) h4
    refine (price_ineq hb0.le hI (mul_pos hK hw)).trans (add_le_add ?_ le_rfl)
    rw [le_div_iff₀ hw]
    have := mul_le_mul_of_nonneg_left h5 (sq_nonneg K)
    linarith
  · have h5 : b^3/12 * (ρ/2)^3 ≤ SharpRisk.bias f e.1 e.2 := by
      rcases le_total (e.1 + ρ/2) x with h6 | h6
      · have := h2 (x - ρ/2) x (by linarith) le_rfl (by linarith) (by linarith)
        rw [sub_sub_cancel] at this
        exact this.trans (bias_sub hf (by linarith) (by linarith) hx.2.le)
      · have := h2 x (x + ρ/2) le_rfl (by linarith) (by linarith) (by linarith)
        rw [add_sub_cancel_left] at this
        exact this.trans (bias_sub hf hx.1 (by linarith) (by linarith))
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg K)
    have h7 : K^2 * SharpRisk.bias f e.1 e.2 ≤ K^2 * SharpRisk.bias f e.1 e.2 / (e.2 - e.1) := by
      rw [le_div_iff₀ hw]
      exact mul_le_of_le_one_right (h6.trans' (by positivity)) (by linarith)
    unfold binPrice; linarith

/-! ### All partitions -/

theorem binPrice_nonneg (hI : 0 ≤ I) {K : ℝ} (hK : 0 ≤ K) {e : ℝ × ℝ} (h : e.1 < e.2) :
    0 ≤ binPrice f I K e := by
  have h1 := sub_pos.2 h
  have h2 := SharpRisk.bias_nonneg (f := f) h.le
  unfold binPrice; positivity

theorem binPrice_integral (hB : FreePartition B) {K : ℝ} (hK : 0 < K) :
    ∫ x, binFn B (binPrice f I K) x ∂unitVol = K^2 * stepBias f B + I^3/6 * (B.card / K) := by
  rw [binFn_integral hB, stepBias, Finset.mul_sum, div_eq_mul_inv (B.card:ℝ), ← nsmul_eq_mul,
    ← Finset.sum_const, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have := sub_pos.2 (hB.proper e he).2.1
  unfold binPrice; field_simp

/-- Partitions along a sequence cannot be too good. -/
theorem no_bad_sequence (hD : Dens f g) {J : ℝ} (hJ : J = ∫ x, |g x|^(2/3:ℝ) ∂unitVol)
    (hi : Integrable (fun x => |g x|^(2/3:ℝ)) unitVol) {ε : ℝ} (hε : 0 < ε) {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) (hK0 : ∀ j, 0 < K j) {P : ℕ → Bins}
    (hP : ∀ j, FreePartition (P j) ∧ (P j).card ≤ K j)
    (hbad : ∀ j, (K j:ℝ)^2 * stepBias f (P j) < J^3/12 - ε) : False := by
  have hJ0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg fun _ => by positivity
  let h (j : ℕ) : ℝ → ℝ := binFn (P j) (binPrice f J (K j))
  have hKr : Tendsto (fun j => (K j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hK0' (j : ℕ) : (0:ℝ) < K j := by exact_mod_cast hK0 j
  have hh0 (j : ℕ) (x : ℝ) : 0 ≤ h j x := Finset.sum_nonneg fun e he =>
    indicator_nonneg (fun _ _ => binPrice_nonneg hJ0 (hK0' j).le ((hP j).1.proper e he).2.1) x
  have hint (j : ℕ) : ∫ x, h j x ∂unitVol ≤ J^3/4 - ε := by
    rw [binPrice_integral (hP j).1 (hK0' j)]
    have h1 : ((P j).card:ℝ) / K j ≤ 1 :=
      (div_le_one (hK0' j)).2 (by exact_mod_cast (hP j).2)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ J^3/6)
    linarith [hbad j]
  have hpt : ∀ᵐ x ∂unitVol, ENNReal.ofReal (J^2 * |g x|^(2/3:ℝ) / 4) ≤
      liminf (fun j => ENNReal.ofReal (h j x)) atTop := by
    filter_upwards [ae_hasDeriv hD] with x hx
    rcases (by positivity : 0 ≤ |g x|^(2/3:ℝ)).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have hc : Tendsto (fun b : ℝ => ENNReal.ofReal (J^2*b/4)) (𝓝[<] (|g x|^(2/3:ℝ)))
        (𝓝 (ENNReal.ofReal (J^2 * |g x|^(2/3:ℝ) / 4))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      exact (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)]
      with b hb1 hb0
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hKr.eventually (point_lower hD.cont hx.2.1 hJ0 hb0 hb1)] with j h1
    obtain ⟨e, he, h2⟩ := (hP j).1.covers x hx.1
    have h3 := (hP j).1.proper e he
    refine ENNReal.ofReal_le_ofReal ?_
    change _ ≤ binFn _ _ x
    rw [binFn_eq (hP j).1 he h2]
    exact h1 e h3.1 h3.2.2 h2
  have h1 : ENNReal.ofReal (J^3/4) ≤ ENNReal.ofReal (J^3/4 - ε) := by
    calc ENNReal.ofReal (J^3/4)
        = ∫⁻ x, ENNReal.ofReal (J^2 * |g x|^(2/3:ℝ) / 4) ∂unitVol := by
          rw [← ofReal_integral_eq_lintegral_ofReal ((hi.const_mul _).div_const _)
            (ae_of_all _ fun x => by positivity), integral_div, integral_const_mul, ← hJ]
          congr 1
      _ ≤ ∫⁻ x, liminf (fun j => ENNReal.ofReal (h j x)) atTop ∂unitVol := lintegral_mono_ae hpt
      _ ≤ liminf (fun j => ∫⁻ x, ENNReal.ofReal (h j x) ∂unitVol) atTop :=
          lintegral_liminf_le fun j => (binFn_measurable _ _).ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (J^3/4 - ε)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (binFn_integrable _ _) (ae_of_all _ (hh0 j))]
          exact ENNReal.ofReal_le_ofReal (hint j)
      _ = _ := liminf_const _
  have h2 : 0 ≤ J^3/4 - ε := (integral_nonneg (hh0 0)).trans (hint 0)
  rw [ENNReal.ofReal_le_ofReal_iff h2] at h1
  linarith

/-- **No partition into K bins has squared bias below I³/(12 K²), to first order.** -/
theorem best_steps_lower (h : H1Density f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ B : Bins,
    FreePartition B → B.card ≤ K → ((slopeI f)^3/12 - ε) / (K:ℝ)^2 ≤ stepBias f B := by
  by_contra hn
  have hn := (not_eventually.1 hn).and_eventually (eventually_gt_atTop 0)
  obtain ⟨K, hK, h1⟩ := exists_seq_forall_of_frequently hn
  have h2 (j : ℕ) : ∃ B : Bins, (FreePartition B ∧ B.card ≤ K j) ∧
      (K j:ℝ)^2 * stepBias (ext f) B < (slopeI f)^3/12 - ε := by
    obtain ⟨h3, h4⟩ := h1 j
    push Not at h3
    obtain ⟨B, hB, hBK, h5⟩ := h3
    have hK0 : (0:ℝ) < K j := by exact_mod_cast h4
    rw [lt_div_iff₀' (by positivity)] at h5
    exact ⟨B, ⟨hB, hBK⟩, by rwa [stepBias_ext hB]⟩
  choose P hP hbad using h2
  have he : (fun x => |deriv f x|^(2/3:ℝ)) =ᵐ[unitVol]
      fun x => |(Ioc (0:ℝ) 1).indicator (deriv f) x|^(2/3:ℝ) :=
    (GridGeneral.ext_ae f).mono fun x hx => by simp only [hx.2]
  exact no_bad_sequence h.dens ((slopeI_eq f).trans (integral_congr_ae he))
    ((slope_int h).congr he) hε hK (fun j => (h1 j).2) hP hbad

end OracleCount.FewKnots
