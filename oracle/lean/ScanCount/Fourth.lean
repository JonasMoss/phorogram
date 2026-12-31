import ScanCount.Spread
import ScanCount.Cell
import Mathlib.Tactic

/-! # The fourth moment in the range of dense widths -/

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber
open FrequencyRule (score)
open Penalised.Extreme (PrefixBudget)
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain minus)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n k : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {w a b z : ℝ}

theorem budget_mono {Q : Measure ℝ} {T T' R : ℝ} (h : PrefixBudget Q X w T R) (hT : T ≤ T') :
    PrefixBudget Q X w T' R := by
  intro S hS hd
  obtain ⟨Y, y0, y1, y2⟩ := h S hS hd
  refine ⟨Y, y0, y1, fun e he t ht => (y2 e he t ht).trans ?_⟩
  have : 0 ≤ Extreme.mean Q n (Ico e.1 e.2) := by unfold Extreme.mean; positivity
  gcongr

theorem Reg.zc_bound (h : Reg f g c F K) (hn : 0 < n) (hw : 0 < w) (hnw : 1/w ≤ n) {σ : ℝ}
    {d : (Fin n → ℝ) → Fin (k+1) → ℝ} (hd : ∀ X, NearBest w σ X (d X)) (X : Fin n → ℝ) :
    |zc f d X| ≤ n*(1+2*F+2*F^2) := by
  have hF := h.F_pos
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := ShortBins.gain_le hw (hd X).wide X
  have h2 := abs_le.mp (h.com_bound hn X)
  have h3 : (F+F^2) ≤ n*(F+F^2) := le_mul_of_one_le_left (by positivity) hn1
  unfold zc minus
  rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem com_meas (hf : Measurable (cut1 f)) : Measurable (com f : (Fin n → ℝ) → ℝ) := by
  have e : (com f : (Fin n → ℝ) → ℝ) = fun X => ((∑ i, cut1 f (X i)) - n*∫ t in (0:ℝ)..1, f t*f t)/n := by
    funext X; simp [com, lin, Penalised.Extreme.Fast.localTerm, cut1]
  rw [e]
  exact ((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).sub_const _).div_const _

theorem Reg.zc_meas (h : Reg f g c F K) (hw : 0 < w) {σ : ℝ} {d : (Fin n → ℝ) → Fin (k+1) → ℝ}
    (hdm : Measurable d) (hd : ∀ X, NearBest w σ X (d X)) : Measurable (zc f d) :=
  (ShortBins.minus_meas hw hdm hd).sub ((com_meas h.cut1_meas).const_mul 2)

set_option maxHeartbeats 1000000 in
/-- **The fourth moment of an upper deviation.** Z is a statistic, d a partition with k bins that may
depend on the sample. One observation raises Z by at most the effect of d, and on good samples the
loss of d is a multiple of k log n / n. -/
theorem Reg.fourth_of (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) : ∃ A > 0, ∀ C > 0, ∃ B > 0,
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (d : (Fin n → ℝ) → Fin (k+1) → ℝ) (Z : (Fin n → ℝ) → ℝ) (ρ : ℝ), Measurable d →
      Measurable Z → (∀ X, WideCuts (w n) (d X)) → (∀ X, |Z X| ≤ n*(1+2*F+2*F^2)) → 0 ≤ ρ →
      ρ^2*n ≤ 4*(k*Real.log n/n^2) → dd w n ≤ k → k*w n ≤ 1 →
      (∀ i X y, Z (Function.update X i y) - Z X ≤ eff f ρ d i (Function.update X i y) (X i)) →
      (∀ X l, PrefixBudget (densLaw f) X (w n) (A*Real.log n) 1 → 1 ≤ A*Real.log n →
        (n:ℝ) ≤ k^3*(A*Real.log n) → Chain (w n) 0 1 l → l.length = k →
        (∀ φ : ℝ × ℝ → ℝ, ∑ j : Fin k, φ (d X j.castSucc, d X j.succ) = ShortBins.total φ l) →
        ShortBins.total (ShortBins.bias f) l + ShortBins.total (ShortBins.noise f X) l ≤
          C*(k*(A*Real.log n)/n)) →
        ∫ X, (max (Z X - ∫ X', Z X' ∂sampleLaw f n) 0)^4 ∂sampleLaw f n ≤ B*(k*Real.log n/n^2)^2 := by
  have hF := h.F_pos
  have hK := h.K_pos
  obtain ⟨A, hA, hE⟩ := good_event h hw 8
  refine ⟨A+2, by positivity, fun C hC => ?_⟩
  set B1 := 12 + 12*((5*F+4)*(C*(A+2)) + (F+1)*(16*K^2)*(A+2)) with hB1
  set s0 := 2 + 4*(1+F) with hs0
  set m0 := 1+2*F+2*F^2 with hm0
  set J := 5*m0^2*s0^2 with hJ
  have hB1' : 0 < B1 := by positivity
  have hs0' : 0 < s0 := by positivity
  have hm0' : 1 ≤ m0 := by rw [hm0]; nlinarith [sq_nonneg F]
  have hJ0 : 0 < J := by positivity
  refine ⟨5*(B1+J)^2+4*J, by positivity, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hE, wide_enough hw 1, wide_enough hw (F*(A+3)), hw.gap_le, hw.gap_top.eventually_gt_atTop 0,
    (dd_top hw).eventually_gt_atTop 0, eventually_ge_atTop 2, hlog.eventually_ge_atTop 1, hw.positive]
    with n ⟨E, E1, E2, E3⟩ b1 b2 b3 b4 b5 hn b6 hw0 k d Z ρ hdm hZm hd hZb hρ0 hρ hk hkw hstep hloss
  have hprob := h.dens.prob
  have hn1 : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hn2 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hk0 : (0:ℝ) < k := b5.trans_le hk
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hk2 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  set ℓ := Real.log n with hℓ
  set α := (k:ℝ)*ℓ/n^2 with hα
  have hkl : 1 ≤ (k:ℝ)*ℓ := one_le_mul_of_one_le_of_one_le hk2 b6
  have hα0 : 0 < α := by positivity
  have α1 : 1/(n:ℝ)^2 ≤ α := by rw [hα]; gcongr
  have hwn : 1/w n ≤ n := by rw [div_le_iff₀ hw0]; linarith
  set T := (A+2)*ℓ with hT
  have hT1 : 1 ≤ T := by rw [hT]; nlinarith
  have hnk : (n:ℝ) ≤ k^3*T := by
    rw [dd_cube b4]
    have h1 : dd w n^3 ≤ (k:ℝ)^3 := pow_le_pow_left₀ b5.le hk 3
    have h2 : Extreme.Fast.gap w n ≤ T := b3.trans (by rw [hT]; nlinarith)
    calc _ ≤ T*(k:ℝ)^3 := by gcongr
      _ = _ := by ring
  have kT : (k:ℝ)*T/n = (A+2)*(n*α) := by rw [hT, hα]; field_simp
  have w2 : w n^2 ≤ (A+2)*(n*α) := by
    rw [← kT]
    have h1 : w n ≤ 1/k := by rw [le_div_iff₀ hk0]; linarith
    calc w n^2 ≤ (1/(k:ℝ))^2 := by gcongr
      _ ≤ _ := by rw [one_div_pow, div_le_div_iff₀ (by positivity) hn0, one_mul]; linarith
  have n2 : 1/(n:ℝ)^2 ≤ n*α := α1.trans (le_mul_of_one_le_left hα0.le hn2)
  have heff : ∀ i X z, 0 ≤ eff f ρ d i X z ∧ eff f ρ d i X z ≤ s0 := fun i X z => by
    obtain ⟨l, l1, l2, l3, l4⟩ := hgt_total (n := n) (hd X)
    have hb : ∀ z, |hgt X (d X) z - cut1 f z| ≤ n + F := fun z => by
      have h1 := one_total (X := X) (z := z) l1 hw0
      rw [← l3] at h1
      have h2 := h.cut1_mem z
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine ⟨by unfold eff; positivity, ?_⟩
    have h1 : ρ ≤ 2 := by
      have h5 : (k:ℝ)*ℓ/n^2 ≤ 1 := by
        rw [div_le_one (by positivity), sq]
        have h7 : (k:ℝ) ≤ n := by
          calc (k:ℝ) ≤ k*(n*w n) := le_mul_of_one_le_right hk0.le (by linarith)
            _ = n*(k*w n) := by ring
            _ ≤ n := mul_le_of_le_one_right hn0.le hkw
        exact mul_le_mul h7 (Real.log_le_self hn0.le) (by linarith) hn0.le
      have h6 : ρ^2 ≤ ρ^2*n := le_mul_of_one_le_right (sq_nonneg _) hn2
      nlinarith
    have h2 : 2/(n:ℝ)*(|hgt X (d X) (X i) - cut1 f (X i)| + |hgt X (d X) z - cut1 f z|) ≤
        2/n*((n+F)+(n+F)) := by gcongr <;> exact hb _
    have h3 : 2/(n:ℝ)*((n+F)+(n+F)) = 4 + 4*(F/n) := by field_simp; ring
    have h4 : F/n ≤ F := div_le_self hF.le hn2
    unfold eff; rw [hs0]; linarith
  have hmeas : ∀ i, Measurable (Function.uncurry (eff f ρ d i)) := fun i => by
    have h1 := (hgt_meas hdm)
    have h2 : Measurable fun q : (Fin n → ℝ) × ℝ => hgt q.1 (d q.1) (q.1 i) :=
      h1.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_fst))
    have h3 : Measurable fun q : (Fin n → ℝ) × ℝ => hgt q.1 (d q.1) q.2 := h1
    have h4 : Measurable fun q : (Fin n → ℝ) × ℝ => cut1 f (q.1 i) :=
      h.cut1_meas.comp ((measurable_pi_apply i).comp measurable_fst)
    have h5 : Measurable fun q : (Fin n → ℝ) × ℝ => cut1 f q.2 := h.cut1_meas.comp measurable_snd
    exact (((continuous_abs.measurable.comp (h2.sub h4)).add (continuous_abs.measurable.comp (h3.sub h5))).const_mul _).const_add _
  have hsum : ∀ X, ∑ i, ∫ z, eff f ρ d i X z^2 ∂densLaw f ≤ B1*α + n*s0^2*E.indicator 1 X := fun X => by
    by_cases hX : X ∈ E
    · have h1 : ∀ i, ∫ z, eff f ρ d i X z^2 ∂densLaw f ≤ s0^2 := fun i => by
        have := integral_mono_of_nonneg (μ := densLaw f) (ae_of_all _ fun z => sq_nonneg (eff f ρ d i X z))
          (integrable_const (s0^2)) (ae_of_all _ fun z => pow_le_pow_left₀ (heff i X z).1 (heff i X z).2 2)
        simpa using this
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      rw [indicator_of_mem hX, Pi.one_apply, mul_one]
      have : 0 ≤ B1*α := by positivity
      linarith
    · rw [indicator_of_notMem hX, mul_zero, add_zero]
      have hb := budget_mono (E3 X hX) (show A*ℓ ≤ T by rw [hT]; nlinarith)
      have hlow := h.good_low hn1 hw0 (by linarith) hb (by
        refine le_trans ?_ b2
        rw [mul_assoc]; gcongr; rw [hT]; nlinarith)
      obtain ⟨l, l1, l2, l3, l4⟩ := hgt_total (n := n) (hd X)
      have hL := hloss X l hb hT1 hnk l1 l2 l4
      refine (h.eff_sum (d := d) hn1 hw0 hdm l1 (l3 X) hlow ρ).trans ?_
      rw [kT] at hL
      calc _ ≤ 3*(4*α) + 12/n*((5*F+4)*(C*((A+2)*(n*α))) + (F+1)*(16*K^2*((A+2)*(n*α)))) := by
            have : 3*n*ρ^2 ≤ 3*(4*α) := by linarith
            gcongr
        _ = _ := by rw [hB1]; field_simp; ring
  have key := fourth (n := n) (densLaw f) hZm hZb
    (v := B1*α) (V := n*s0^2) (s := s0) (by positivity) (by positivity) hmeas (fun i X z => (heff i X z).1)
    (fun i X z => (heff i X z).2) E1 hsum hstep
  refine key.trans ?_
  set P := (Measure.pi fun _ : Fin n => densLaw f).real E
  have hP : P ≤ 1/(n:ℝ)^8 := E2
  have hP0 : 0 ≤ P := measureReal_nonneg
  have c0 : (n:ℝ)^2*n*(1/(n:ℝ)^8) ≤ α^2 := by
    calc (n:ℝ)^2*n*(1/(n:ℝ)^8) = 1/(n:ℝ)^5 := by field_simp
      _ ≤ 1/(n:ℝ)^4 := one_div_pow_le_one_div_pow_of_le hn2 (by norm_num)
      _ = (1/(n:ℝ)^2)^2 := by ring
      _ ≤ _ := by gcongr
  have c0' : (n:ℝ)^2*n*(1/(n:ℝ)^8) ≤ α := by
    refine le_trans ?_ α1
    calc (n:ℝ)^2*n*(1/(n:ℝ)^8) = 1/(n:ℝ)^5 := by field_simp
      _ ≤ 1/(n:ℝ)^2 := one_div_pow_le_one_div_pow_of_le hn2 (by norm_num)
  have hm1 : 1 ≤ ((n:ℝ)*m0)^2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hn2 hm0')
  have c1 : (1+4*((n:ℝ)*m0)^2)*(n*s0^2)*P ≤ J*α := by
    calc _ ≤ (5*((n:ℝ)*m0)^2)*(n*s0^2)*(1/(n:ℝ)^8) := by gcongr; linarith
      _ = J*((n:ℝ)^2*n*(1/(n:ℝ)^8)) := by rw [hJ]; ring
      _ ≤ _ := by gcongr
  have c2 : 16*((n:ℝ)*m0)^2*(n*s0^2)*P ≤ 4*J*α^2 := by
    calc _ ≤ 16*((n:ℝ)*m0)^2*(n*s0^2)*(1/(n:ℝ)^8) := by gcongr
      _ = 16*m0^2*s0^2*((n:ℝ)^2*n*(1/(n:ℝ)^8)) := by ring
      _ ≤ 20*m0^2*s0^2*((n:ℝ)^2*n*(1/(n:ℝ)^8)) := by gcongr; norm_num
      _ = 4*J*((n:ℝ)^2*n*(1/(n:ℝ)^8)) := by rw [hJ]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ 5*(B1*α + J*α)^2 + 4*J*α^2 := by gcongr
    _ = _ := by ring

/-- **The fourth moment of the upper deviation of the best score with k bins.** -/
theorem Reg.center_fourth (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) : ∃ B > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (k : ℕ) (d : (Fin n → ℝ) → Fin (k+1) → ℝ), Measurable d →
      (∀ X, NearBest (w n) (1/(n:ℝ)^2) X (d X)) → dd w n ≤ k → k*w n ≤ 1 →
        ∫ X, (max (zc f d X - ∫ X', zc f d X' ∂sampleLaw f n) 0)^4 ∂sampleLaw f n ≤
          B*(k*Real.log n/n^2)^2 := by
  obtain ⟨A, hA, hall⟩ := h.fourth_of hw
  obtain ⟨C, hC, hloss⟩ := h.good_loss
  obtain ⟨B, hB, hB2⟩ := hall (C+2) (by positivity)
  refine ⟨B, hB, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hB2, wide_enough hw 1, (dd_top hw).eventually_gt_atTop 0, eventually_ge_atTop 2,
    hlog.eventually_ge_atTop 1, hw.positive] with n hn b1 b5 hn' b6 hw0 k d hdm hd hk hkw
  have hn1 : 0 < n := by omega
  have hn2 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hk0 : (0:ℝ) < k := b5.trans_le hk
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hk2 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hkl : 1 ≤ (k:ℝ)*Real.log n := one_le_mul_of_one_le_of_one_le hk2 b6
  refine hn k d (zc f d) (1/(n:ℝ)^2) hdm (h.zc_meas hw0 hdm hd) (fun X => (hd X).wide)
    (h.zc_bound hn1 hw0 (by rw [div_le_iff₀ hw0]; linarith) hd) (by positivity) ?_ hk hkw (fun i X y => ?_)
    fun X l hX hT hnk l1 l2 l3 => ?_
  · have h1 : (1/(n:ℝ)^2)^2*n ≤ 1/n^2 := by
      have : (1/(n:ℝ)^2)^2*n = 1/n^3 := by field_simp
      rw [this]; exact one_div_pow_le_one_div_pow_of_le hn2 (by norm_num)
    have h2 : 1/(n:ℝ)^2 ≤ k*Real.log n/n^2 := by gcongr
    have : 0 < 1/(n:ℝ)^2 := by positivity
    linarith
  · refine (center_step hn1 hw0 hd i X y).trans (le_of_eq ?_)
    unfold eff; rw [Function.update_self]
  · have h1 := hloss n X (w n) (A*Real.log n) (1/(n:ℝ)^2) k l hn1 hw0 hT hX hk1 hkw hnk l1 l2 fun l' m1 m2 => by
      obtain ⟨e, e1, e2⟩ := ShortBins.to_cuts m1 m2
      have h1 := (hd X).best e e1
      have h3 := ShortBins.gain_cuts (e1.cuts hw0) X
      have h4 := ShortBins.gain_cuts ((hd X).wide.cuts hw0) X
      rw [e2] at h3
      rw [l3] at h4
      linarith
    have h2 : 1/(n:ℝ)^2 ≤ k*(A*Real.log n)/n := by
      calc 1/(n:ℝ)^2 ≤ 1/n := by
            have := one_div_pow_le_one_div_pow_of_le hn2 (show 1 ≤ 2 by norm_num)
            rwa [pow_one] at this
        _ ≤ _ := by gcongr; exact one_le_mul_of_one_le_of_one_le hk2 hT
    linarith

end OracleCount.ScanCount
