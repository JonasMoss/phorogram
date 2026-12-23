module

public import SharpCount.PerturbedMean
public import SharpCount.PerturbedExt

/-! # The perturbed block comparison

`perturbed_compare` is Lemma 16 of the note. In the blocks inside an atlas the cost of a step is
changed by θ times its tube mass, for any real θ. The sum of the block optima is at most the scaled
loss of an arbitrary partition of excess at most one, plus θ times its tube mass on these blocks,
plus Err + |θ| Err'. Both errors depend on the sample only and have small means. The same errors
serve all partitions, all θ and all sets of blocks. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ}

/-- The conclusion of the perturbed comparison at one sample. -/
def TiltBound (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (a ε : ℝ) (I : Finset (ℝ × ℝ × ℝ)) (N m : ℕ)
    (Err Err' : ℝ) : Prop :=
  ∀ B, Excess f X B 1 → ∀ 𝒥 : Finset ℕ, (∀ J ∈ 𝒥, J < N ∧ Inside I N J) → ∀ θ : ℝ,
    ∑ J ∈ Finset.range N \ 𝒥, blockOpt f X N m J + ∑ J ∈ 𝒥, tiltOpt a θ f X N m J ≤
      (1+3*ε) * (n * histLoss f X B) +
      θ * ∑ J ∈ 𝒥, histTube a f X B ((J:ℝ)/N) (((J:ℝ)+1)/N) + Err + |θ| * Err'

/-- **Lemma 16** for a density on the line. -/
theorem dens_perturbed (hD : Dens f g) (hi : ∀ n : ℕ, 1 ≤ n →
      Integrable (oracleLoss f) (iidLaw (densLaw f) n)) {a c ε ς₁ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hς₁ : 0 < ς₁) :
    ∃ ς : ℝ, 0 < ς ∧ ∃ m₀ : ℕ, 5 ≤ m₀ ∧ ∀ T : ℕ, m₀ ≤ T → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 0 < k ∧
      ∀ I, Atlas g c ς I → ∀ᶠ n : ℕ in atTop, ∃ Err Err' : (Fin n → ℝ) → ℝ,
        (∀ X, 0 ≤ Err X) ∧ (∀ X, 0 ≤ Err' X) ∧
        Integrable Err (iidLaw (densLaw f) n) ∧ Integrable Err' (iidLaw (densLaw f) n) ∧
        (∫ X, Err X ∂iidLaw (densLaw f) n) ≤ ς₁ * (n:ℝ)^(1/3:ℝ) ∧
        (∫ X, Err' X ∂iidLaw (densLaw f) n) ≤ ς₁ * (n:ℝ)^(1/3:ℝ) ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, TiltBound f X a ε I (blocks T n) (T*k) (Err X) (Err' X) := by
  have := hD.prob
  set γ := ∫ x in (0:ℝ)..1, g x ^ 2 with hγd
  have hγ : 0 ≤ γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set S := 2 + γ with hSd
  have hS : 2 ≤ S := by linarith
  set Λ := sharpC * (∫ x in (0:ℝ)..1, (f x * |g x|)^(2/3:ℝ))
  have hΛ : 0 ≤ Λ := mul_nonneg sharpC_nonneg
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun x =>
      Real.rpow_nonneg (mul_nonneg (hD.nonneg x) (abs_nonneg _)) _)
  obtain ⟨M₀, hM₀, herr⟩ := block_errors
  obtain ⟨ς, δ, hς, hς2, hδ, hpar⟩ := tilt_params (S := S) (γ := γ) (M₀ := M₀) (K := Λ+2) (a := a)
    (c := c) (ε := ε) (by linarith) (by linarith) ha hc hε hς₁
  obtain ⟨δ', hδ', hwin⟩ := windows_small hD (show 0 < ς₁/72 by positivity)
  obtain ⟨m₀, hm₀, hpar⟩ := hpar δ' hδ'
  refine ⟨c*ς^2/32, by positivity, m₀, hm₀, fun T hT => ?_⟩
  obtain ⟨hTδ, η, hη, hη1, k₀, hk₀⟩ := hpar T hT
  have hT5 : 5 ≤ T := hm₀.trans hT
  have hT0 : 0 < T := by omega
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hk0, hkη, hb1, hb2⟩ := hk₀ k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  refine ⟨hk0, fun I hI => ?_⟩
  obtain ⟨O, hOm, hOv, hO⟩ := hI.calm hD hc
  have hv : volume O ≠ ⊤ := (hOv.trans_lt ENNReal.ofReal_lt_top).ne
  have hV : volume.real O ≤ ς^2 := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hOv).trans_eq ?_
    field_simp
  have e1 : Tendsto (fun n : ℕ => 2/((n:ℝ)^(1/3:ℝ))^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp cbrt_tendsto)
  filter_upwards [herr f g hD T k hT5 hk0, eventually_gt_atTop 0,
    (blocks_ratio T).eventually_lt_const (show 1/(T:ℝ) < 2/T by gcongr; norm_num),
    cbrt_tendsto.eventually_ge_atTop 1, e1.eventually_lt_const (show 0 < S/k by positivity),
    dens_upper hD hi one_pos] with n h1 hn hN2 ht1 ht2 hup
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN := blocks_pos hT0 hn
  have hNT := blocks_mul_ge hT0 n
  have hup' := (scaled_eq hn (∫ X, oracleLoss f X ∂iidLaw (densLaw f) n)).symm.trans_le hup
  obtain ⟨-, hn3, -⟩ := cube_scale n
  set N := blocks T n
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have ht : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  set t := (n:ℝ)^(1/3:ℝ)
  rw [div_lt_div_iff₀ ht hT'] at hN2
  rw [div_le_iff₀ ht] at hup'
  set P := iidLaw (densLaw f) n
  choose! ω R hω hR hωi hRi hb hωe hRe using h1
  set w := √(M₀*T*k)*(2*S/k) with hwd
  have hNTn : (N:ℝ)*T/n ≤ 2/t^2 := by
    rw [hn3, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (N:ℝ)*T*t^2 ≤ (2*t)*t^2 := by gcongr
      _ = _ := by ring
  -- sums of the errors
  let Ω (X : Fin n → ℝ) : ℝ := ∑ J ∈ Finset.range N, ω J X
  let Ρ (X : Fin n → ℝ) : ℝ := ∑ J ∈ Finset.range N, R J X
  have hΩ0 (X) : 0 ≤ Ω X := Finset.sum_nonneg fun J hJ => hω J (Finset.mem_range.mp hJ) X
  have hΡ0 (X) : 0 ≤ Ρ X := Finset.sum_nonneg fun J hJ => hR J (Finset.mem_range.mp hJ) X
  have hΩi : Integrable Ω P :=
    integrable_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)
  have hΡi : Integrable Ρ P :=
    integrable_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)
  have hΩe : ∫ X, Ω X ∂P ≤ N*w := by
    unfold Ω
    rw [integral_finsetSum _ fun J hJ => hωi J (Finset.mem_range.mp hJ)]
    refine (Finset.sum_le_card_nsmul _ _ w fun J hJ =>
      (hωe J (Finset.mem_range.mp hJ)).trans ?_).trans_eq (by simp)
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have : 2*S/k = S/k + S/k := by ring
    rw [this]
    exact add_le_add le_rfl (hNTn.trans ht2.le)
  have hΡe : ∫ X, Ρ X ∂P ≤ N*(80*√M₀*(S*√T)) := by
    unfold Ρ
    rw [integral_finsetSum _ fun J hJ => hRi J (Finset.mem_range.mp hJ)]
    refine (Finset.sum_le_card_nsmul _ _ (80*√M₀*(S*√T)) fun J hJ =>
      (hRe J (Finset.mem_range.mp hJ)).trans ?_).trans_eq (by simp)
    have a1 : (1:ℝ) ≤ √T := Real.one_le_sqrt.mpr (by exact_mod_cast hT0)
    have a2 : 2/t^2 ≤ 2 := div_le_self zero_le_two (one_le_pow₀ ht1)
    have a3 : S ≤ S*√T := le_mul_of_one_le_right (by linarith) a1
    have a4 : 3*S*√T + 2*((N:ℝ)*T/n) ≤ 5*(S*√T) := by linarith
    calc _ ≤ 16*√M₀*(5*(S*√T)) := by gcongr
      _ = _ := by ring
  let c₀ : ℝ := 2*η*n/((N:ℝ)^2*T)*γ + 9*n/((N:ℝ)*T)^2*(2*(ς₁/72))
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₀' : c₀ ≤ t*(2*η*T*γ + ς₁/4) := by
    have hr : t/N ≤ T := by rw [div_le_iff₀ hN']; linarith
    have a1 : 2*η*n/((N:ℝ)^2*T)*γ ≤ t*(2*η*T*γ) := by
      rw [hn3]
      calc _ = t*(2*η*γ/T)*(t/N)^2 := by field_simp
        _ ≤ t*(2*η*γ/T)*T^2 := by gcongr
        _ = _ := by field_simp
    have a2 : 9*n/((N:ℝ)*T)^2*(2*(ς₁/72)) ≤ t*(ς₁/4) := by
      have : 9*n/((N:ℝ)*T)^2 ≤ 9*t := by
        rw [div_le_iff₀ (by positivity), hn3]
        calc 9*t^3 = 9*t*t^2 := by ring
          _ ≤ 9*t*((N:ℝ)*T)^2 := by gcongr
      calc _ ≤ 9*t*(2*(ς₁/72)) := by gcongr
        _ = _ := by ring
    unfold c₀; linarith
  let Err (X : Fin n → ℝ) : ℝ := 8*T/(ε*η^2)*Ω X + Ρ X + c₀
  let H (X : Fin n → ℝ) : ℝ := n*oracleLoss f X + t
  let Err' (X : Fin n → ℝ) : ℝ :=
    totalErr a S n N T ε η (T/ς) ς c δ (H X) (volume.real O) (Ω X) γ
  have hHi : Integrable H P := ((hi n hn).const_mul _).add (integrable_const _)
  have hHe : ∫ X, H X ∂P ≤ (Λ+2)*t := by
    unfold H
    rw [integral_add ((hi n hn).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    linarith
  have hS0 : 0 ≤ S := by linarith
  have hQ : 0 < T/ς := by positivity
  obtain ⟨p, q, r, hp, hq, haff⟩ := totalErr_affine (n := n) (N := N) (T := T) (c := c)
    (V := volume.real O) (γ := γ) ha hS0 hε hη hQ hς hδ
  have hE'i : Integrable Err' P := by
    unfold Err'
    simp only [haff]
    exact ((hHi.const_mul p).add (hΩi.const_mul q)).add (integrable_const r)
  have hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ S := fun x hx => dens_sup hD hx
  refine ⟨Err, Err', fun X => ?_, fun X => ?_,
    ((hΩi.const_mul _).add hΡi).add (integrable_const _), hE'i, ?_, ?_, ?_⟩
  · have := hΩ0 X; have := hΡ0 X; unfold Err; positivity
  · have := hΩ0 X
    have : 0 ≤ H X := add_nonneg (mul_nonneg hn'.le (oracleLoss_nonneg f X)) ht.le
    unfold Err' totalErr; positivity
  · have i1 : Integrable (fun X => 8*T/(ε*η^2)*Ω X) P := hΩi.const_mul _
    have i2 : Integrable (fun X => 8*T/(ε*η^2)*Ω X + Ρ X) P := i1.add hΡi
    unfold Err
    rw [integral_add i2 (integrable_const _), integral_add i1 hΡi, integral_const_mul,
      integral_const, probReal_univ,
      one_smul]
    have hN3 : (N:ℝ) ≤ 2*t/T := by rw [le_div_iff₀ hT']; exact hN2.le
    have hw0 : 0 ≤ w := by positivity
    have a1 : 8*T/(ε*η^2)*(∫ X, Ω X ∂P) ≤ t*(16/(ε*η^2)*w) := by
      calc _ ≤ 8*T/(ε*η^2)*(2*t/T*w) := by gcongr; exact hΩe.trans (by gcongr)
        _ = _ := by field_simp; ring
    have a2 : (∫ X, Ρ X ∂P) ≤ t*(160*√M₀*S*√T/T) := by
      calc _ ≤ 2*t/T*(80*√M₀*(S*√T)) := hΡe.trans (by gcongr)
        _ = _ := by ring
    have a3 := mul_le_mul_of_nonneg_left hb1 ht.le
    linarith
  · have a1 : ∫ X, Err' X ∂P =
        totalErr a S n N T ε η (T/ς) ς c δ (∫ X, H X ∂P) (volume.real O) (∫ X, Ω X ∂P) γ := by
      have i1 : Integrable (fun X => p*H X + q*Ω X) P := (hHi.const_mul p).add (hΩi.const_mul q)
      unfold Err'
      simp only [haff]
      rw [integral_add i1 (integrable_const r),
        integral_add (hHi.const_mul p) (hΩi.const_mul q), integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul]
    rw [a1]
    refine (totalErr_mono ha hS0 hε hη hQ hς hδ hHe hV hΩe).trans ?_
    refine (totalErr_le hn hN hT0 ha hS0 hε hη hς hc hδ (by linarith) (by positivity) hγ hNT
      hN2.le).trans ?_
    rw [mul_comm ς₁]
    exact mul_le_mul_of_nonneg_left hb2 ht.le
  · have hb' : ∀ᵐ X ∂P, ∀ J < N, BlockBounds f X N T k J (ω J X) (R J X) :=
      ae_all_iff.mpr fun J => by
        by_cases hJ : J < N
        · filter_upwards [hb J hJ] with X hX _ using hX
        · exact Eventually.of_forall fun X h => absurd h hJ
    filter_upwards [hb', hD.reg n] with X hX hr B hB 𝒥 h𝒥 θ
    have h2 := tilt_sum hD hwin hn (fun i => (hr.mem i).1.le) hB.1 hN hT5 hTδ hk0
      (fun J hJ => hω J hJ X) hX hε hε1 hη hη1 hkη ha hhi hNT hQ hς hς2 hc hδ hOm hv hI.slope hO
      h𝒥 θ
    have h3 : (n:ℝ)*histLoss f X B ≤ H X := by
      have := hB.2; rwa [one_mul] at this
    have h4 := mul_le_mul_of_nonneg_left (totalErr_mono (n := n) (N := N) (T := T) (c := c)
      (V := volume.real O) (γ := γ) (Ω := Ω X) ha hS0 hε hη hQ hς hδ h3 le_rfl le_rfl)
        (abs_nonneg θ)
    change _ ≤ |θ| * Err' X at h4
    change _ ≤ (1+3*ε)*(n*histLoss f X B) + 8*T/(ε*η^2)*Ω X + Ρ X + _ + _ + _ + _ at h2
    unfold Err c₀
    linarith

/-- **Lemma 16.** The constants m₀ and k₀ do not depend on the atlas. The errors Err and Err' do not
depend on the partition, on θ or on the set of blocks. -/
theorem perturbed_compare {f : ℝ → ℝ} (h : H1Density f) {a c ε ς₁ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hς₁ : 0 < ς₁) :
    ∃ ς : ℝ, 0 < ς ∧ ∃ m₀ : ℕ, 5 ≤ m₀ ∧ ∀ T : ℕ, m₀ ≤ T → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 0 < k ∧
      ∀ I, Atlas (deriv f) c ς I → (∀ e ∈ I, 0 ≤ e.1 ∧ e.2.1 ≤ 1) →
      ∀ᶠ n : ℕ in atTop, ∃ Err Err' : (Fin n → ℝ) → ℝ,
        (∀ X, 0 ≤ Err X) ∧ (∀ X, 0 ≤ Err' X) ∧
        Integrable Err (sampleLaw f n) ∧ Integrable Err' (sampleLaw f n) ∧
        (∫ X, Err X ∂sampleLaw f n) ≤ ς₁ * (n:ℝ)^(1/3:ℝ) ∧
        (∫ X, Err' X ∂sampleLaw f n) ≤ ς₁ * (n:ℝ)^(1/3:ℝ) ∧
        ∀ᵐ X ∂sampleLaw f n, TiltBound f X a ε I (blocks T n) (T*k) (Err X) (Err' X) := by
  obtain ⟨ς, hς, m₀, hm₀, H⟩ := dens_perturbed h.dens (ext_integrable h) ha hc hε hε1 hς₁
  rw [h.law_ext] at H
  refine ⟨ς, hς, m₀, hm₀, fun T hT => ?_⟩
  obtain ⟨k₀, H⟩ := H T hT
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hk0, H⟩ := H k hk
  have hm : 0 < T*k := Nat.mul_pos (by omega) hk0
  refine ⟨hk0, fun I hI h01 => ?_⟩
  have hI' : Atlas ((Ioc (0:ℝ) 1).indicator (deriv f)) c ς I :=
    ⟨hI.proper, hI.slope, le_of_eq_of_le (Finset.sum_congr rfl fun e he => by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
      rw [uIoc_of_le (hI.proper e he)] at hx
      have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨(h01 e he).1.trans_lt hx.1, hx.2.trans (h01 e he).2⟩
      rw [indicator_of_mem hx']) hI.small⟩
  filter_upwards [H I hI'] with n hn
  obtain ⟨Err, Err', h1, h2, h3, h4, h5, h6, h7⟩ := hn
  refine ⟨Err, Err', h1, h2, h3, h4, h5, h6, h7.mono fun X hX B hB 𝒥 h𝒥 θ => ?_⟩
  have key := hX B (Ext.excess_ext.mpr hB) 𝒥 h𝒥 θ
  rw [Ext.histLoss_ext] at key
  rw [Finset.sum_congr rfl fun J hJ => (Ext.blockOpt_ext (f := f) X
      (Finset.mem_range.mp (Finset.mem_sdiff.mp hJ).1) hm).symm,
    Finset.sum_congr rfl fun J hJ => (Ext.tiltOpt_ext (f := f) a θ X (h𝒥 J hJ).1 hm).symm]
  have e (J) (hJ : J ∈ 𝒥) : histTube a (ext f) X B ((J:ℝ)/blocks T n) (((J:ℝ)+1)/blocks T n) =
      histTube a f X B ((J:ℝ)/blocks T n) (((J:ℝ)+1)/blocks T n) :=
    Ext.histTube_ext a X B (by positivity) (by gcongr; linarith) (block_end_le (h𝒥 J hJ).1)
  rw [Finset.sum_congr rfl e] at key
  exact key

end OracleCount.SharpCount
