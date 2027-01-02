module

public import RegularSecond.Formula.Interface
public import RegularSecond.Noise.WinCov

/-! # Lemma 2: variances and covariances near m₀ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Formula
open Noise

variable {f f' : ℝ → ℝ} {F : ℝ} {n m : ℕ} {M : ℕ → ℝ}

theorem phase_step (g : ℝ → ℝ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (i : ℕ) (hi : i < 2) :
    ∫ θ in (0:ℝ)..1, g (Noise.phase lossWeights (((i:ℤ) - ((0:ℕ) + 1) : ℤ) + τ) θ) =
      if i = 0 then (1 - τ) * g 0 + τ * g 1 else (1 - τ) * g 1 + τ * g 0 := by
  have := phase_split lossWeights g ((i:ℤ) - ((0:ℕ) + 1)) h0 h1
  rw [this]
  interval_cases i <;> simp [lossWeights]

theorem farLimit_loss : farLimit 0 lossWeights = 2 / 3 := by
  have hm : Measurable fun t : ℝ => (∫ θ in (0:ℝ)..1, Noise.phase lossWeights t θ) ^ 2 := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact ((phase_measurable lossWeights).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 1))).measurable.pow_const 2
  have hb (t : ℝ) : ‖(∫ θ in (0:ℝ)..1, Noise.phase lossWeights t θ) ^ 2‖ ≤ coefB 0 lossWeights ^ 2 := by
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := coefB 0 lossWeights)
      fun x _ => phase_le lossWeights_far t x).trans_eq (by simp)
  have hi (u v : ℝ) : IntervalIntegrable
      (fun t : ℝ => (∫ θ in (0:ℝ)..1, Noise.phase lossWeights t θ) ^ 2) volume u v :=
    (intervalIntegrable_const (c := coefB 0 lossWeights ^ 2)).mono_fun hm.aestronglyMeasurable
      (.of_forall fun x => (hb x).trans (le_abs_self _))
  have h := strip_sum 0 hi
  rw [farLimit, h, Finset.sum_range_succ, Finset.sum_range_one]
  have e (i : ℕ) (hi : i < 2) : ∫ τ in (0:ℝ)..1,
      (∫ θ in (0:ℝ)..1, Noise.phase lossWeights (((i:ℤ) - ((0:ℕ) + 1) : ℤ) + τ) θ) ^ 2 =
      ∫ τ in (0:ℝ)..1, (if i = 0 then τ else 1 - τ) ^ 2 := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le zero_le_one] at hτ
    have := phase_step (fun x => x) hτ.1 hτ.2 i hi
    change (∫ θ in (0:ℝ)..1, Noise.phase lossWeights (((i:ℤ) - ((0:ℕ) + 1) : ℤ) + τ) θ) ^ 2 = _
    rw [this]
    split_ifs <;> ring
  rw [e 0 (by norm_num), e 1 (by norm_num)]
  simp only [ite_true, one_ne_zero, ite_false]
  have e2 : ∫ τ in (0:ℝ)..1, (1 - τ) ^ 2 = 1 / 3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) 1]
    norm_num [integral_pow]
  rw [e2, integral_pow]; norm_num

theorem sameLimit_loss : sameLimit 0 lossWeights = 1 := by
  have h := same_sub_far lossWeights_far
  rw [farLimit_loss] at h
  simp [lossWeights] at h
  linarith

theorem cov_far_loss (hc : ContinuousOn f (Icc 0 1)) (hf : Flat f F) (hM : Tendsto M atTop atTop) :
    Tendsto (fun p : ℕ × ℕ × ℕ => covN 0 lossWeights 0 f M p.1 p.2.1 p.2.2) (farF M)
      (𝓝 (2 / 3 * (2 * ∫ x in (0:ℝ)..1, f x ^ 2))) := by
  have hpos := hM.eventually_gt_atTop 0
  have hm := (nearF_m hM).comp (farF_fst M)
  have hm' := (nearF_m hM).comp (farF_snd M)
  have r1 := (nearF_ratio hpos).comp (farF_fst M)
  have r2 := (nearF_ratio hpos).comp (farF_snd M)
  have hn := (nearF_n M).comp (farF_fst M)
  have r : Tendsto (fun p : ℕ × ℕ × ℕ => (p.2.2:ℝ) / p.2.1) (farF M) (𝓝 1) := by
    have h := r2.div r1 one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually hpos] with p h0
    simp only [Function.comp, Pi.div_apply] at h0 ⊢
    field_simp
  have h1 := quadJ_far lossWeights_far hf hc hm hm' r (farF_free hM)
  have h3 := (r2.const_mul 2).mul h1
  rw [farLimit_loss] at h3
  convert! h3.congr' ?_ using 1
  · congr 1; ring
  filter_upwards [hn.eventually hpos, hn.eventually_ge_atTop 1] with p a1 a2
  simp only [Function.comp] at a1 a2 ⊢
  have : (0:ℝ) < p.1 := by exact_mod_cast a2
  rw [covN, zero_pow two_ne_zero, zero_div, zero_mul, add_zero]; field_simp

theorem cov_same_loss (hc : ContinuousOn f (Icc 0 1)) (hf : Flat f F) (hM : Tendsto M atTop atTop) :
    Tendsto (fun p : ℕ × ℕ => covN 0 lossWeights 0 f M p.1 p.2 p.2) (nearF M)
      (𝓝 (2 * ∫ x in (0:ℝ)..1, f x ^ 2)) := by
  have hpos := hM.eventually_gt_atTop 0
  have r1 := nearF_ratio hpos
  have h1 := quadJ_same lossWeights_far hf hc (nearF_m hM)
  have h3 := (r1.const_mul 2).mul h1
  rw [sameLimit_loss] at h3
  convert! h3.congr' ?_ using 1
  · congr 1; ring
  filter_upwards [(nearF_n M).eventually hpos, (nearF_n M).eventually_ge_atTop 1] with p a1 a2
  have : (0:ℝ) < p.1 := by exact_mod_cast a2
  rw [covN, zero_pow two_ne_zero, zero_div, zero_mul, add_zero]; field_simp

theorem vol_pos (hf : UnitH1 f f') : ∀ᶠ n : ℕ in atTop, 0 < vol f f' n := by
  filter_upwards [(best_tendsto hf).eventually_gt_atTop 0, eventually_ge_atTop 1] with n h hn
  have : (0:ℝ) < n := by exact_mod_cast hn
  have := pow_pos (l2_pos hf) 2
  rw [l2_sq] at this
  unfold vol; positivity

theorem Near.half {T : ℕ} (hT : 2 ≤ T) (h : Near f' T n m) :
    |(m:ℝ) - bestCount f' n| ≤ bestCount f' n / 2 := by
  have : (2:ℝ) ≤ T := by exact_mod_cast hT
  unfold Near at h
  nlinarith [abs_nonneg ((m:ℝ) - bestCount f' n)]

theorem Near.mono {T T' : ℕ} (hT : T' ≤ T) (h : Near f' T n m) : Near f' T' n m := by
  have : (T':ℝ) ≤ T := by exact_mod_cast hT
  unfold Near at *
  nlinarith [abs_nonneg ((m:ℝ) - bestCount f' n)]

/-- **Lemma 2.** -/
theorem loss_cov (hf : UnitH1 f f') : LossCov f f' := by
  intro δ hδ
  obtain ⟨F, -, hF⟩ := flat hf
  have hq : 0 < ∫ x in (0:ℝ)..1, f x ^ 2 := by rw [← l2_sq]; exact pow_pos (l2_pos hf) 2
  set q := ∫ x in (0:ℝ)..1, f x ^ 2
  have hδq : 0 < δ * q := by positivity
  have hfar := cov_far_loss hf.continuousOn hF (best_tendsto hf)
  have hsame := cov_same_loss hf.continuousOn hF (best_tendsto hf)
  rw [Metric.tendsto_nhds] at hfar hsame
  obtain ⟨T1, -, hT1⟩ := (farF_basis _).eventually_iff.mp (hfar _ hδq)
  obtain ⟨T2, -, hT2⟩ := (nearF_basis _).eventually_iff.mp (hsame _ hδq)
  refine ⟨max 2 (max T1 T2), ?_⟩
  filter_upwards [frame_cov_near hf lossWeights_far 0 hδq, eventually_ge_atTop (max 1 (max T1 T2)),
    (best_tendsto hf).eventually_gt_atTop 0] with n hcov hn hb M hM hnM
  have hn' : (0:ℝ) < n := by
    exact_mod_cast (by omega : 0 < n)
  set b := bestCount f' n
  set v := b / (n:ℝ) ^ 2
  have hv : 0 < v := by positivity
  have evol : vol f f' n = 2 * q * v := rfl
  have key {m m' : ℕ} {o : ℝ} (hd : m ∣ M) (hd' : m' ∣ M) (hm : Near f' (max 2 (max T1 T2)) n m)
      (hm' : Near f' (max 2 (max T1 T2)) n m')
      (h : |covN 0 lossWeights 0 f (bestCount f') n m m' - o * (2 * q)| < δ * q) :
      |gCov (lossA f n M m) 0 (lossA f n M m') 0 - o * vol f f' n| ≤ δ * vol f f' n := by
    have h1 := hcov M m m' hM hnM hd hd' (hm.half (le_max_left _ _)) (hm'.half (le_max_left _ _))
    rw [frB_zero, frB_zero] at h1
    have h2 : |v * covN 0 lossWeights 0 f (bestCount f') n m m' - o * vol f f' n| ≤ v * (δ * q) := by
      rw [evol, show o * (2 * q * v) = v * (o * (2 * q)) by ring, ← mul_sub, abs_mul, abs_of_pos hv]
      gcongr
    refine (abs_sub_le _ (v * covN 0 lossWeights 0 f (bestCount f') n m m') _).trans ?_
    rw [evol]
    calc _ ≤ δ * q * v + v * (δ * q) := add_le_add h1 h2
      _ = _ := by ring
  intro m hd hm
  refine ⟨?_, fun m' hd' hm' hmm => ?_⟩
  · have := hT2 (x := (n, m)) ⟨by simp only; omega, hm.mono (by omega)⟩
    rw [Real.dist_eq, ← one_mul (2 * _)] at this
    have := key hd hd hm hm this
    rwa [one_mul] at this
  · have hT : (T1:ℝ) ≤ (max 2 (max T1 T2) : ℕ) := by exact_mod_cast (by omega)
    have := hT1 (x := (n, m, m')) ⟨by simp only; omega, hm.mono (by omega), hm'.mono (by omega),
      hT.trans hmm⟩
    rw [Real.dist_eq] at this
    exact key hd hd' hm hm' this

end OracleCount.RegularSecond.Formula
