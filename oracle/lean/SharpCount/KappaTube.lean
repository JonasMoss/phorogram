module

public import SharpCount.KappaRisk
public import SharpCount.KappaFlat
public import SharpCount.RegionLoss

/-! # The tube mass of near fits (the Proposition of section 5)

On an interval where f is positive, the tube mass of width a of every partition of small excess is
close to n^{1/3} times the integral of the tube rate. The bound has the form W + D e, where e is the
excess and W has a small mean. The statement for events follows by Markov's inequality.

The model results of section 4.4 enter as hypotheses: `IsTubeDensity ω` (Lemma 14) and `TiltScale`
(Lemma 15). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f ω : ℝ → ℝ} {a l r : ℝ}

/-- An absolute value is at most a small number plus a multiple of the square. -/
theorem abs_le_sq {x s : ℝ} (hs : 0 < s) : |x| ≤ s + x^2/s := by
  rcases le_or_gt (|x|) s with h | h
  · have : 0 ≤ x^2/s := by positivity
    linarith
  · have : |x| ≤ x^2/s := by
      rw [le_div_iff₀ hs, ← sq_abs]; nlinarith [abs_nonneg x]
    linarith

/-- The bounds of the proof put together, in units of T = n^{1/3}. -/
theorem tube_assemble {T Φ G F P Yp Ym cp cm rate R Err' V L e ϱ η κ : ℝ} (hT : 0 < T)
    (hη : 0 < η) (hϱ : 0 < ϱ) (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (he : 0 ≤ e) (hΦ : Φ = G + F) (hF0 : 0 ≤ F) (hF : F ≤ V + κ*(L+e*T)) (hP : |P - G| ≤ ϱ*T)
    (h1 : T*Yp - (R+2*e*T)/η - Err' ≤ P) (h2 : P ≤ T*Ym + (R+2*e*T)/η + Err')
    (hp : |cp - rate| ≤ ϱ) (hm : |cm - rate| ≤ ϱ) :
    |Φ/T - rate| ≤ ((R/η + Err' + V + κ*L)/T + ((Yp-cp)^2/ϱ + (Ym-cm)^2/ϱ) + 3*ϱ) +
      (2/η+κ)*e := by
  have k1 := abs_le.mp (abs_le_sq (x := Yp-cp) hϱ)
  have k2 := abs_le.mp (abs_le_sq (x := Ym-cm) hϱ)
  have q1 : 0 ≤ (Yp-cp)^2/ϱ := by positivity
  have q2 : 0 ≤ (Ym-cm)^2/ϱ := by positivity
  rw [abs_le] at hP hp hm
  have e1 : (R+2*e*T)/η = R/η + 2/η*e*T := by field_simp
  rw [e1] at h1 h2
  have hR' : 0 ≤ R/η := by positivity
  have hκL := mul_nonneg hκ hL
  have hκe : 0 ≤ κ*e*T := by positivity
  set Q := (R/η + Err' + V + κ*L)/T with hQ
  have hQT : R/η + Err' + V + κ*L = Q*T := by rw [hQ]; field_simp
  have hηe : 0 ≤ 2/η*e*T := by positivity
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hT, hΦ]
    have b1 : (rate - 2*ϱ - (Yp-cp)^2/ϱ)*T ≤ Yp*T := by gcongr; linarith [k1.1, hp.1]
    have b2 := mul_nonneg q2 hT.le
    nlinarith [hP.1, hP.2]
  · rw [sub_le_iff_le_add, div_le_iff₀ hT, hΦ]
    have b1 : Ym*T ≤ (rate + 2*ϱ + (Ym-cm)^2/ϱ)*T := by gcongr; linarith [k2.2, hm.2]
    have b2 := mul_nonneg q1 hT.le
    nlinarith [hP.1, hP.2]

/-- **The tube mass of near fits, in the mean.** -/
theorem tube_limit_mean (h : H1Density f) (hω : IsTubeDensity ω) (hs : TiltScale) (ha : 0 < a)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hf : ∀ x ∈ Icc l r, 0 < f x) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧
      Integrable W (sampleLaw f n) ∧ (∫ X, W X ∂sampleLaw f n) ≤ ϑ ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ B e, 0 ≤ e → e ≤ 1 → Excess f X B e →
        |histTube a f X B l r / (n:ℝ)^(1/3:ℝ) -
          ∫ x in l..r, tubeRate ω a |deriv f x| (f x)| ≤ W X + D*e := by
  classical
  have hD := h.dens
  have hsub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
  have hf' : ∀ x ∈ Icc l r, 0 < ext f x := fun x hx => by rw [ext_eq (hsub hx)]; exact hf x hx
  -- bounds for f
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le)
    hD.cont.continuousOn
  set lo := ext f x₀
  have hlo : 0 < lo := hf' x₀ hx₀
  have hlo' : ∀ x ∈ Icc l r, lo ≤ ext f x := fun x hx => hmin hx
  obtain ⟨hi, hhi⟩ := (isCompact_Icc.image hD.cont).bddAbove (s := ext f '' Icc (0:ℝ) 1)
  have hhi' (x) (hx : x ∈ Icc (0:ℝ) 1) : ext f x ≤ hi := hhi ⟨x, hx, rfl⟩
  have hi0 : 0 ≤ hi := (hD.nonneg 0).trans (hhi' 0 ⟨le_rfl, zero_le_one⟩)
  -- the constants, in their order
  set ϱ := ϑ/16
  have hϱ : 0 < ϱ := by positivity
  obtain ⟨C, hC, hflat⟩ := flat_tube
  have hC0 : 0 < C := by linarith
  let b := 1 + (C/ϱ)^2
  have hb : 1 ≤ b := by simp only [b]; linarith [sq_nonneg (C/ϱ)]
  have hCb : C/√b ≤ ϱ := by
    have h1 : C/ϱ ≤ √b := Real.le_sqrt_of_sq_le (by simp only [b]; linarith)
    rw [div_le_iff₀ (by positivity)]
    rwa [div_le_iff₀ hϱ, mul_comm] at h1
  set κ := C*√b/lo with hκd
  have hκ : 0 < κ := by positivity
  have hsC := sharpC_nonneg
  set ϱ₂ := min ϱ (ϱ/(κ*(sharpC+1)))
  have hϱ₂ : 0 < ϱ₂ := by positivity
  have hϱκ : κ*(sharpC*ϱ₂+ϱ₂) ≤ ϱ := by
    have h1 : ϱ₂ ≤ ϱ/(κ*(sharpC+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨c, η, T₀, hc, hη, hT₀, hsplit⟩ := split_rate h hω hs ha hl hlr hr hf hϱ₂
  have hΛ := riskC_nonneg h
  let ε := min (1/3) (ϱ*η/(6*(riskC f+1)))
  have hε : 0 < ε := by positivity
  let ς₁ := min ϱ (ϱ*η/8)
  have hς₁ : 0 < ς₁ := by positivity
  have hslack : 3*ε*riskC f + 4*ς₁ ≤ ϱ*η := by
    have h1 : ε ≤ ϱ*η/(6*(riskC f+1)) := min_le_right _ _
    have h2 : ς₁ ≤ ϱ*η/8 := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨ς, hς, m₀, hm₀, hpert⟩ := perturbed_compare h ha hc hε (min_le_left _ _) hς₁
  set T := max T₀ m₀
  have hT : 0 < T := hT₀.trans_le (le_max_left _ _)
  obtain ⟨k₀, hpert⟩ := hpert T (le_max_right _ _)
  set k := max T₀ k₀
  obtain ⟨hk, hpert⟩ := hpert k (le_max_right _ _)
  obtain ⟨I, α, hI, hcov, hatlas, hrisk, hrate⟩ := hsplit ς hς
  set G := steepPieces I α c with hG
  set F := flatPieces I α c with hF
  have hGI : G ⊆ I := Finset.filter_subset _ _
  have hFI : F ⊆ I := Finset.filter_subset _ _
  have hGf : Family G := hI.filter _
  have hFf : Family F := hI.filter _
  have hFs : cover F ⊆ Icc l r := by
    rw [← hcov]; intro x hx
    obtain ⟨p, hp, h2⟩ := mem_cover.mp hx
    exact mem_cover.mpr ⟨p, hFI hp, h2⟩
  have h01 : ∀ e ∈ atlasOf G α, 0 ≤ e.1 ∧ e.2.1 ≤ 1 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_atlasOf.mp he
    exact ⟨(hGf.mem p hp).1, (hGf.mem p hp).2.2⟩
  have hηp : η ≠ 0 := hη.ne'
  have hηm : -η ≠ 0 := neg_ne_zero.mpr hη.ne'
  have r1 := (hrate η hηp (abs_of_pos hη).le T k (le_max_left _ _) (le_max_left _ _)).trans
    (min_le_left _ _)
  have r2 := (hrate (-η) hηm (by rw [abs_neg, abs_of_pos hη]) T k (le_max_left _ _)
    (le_max_left _ _)).trans (min_le_left _ _)
  have t1 := tilt_limit h hT hk ha hηp (atlasOf G α) h01
  have t2 := tilt_limit h hT hk ha hηm (atlasOf G α) h01
  rw [region_atlasOf] at t1 t2
  have hsqϱ : 0 < ϱ^2 := by positivity
  have hflat' := hflat _ _ hD F lo a b hFf hlo (fun x hx => hlo' x (hFs hx)) ha hb
  rw [h.law_ext] at hflat'
  have hends : ∀ᶠ n : ℕ in atTop, hi/a*(2*(G.card:ℝ)/blocks T n) ≤ ϱ := by
    have h1 : Tendsto (fun n : ℕ => (blocks T n:ℝ)) atTop atTop := by
      have h2 := (blocks_ratio T).pos_mul_atTop
        (by have : (0:ℝ) < T := by exact_mod_cast hT
            positivity) cbrt_tendsto
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0:ℝ) < n := by exact_mod_cast hn
      field_simp
    have h2 := (h1.const_div_atTop (2*(G.card:ℝ))).const_mul (hi/a)
    rw [mul_zero] at h2
    exact h2.eventually_le_const hϱ
  refine ⟨2/η+κ, by positivity, ?_⟩
  filter_upwards [hpert _ hatlas h01, slack_mean h hT hk hε (min_le_left _ _) hς₁,
    t1.eventually_le_const hsqϱ, t2.eventually_le_const hsqϱ, hflat',
    region_loss_closed h (cover_closed F) (hFs.trans hsub) hϱ₂, hends, eventually_gt_atTop 0]
    with n ⟨Err, Err', hE0, hE0', hEi, hEi', hEm, hEm', hcomp⟩ hsl m1 m2
      ⟨V, hV0, hVi, hVm, hVall⟩ ⟨L, hL0, hLi, hLm, hLall⟩ hends hn
  have hprob := sampleLaw_prob h n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set t := (n:ℝ)^(1/3:ℝ) with ht
  have ht0 : 0 < t := by positivity
  have hN := blocks_pos hT hn
  obtain ⟨hsi, hsm⟩ := hsl Err hEi hEm
  let S (X : Fin n → ℝ) := slack f X ε (blocks T n) (T*k) (Err X)
  have hS0 : ∀ᵐ X ∂sampleLaw f n, 0 ≤ S X := hcomp.mono fun X hX => slack_nonneg hX hn hε
  have hSa : (∫ X, |S X| ∂sampleLaw f n) = ∫ X, S X ∂sampleLaw f n :=
    integral_congr_ae (hS0.mono fun X hX => abs_of_nonneg hX)
  let Yp (X : Fin n → ℝ) := (∑ J ∈ insideBlocks (atlasOf G α) (blocks T n),
      (tiltOpt a η f X (blocks T n) (T*k) J - blockOpt f X (blocks T n) (T*k) J) / η) / t
  let Ym (X : Fin n → ℝ) := (∑ J ∈ insideBlocks (atlasOf G α) (blocks T n),
      (tiltOpt a (-η) f X (blocks T n) (T*k) J - blockOpt f X (blocks T n) (T*k) J) / (-η)) / t
  set cp := ∫ x in cover G, gainRate a η T k (deriv f x) (f x)
  set cm := ∫ x in cover G, gainRate a (-η) T k (deriv f x) (f x)
  have ip : Integrable (fun X => (Yp X - cp)^2) (sampleLaw f n) :=
    gain_sq_integrable h hT hk ha hηp _ n hn _
  have im : Integrable (fun X => (Ym X - cm)^2) (sampleLaw f n) :=
    gain_sq_integrable h hT hk ha hηm _ n hn _
  have j1 := hsi.abs.div_const η
  have j2 := j1.add hEi'
  have j3 := j2.add hVi
  have j4 := j3.add (hLi.const_mul κ)
  have j5 := j4.div_const t
  have j6 := (ip.div_const ϱ).add (im.div_const ϱ)
  have j7 := j5.add j6
  let W (X : Fin n → ℝ) := (|S X|/η + Err' X + V X + κ*L X)/t +
    ((Yp X - cp)^2/ϱ + (Ym X - cm)^2/ϱ) + 3*ϱ
  refine ⟨W, fun X => ?_, j7.add (integrable_const _), ?_, ?_⟩
  · have := hE0' X; have := hV0 X; have := hL0 X
    simp only [W]; positivity
  · have e1 : (∫ X, W X ∂sampleLaw f n) = ((∫ X, S X ∂sampleLaw f n)/η +
        (∫ X, Err' X ∂sampleLaw f n) + (∫ X, V X ∂sampleLaw f n) +
        κ*(∫ X, L X ∂sampleLaw f n))/t + ((∫ X, (Yp X - cp)^2 ∂sampleLaw f n)/ϱ +
          (∫ X, (Ym X - cm)^2 ∂sampleLaw f n)/ϱ) + 3*ϱ := by
      refine (integral_add j7 (integrable_const _)).trans ?_
      congr 1
      · refine (integral_add j5 j6).trans ?_
        congr 1
        · rw [integral_div]
          congr 1
          refine (integral_add j3 (hLi.const_mul κ)).trans ?_
          congr 1
          · refine (integral_add j2 hVi).trans ?_
            congr 1
            refine (integral_add j1 hEi').trans ?_
            rw [integral_div, ← hSa]
          · exact integral_const_mul _ _
        · refine (integral_add (ip.div_const ϱ) (im.div_const ϱ)).trans ?_
          rw [integral_div, integral_div]
      · simp
    rw [e1]
    have k1 : (∫ X, S X ∂sampleLaw f n)/η ≤ ϱ*t := by
      rw [div_le_iff₀ hη]
      refine hsm.trans ?_
      calc _ ≤ ϱ*η*t := by gcongr
        _ = _ := by ring
    have k2 : (∫ X, Err' X ∂sampleLaw f n) ≤ ϱ*t :=
      hEm'.trans (by have : ς₁ ≤ ϱ := min_le_left _ _
                     gcongr)
    have k3 : (∫ X, V X ∂sampleLaw f n) ≤ ϱ*t := hVm.trans (by gcongr)
    have k4 : κ*(∫ X, L X ∂sampleLaw f n) ≤ ϱ*t := by
      calc _ ≤ κ*(t*(sharpC*ϱ₂+ϱ₂)) := by gcongr; exact hLm.trans (by gcongr)
        _ = κ*(sharpC*ϱ₂+ϱ₂)*t := by ring
        _ ≤ _ := by gcongr
    have k5 : ((∫ X, S X ∂sampleLaw f n)/η + (∫ X, Err' X ∂sampleLaw f n) +
        (∫ X, V X ∂sampleLaw f n) + κ*(∫ X, L X ∂sampleLaw f n))/t ≤ 4*ϱ := by
      rw [div_le_iff₀ ht0]; linarith
    have k6 : (∫ X, (Yp X - cp)^2 ∂sampleLaw f n)/ϱ ≤ ϱ := by
      rw [div_le_iff₀ hϱ, ← sq]; exact m1
    have k7 : (∫ X, (Ym X - cm)^2 ∂sampleLaw f n)/ϱ ≤ ϱ := by
      rw [div_le_iff₀ hϱ, ← sq]; exact m2
    have : ϑ = 16*ϱ := by simp only [ϱ]; ring
    linarith
  · filter_upwards [hcomp, hS0, hVall, hLall] with X c1 c2 c3 c4 B e he0 he1 hB
    have hBf := hB.1
    let w (x : ℝ) := tri a (gap X B x / t) * (t * ext f x)
    have hw : IntegrableOn w (Icc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
        (histTube_int ha hD.cont X B 0 1)
    have hw0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ w x := fun x _ =>
      mul_nonneg (tri_pos' ha _) (mul_nonneg ht0.le (hD.nonneg x))
    have hwK : ∀ x ∈ Icc (0:ℝ) 1, w x ≤ t*(hi/a) := fun x hx => by
      calc w x ≤ 1/a*(t*hi) := mul_le_mul (tri_top ha _)
            (mul_le_mul_of_nonneg_left (hhi' x hx) ht0.le)
            (mul_nonneg ht0.le (hD.nonneg x)) (by positivity)
        _ = _ := by ring
    have hwt {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
        ∫ x in u..v, w x = histTube a f X B u v := Ext.histTube_ext a X B hu huv hv
    have hsum : histTube a f X B l r = (∑ p ∈ G, ∫ x in p.1..p.2, w x) +
        ∑ p ∈ F, ∫ x in p.1..p.2, w x := by
      have e1 : (∑ p ∈ G, ∫ x in p.1..p.2, w x) + ∑ p ∈ F, ∫ x in p.1..p.2, w x =
          ∑ p ∈ I, ∫ x in p.1..p.2, w x := Finset.sum_filter_add_sum_filter_not _ _ _
      rw [e1, hI.sum_integral_eq hw, hcov, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hlr.le, hwt hl hlr.le hr]
    have hins := inside_sum hGf α hN hw hw0 hwK
    have hblk : ∑ J ∈ insideBlocks (atlasOf G α) (blocks T n),
        (∫ x in (J:ℝ)/blocks T n..((J:ℝ)+1)/blocks T n, w x) =
        ∑ J ∈ insideBlocks (atlasOf G α) (blocks T n),
          histTube a f X B ((J:ℝ)/blocks T n) (((J:ℝ)+1)/blocks T n) :=
      Finset.sum_congr rfl fun J hJ => hwt (by positivity) (by gcongr; linarith)
        (block_end_le (mem_insideBlocks.mp hJ).1)
    rw [hblk] at hins
    obtain ⟨s1, s2⟩ := tilt_sandwich c1 hε (min_le_left _ _) he0 he1 hη hB
    have hFle := c3 B hBf
    have hFeq : ∑ p ∈ F, histTube a (ext f) X B p.1 p.2 = ∑ p ∈ F, ∫ x in p.1..p.2, w x := rfl
    have hFloss : ∫ x in cover F, (histogram X B x - ext f x)^2 =
        ∫ x in cover F, (histogram X B x - f x)^2 :=
      setIntegral_congr_fun (cover_closed F).measurableSet fun x hx => by
        simp only [ext_eq (hsub (hFs hx))]
    rw [hFeq, hFloss] at hFle
    have e2 (x : ℝ) : x = t*(x/t) := by field_simp
    simp only [W]
    rw [abs_of_nonneg c2]
    refine tube_assemble ht0 hη hϱ hκ.le c2 (hL0 X) he0 hsum
      (Finset.sum_nonneg fun p hp => ?_) (hFle.trans ?_) (hins.trans ?_) ?_ ?_ r1 r2
    · have hm := hFf.mem p hp
      exact intervalIntegral.integral_nonneg hm.2.1.le fun x hx =>
        hw0 x ⟨hm.1.trans hx.1, hx.2.trans hm.2.2⟩
    · have := mul_le_mul_of_nonneg_left (c4 B e hB) hκ.le
      linarith
    · calc _ = hi/a*(2*(G.card:ℝ)/blocks T n)*t := by ring
        _ ≤ _ := by gcongr
    · simp only [Yp]; rw [← e2]; exact s1
    · simp only [Ym]; rw [← e2]; exact s2

end OracleCount.SharpCount
