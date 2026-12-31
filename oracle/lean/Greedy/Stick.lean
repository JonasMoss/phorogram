import Greedy.StickChance

/-! # One random candidate per bin can stick for every density that is not monotone

Section 5 of oracle/entries/greedy.md, and Theorem F(c) of oracle/notes/random-candidates-bumps.md. If the
density f turns, the first two cuts leave with a positive chance a bin in which some cut removes no bias.
The next candidate falls so close to it that it is useless with a chance of order n^(-1/2). -/

open MeasureTheory Set Filter OracleCount OracleCount.GeneralPilot
open scoped Topology ENNReal
noncomputable section
namespace GreedyCandidates
variable {n : ℕ} {f g : ℝ → ℝ} {a c r lo hi κ ε α β : ℝ}

/-- The bound for one sample size. The function g extends f continuously. -/
theorem stick_low (hg : Continuous g) (hfg : EqOn f g (Icc 0 1)) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x)
    (h1 : ∫ x in (0:ℝ)..1, g x = 1) (hT : Turn g a c r lo hi) : ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N,
      ENNReal.ofReal (C*(n:ℝ)^(-(1/2):ℝ)) ≤
        ∫⁻ p, ENNReal.ofReal (finalLoss f p.1 p.2) ∂(sampleLaw g n).prod (candLaw 1) := by
  have r0 := hT.pos
  have := hT.left; have := hT.order; have := hT.inl; have := hT.inr; have := hT.right
  obtain ⟨s, hs, t, ht, hst⟩ := hT.uneven
  obtain ⟨κ, κ0, hκ⟩ := fit_bad hg hs ht hst
  obtain ⟨K, K0, hK⟩ := good_chance hg hT
  set α := a+r
  set β := c-r
  have hαβ : α < β := by simp only [α, β]; linarith
  -- the mass of the common part
  set m := ∫ x in α..β, g x
  have g0 (x) (hx : x ∈ Icc α β) : 0 ≤ g x := h0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have m0 : 0 < m := by
    have : ∃ y ∈ Icc α β, 0 < g y := by
      by_contra! hc
      exact hst ((le_antisymm (hc s hs) (g0 s hs)).trans (le_antisymm (hc t ht) (g0 t ht)).symm)
    exact intervalIntegral.integral_pos hαβ hg.continuousOn (fun x hx => g0 x (Ioc_subset_Icc_self hx)) this
  set b := r^2*m
  have b0 : 0 < b := by positivity
  refine ⟨κ*(1/64*(K*√(b/4))), by positivity, ⌈2/b⌉₊ + ⌈b⌉₊ + 1, fun n hn => ?_⟩
  have := dens_prob hg h0 h1
  have n1 : (⌈2/b⌉₊:ℝ) + ⌈b⌉₊ + 1 ≤ n := by exact_mod_cast hn
  have n2 : 2/b ≤ n := (Nat.le_ceil _).trans (by linarith [(Nat.cast_nonneg ⌈b⌉₊ : (0:ℝ) ≤ _)])
  have n3 : b ≤ n := (Nat.le_ceil _).trans (by linarith [(Nat.cast_nonneg ⌈2/b⌉₊ : (0:ℝ) ≤ _)])
  have n0 : (0:ℝ) < n := b0.trans_le n3
  have nb : 2 ≤ n*b := by rwa [div_le_iff₀ b0] at n2
  set ε := √(b/(4*n))
  have ε2 : ε^2 = b/(4*n) := Real.sq_sqrt (by positivity)
  have ε1 : ε ≤ 1 := Real.sqrt_le_one.mpr (by rw [div_le_one (by positivity)]; linarith)
  have εn : ε = √(b/4)*(n:ℝ)^(-(1/2):ℝ) := by
    rw [Real.rpow_neg n0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
    change √(b/(4*n)) = _
    rw [div_div]
  -- the event
  let σ : Cands 1 → ℝ × ℝ × ℝ := fun V => spots (three V)
  have hσ : Measurable σ := spots_meas.comp three_law.measurable
  let G := σ ⁻¹' Good g a c r lo hi ε
  have hG : MeasurableSet G := hσ (good_meas hg)
  let T : Cands 1 → ℝ := fun V => tilt g (σ V).1 (σ V).2.1 (σ V).2.2
  have mT : Measurable T := (tilt_cont hg).measurable.comp hσ
  let D : (Fin n → ℝ) × Cands 1 → ℝ := fun p => emp p.1 (σ p.2).1 (σ p.2).2.1 (σ p.2).2.2
  have mD : Measurable D := by
    have s1 : Measurable fun p : (Fin n → ℝ) × Cands 1 => (σ p.2).1 := measurable_fst.comp (hσ.comp measurable_snd)
    have s2 : Measurable fun p : (Fin n → ℝ) × Cands 1 => (σ p.2).2.1 :=
      (measurable_fst.comp measurable_snd).comp (hσ.comp measurable_snd)
    have s3 : Measurable fun p : (Fin n → ℝ) × Cands 1 => (σ p.2).2.2 :=
      (measurable_snd.comp measurable_snd).comp (hσ.comp measurable_snd)
    have m1 := mass_meas measurable_fst s1 s2
    have m2 := mass_meas measurable_fst s1 s3
    exact (m1.mul (s3.sub s1)).sub (m2.mul (s2.sub s1))
  let E : Set ((Fin n → ℝ) × Cands 1) := {p | p.2 ∈ G ∧ |T p.2| ≤ |D p - T p.2|}
  have hE : MeasurableSet E := (measurable_snd hG).inter (measurableSet_le
    (continuous_abs.measurable.comp (mT.comp measurable_snd))
    (continuous_abs.measurable.comp (mD.sub (mT.comp measurable_snd))))
  -- on the event the loss is at least κ
  have loss : ∀ᵐ p ∂(sampleLaw g n).prod (candLaw 1),
      E.indicator (fun _ => ENNReal.ofReal κ) p ≤ ENNReal.ofReal (finalLoss f p.1 p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae cands_ae] with p hp
    by_cases hpE : p ∈ E
    swap
    · rw [indicator_of_notMem hpE]; exact zero_le
    rw [indicator_of_mem hpE]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨⟨g1, g2, g3, g4⟩, hN⟩ := hpE
    have g11 : a - r ≤ (σ p.2).1 := g1.1
    have g12 : (σ p.2).1 ≤ a + r := g1.2
    have g21 : c - r ≤ (σ p.2).2.2 := g2.1
    have g22 : (σ p.2).2.2 ≤ c + r := g2.2
    have g31 : lo ≤ (σ p.2).2.1 := g3.1
    have g32 : (σ p.2).2.1 ≤ hi := g3.2
    refine stays p.1 hp (α := α) (β := β) (fun a' c' q1 q2 q3 q4 => ?_) ⟨by change 0 ≤ (σ p.2).1; linarith, g12⟩
      ⟨g21, by change (σ p.2).2.2 ≤ 1; linarith⟩ ?_
    · refine (hκ (mass p.1 a' c'/(c'-a'))).trans ?_
      have hac : a' ≤ c' := by linarith
      have e : cell f p.1 a' c' = ∫ x in a'..c', (mass p.1 a' c'/(c'-a') - g x)^2 :=
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le hac] at hx
          rw [hfg ⟨q1.trans hx.1, hx.2.trans q4⟩]
      rw [e]
      exact intervalIntegral.integral_mono_interval q2 hαβ.le q3 (ae_of_all _ fun x => sq_nonneg _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    · have sub : Icc (σ p.2).1 (σ p.2).2.2 ⊆ Icc 0 1 := Icc_subset_Icc (by linarith) (by linarith)
      have it (y : ℝ) (y1 : (σ p.2).1 ≤ y) (y2 : y ≤ (σ p.2).2.2) : ∫ x in (σ p.2).1..y, f x = ∫ x in (σ p.2).1..y, g x :=
        intervalIntegral.integral_congr fun x hx => by
          rw [uIcc_of_le y1] at hx
          exact hfg (sub ⟨hx.1, hx.2.trans y2⟩)
      have et : tilt f (σ p.2).1 (σ p.2).2.1 (σ p.2).2.2 = T p.2 := by
        change _ = tilt g _ _ _
        rw [tilt, tilt, it _ (by linarith) (by linarith), it _ (by linarith) le_rfl]
      refine noise_useless ((hg.continuousOn.mono sub).congr fun x hx => hfg (sub hx)) (by change (σ p.2).1 < (σ p.2).2.1; linarith)
        (by change (σ p.2).2.1 < (σ p.2).2.2; linarith) p.1 ?_
      change |tilt f (σ p.2).1 (σ p.2).2.1 (σ p.2).2.2| ≤ |emp p.1 (σ p.2).1 (σ p.2).2.1 (σ p.2).2.2 - tilt f (σ p.2).1 (σ p.2).2.1 (σ p.2).2.2|
      rw [et]; exact hN
  -- its chance
  have chance : ENNReal.ofReal (1/64) * candLaw 1 G ≤ (sampleLaw g n).prod (candLaw 1) E := by
    rw [Measure.prod_apply_symm hE, ← setLIntegral_const, ← lintegral_indicator hG]
    refine lintegral_mono fun V => ?_
    by_cases hV : V ∈ G
    swap
    · rw [indicator_of_notMem hV]; exact zero_le
    rw [indicator_of_mem hV]
    obtain ⟨g1, g2, g3, g4⟩ := hV
    have g11 : a - r ≤ (σ V).1 := g1.1
    have g12 : (σ V).1 ≤ a + r := g1.2
    have g21 : c - r ≤ (σ V).2.2 := g2.1
    have g22 : (σ V).2.2 ≤ c + r := g2.2
    have g31 : lo ≤ (σ V).2.1 := g3.1
    have g32 : (σ V).2.1 ≤ hi := g3.2
    have g4' : |T V| ≤ ε := g4
    have mm : m ≤ ∫ x in (σ V).1..(σ V).2.2, g x := by
      refine intervalIntegral.integral_mono_interval g12 hαβ.le g21 ?_ (hg.intervalIntegrable _ _)
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx =>
        h0 x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h := useless_often (n := n) hg h0 h1 r0 (a := (σ V).1) (u := (σ V).2.1) (c := (σ V).2.2) (by linarith)
      (by linarith) (by linarith) (by linarith) mm nb (by
        rw [← ε2, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) g4' 2)
    have h' := ENNReal.ofReal_le_ofReal h
    rw [ofReal_measureReal] at h'
    exact h'.trans (measure_mono fun X hX => ⟨⟨g1, g2, g3, g4⟩, hX⟩)
  have cG : ENNReal.ofReal (K*ε) ≤ candLaw 1 G := by
    refine (hK ε (Real.sqrt_nonneg _) ε1).trans_eq ?_
    exact (three_law.measure_preimage (spots_meas (good_meas hg)).nullMeasurableSet).symm
  calc _ = ENNReal.ofReal κ * (ENNReal.ofReal (1/64) * ENNReal.ofReal (K*ε)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul κ0.le, εn]; congr 1; ring
    _ ≤ ENNReal.ofReal κ * (sampleLaw g n).prod (candLaw 1) E := by
        gcongr; exact (mul_le_mul_right cG _).trans chance
    _ = ∫⁻ p, E.indicator (fun _ => ENNReal.ofReal κ) p ∂(sampleLaw g n).prod (candLaw 1) := by
        rw [lintegral_indicator hE, setLIntegral_const]
    _ ≤ _ := lintegral_mono_ae loss

/-- **One random candidate per bin loses the rate for every density that is not monotone.** Let f be a
continuous density on [0,1] that is neither increasing nor decreasing. Every bin gets one uniform candidate
cut and takes it if it lowers the loss. Then n^(2/3) times the mean loss of greedy splitting from one bin
tends to infinity. The mean is a lower integral, so no measurability is needed. -/
theorem one_candidate_sticks (hf : ContinuousOn f (Icc 0 1)) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) (hm : ¬MonotoneOn f (Icc 0 1)) (ha : ¬AntitoneOn f (Icc 0 1)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ p, ENNReal.ofReal (finalLoss f p.1 p.2) ∂(sampleLaw f n).prod (candLaw 1)) atTop (𝓝 ∞) := by
  let g : ℝ → ℝ := fun x => f (max 0 (min x 1))
  have hg : Continuous g := hf.comp_continuous (by fun_prop) fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hfg : EqOn f g (Icc 0 1) := fun x hx => by
    change f x = f (max 0 (min x 1)); rw [min_eq_left hx.2, max_eq_right hx.1]
  have g0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x := fun x hx => by rw [← hfg hx]; exact h0 x hx
  have g1 : ∫ x in (0:ℝ)..1, g x = 1 := by
    refine Eq.trans (intervalIntegral.integral_congr fun x hx => ?_) h1
    rw [uIcc_of_le zero_le_one] at hx
    exact (hfg hx).symm
  obtain ⟨a, c, r, lo, hi, hT⟩ := exists_turn hg (fun h => hm (h.congr hfg.symm)) (fun h => ha (h.congr hfg.symm))
  obtain ⟨C, C0, N, hN⟩ := stick_low hg hfg g0 g1 hT
  have law : densLaw f = densLaw g := by
    unfold densLaw
    refine withDensity_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_))
    change ENNReal.ofReal (f x) = ENNReal.ofReal (g x)
    rw [hfg (Ioc_subset_Icc_self hx)]
  simp only [sampleLaw, law]
  have grow : Tendsto (fun n : ℕ => ENNReal.ofReal (C*(n:ℝ)^(1/6:ℝ))) atTop (𝓝 ∞) :=
    ENNReal.tendsto_ofReal_atTop.comp (((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop C0)
  refine tendsto_nhds_top_mono grow ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn n0
  have n0' : (0:ℝ) < n := by exact_mod_cast n0
  calc _ = ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * ENNReal.ofReal (C*(n:ℝ)^(-(1/2):ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_left_comm, ← Real.rpow_add n0']; norm_num
    _ ≤ _ := mul_le_mul_right (hN n hn) _

/-- A critical point inside with a nonzero second derivative makes f turn. -/
theorem critical_turns {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (h1 : deriv f z = 0) (h2 : deriv (deriv f) z ≠ 0) :
    ¬MonotoneOn f (Icc 0 1) ∧ ¬AntitoneOn f (Icc 0 1) := by
  have hd : HasDerivAt (deriv f) (deriv (deriv f) z) z := (differentiableAt_of_deriv_ne_zero h2).hasDerivAt
  have slope := hasDerivAt_iff_tendsto_slope.mp hd
  have near : ∀ᶠ t in 𝓝 z, t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhds hz.1 hz.2
  -- the derivative has both signs near z
  have both : ∀ s : ℝ, s ≠ 0 → (∃ t ∈ Ioo (0:ℝ) 1, 0 < s * (deriv (deriv f) z) * deriv f t) := by
    intro s hs
    have ev : ∀ᶠ t in 𝓝[≠] z, 0 < deriv (deriv f) z * _root_.slope (deriv f) z t :=
      (slope.const_mul (deriv (deriv f) z)).eventually_const_lt (mul_self_pos.mpr h2)
    rcases lt_or_gt_of_ne hs with h | h
    · have : ∀ᶠ t in 𝓝[<] z, 0 < deriv (deriv f) z * _root_.slope (deriv f) z t :=
        ev.filter_mono (nhdsWithin_mono z (by intro t ht; exact ne_of_lt ht))
      obtain ⟨t, ⟨h3, h4⟩, h5⟩ := ((this.and (near.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
      refine ⟨t, h4, ?_⟩
      have h5' : t - z < 0 := sub_neg.mpr h5
      rw [slope_def_field, h1, sub_zero, ← mul_div_assoc] at h3
      have : deriv (deriv f) z * deriv f t < 0 := by
        rcases div_pos_iff.mp h3 with q | q
        · linarith [q.2]
        · exact q.1
      nlinarith
    · have : ∀ᶠ t in 𝓝[>] z, 0 < deriv (deriv f) z * _root_.slope (deriv f) z t :=
        ev.filter_mono (nhdsWithin_mono z (by intro t ht; exact ne_of_gt ht))
      obtain ⟨t, ⟨h3, h4⟩, h5⟩ := ((this.and (near.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
      refine ⟨t, h4, ?_⟩
      have h5' : 0 < t - z := sub_pos.mpr h5
      rw [slope_def_field, h1, sub_zero, ← mul_div_assoc] at h3
      have := (div_pos_iff_of_pos_right h5').mp h3
      rw [mul_assoc]; positivity
  have hd' {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : derivWithin f (Icc 0 1) t = deriv f t :=
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have sq : 0 < deriv (deriv f) z * deriv (deriv f) z := mul_self_pos.mpr h2
  constructor
  · intro hm
    obtain ⟨t, ht, h⟩ := both (-(deriv (deriv f) z)) (neg_ne_zero.mpr h2)
    have := hm.derivWithin_nonneg (x := t)
    rw [hd' ht] at this
    nlinarith
  · intro hm
    obtain ⟨t, ht, h⟩ := both (deriv (deriv f) z) h2
    have := hm.derivWithin_nonpos (x := t)
    rw [hd' ht] at this
    nlinarith

/-- **One candidate can stick at a critical point.** -/
theorem critical_point_sticks (hf : ContinuousOn f (Icc 0 1)) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    (h1 : ∫ x in (0:ℝ)..1, f x = 1) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (h2 : deriv f z = 0)
    (h3 : deriv (deriv f) z ≠ 0) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ p, ENNReal.ofReal (finalLoss f p.1 p.2) ∂(sampleLaw f n).prod (candLaw 1)) atTop (𝓝 ∞) :=
  one_candidate_sticks hf h0 h1 (critical_turns hz h2 h3).1 (critical_turns hz h2 h3).2

end GreedyCandidates
