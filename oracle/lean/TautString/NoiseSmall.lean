module

public import TautString.NoiseSup

/-! # The noise in the form that the risk needs

* `noise_sup_small`: E sup_x (R + R_h) = o(n^{-1/6}) for h = n^{-1/3}, and the second moment is
  o(n^{-1/3}).
* `noise_integral`: E ∫ R^k ≤ C (nε)^{-k}.
* `gapErr_moment`, `gapErr_measurable`: the error of one interval, for Lemma 4.
* `dev_cover`: moments of the supremum of D_l(x) over an interval [u, v].
* `short_rare`: a window shorter than 1/n with an error of order ε has a probability smaller than
  every power of n. This is the use of (S) in section 5 of the note. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x l w c h : ℝ} {ε : ℕ → ℝ}

theorem Radius.eventually_large (hε : Radius ε) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A ≤ n * ε n ∧ A * (1/(n * ε n)) ≤ (n:ℝ)^(-(1/3):ℝ) := by
  filter_upwards [hε.large.eventually_ge_atTop (max A 1), eventually_ge_atTop 1] with n h1 hn
  obtain ⟨h1, h2⟩ := max_le_iff.1 h1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h3 : (n:ℝ)*ε n = (n:ℝ)^(1/3:ℝ) * ((n:ℝ)^(2/3:ℝ) * ε n) := by
    rw [← mul_assoc, ← Real.rpow_add hn0]; norm_num
  have h4 : 1 ≤ (n:ℝ)^(1/3:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have h5 : (n:ℝ)^(2/3:ℝ) * ε n ≤ n * ε n := by
    rw [h3]; exact le_mul_of_one_le_left (by linarith) h4
  have h6 : 0 < n * ε n := by linarith
  refine ⟨h1.trans h5, ?_⟩
  rw [mul_one_div, div_le_iff₀ h6, h3, ← mul_assoc, ← Real.rpow_add hn0]
  norm_num
  exact h1

/-- From an eighth moment of order n · n^{-8/3} to the first two moments. -/
theorem small_of_eighth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Ω → ℝ} (hK : Measurable K) (hK0 : ∀ ω, 0 ≤ K ω) (hi : Integrable (fun ω => K ω ^ 8) μ)
    {C N : ℝ} (hN : 1 ≤ N) (h : (∫ ω, K ω ^ 8 ∂μ) ≤ C * N^(-(5/3):ℝ)) :
    Integrable K μ ∧ Integrable (fun ω => K ω ^ 2) μ ∧
      (∫ ω, K ω ∂μ) ≤ (1+C) * N^(-(5/24):ℝ) ∧ (∫ ω, K ω ^ 2 ∂μ) ≤ (1+C) * N^(-(5/12):ℝ) := by
  have hN0 : 0 < N := by linarith
  let r := N^(-(5/24):ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hN0 _
  have hrp (j : ℕ) : r^j = N^(-(5/24)*j:ℝ) := by
    simp only [r]; rw [Real.rpow_mul hN0.le, Real.rpow_natCast]
  -- the general step: K^j ≤ r^j + K^8 / r^(8-j)
  have key (j m : ℕ) (hjm : j + m = 8) : Integrable (fun ω => K ω ^ j) μ ∧
      (∫ ω, K ω ^ j ∂μ) ≤ (1+C) * r^j := by
    have h1 (ω : Ω) : K ω ^ j ≤ r^j + (r^m)⁻¹ * K ω ^ 8 := by
      rcases le_total (K ω) r with h2 | h2
      · exact (pow_le_pow_left₀ (hK0 ω) h2 j).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg (hK0 ω) 8)))
      · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        rw [← hjm, pow_add, le_inv_mul_iff₀ (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h2 m) (pow_nonneg (hK0 ω) j)
    have h2 : Integrable (fun ω => r^j + (r^m)⁻¹ * K ω ^ 8) μ :=
      (integrable_const _).add (hi.const_mul _)
    have h3 : Integrable (fun ω => K ω ^ j) μ :=
      h2.mono' (hK.pow_const j).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (pow_nonneg (hK0 ω) j)]; exact h1 ω)
    refine ⟨h3, (integral_mono h3 h2 h1).trans ?_⟩
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    have h4 : (r^m)⁻¹ * N^(-(5/3):ℝ) = r^j := by
      rw [inv_mul_eq_iff_eq_mul₀ (by positivity), ← pow_add, add_comm m, hjm, hrp]
      norm_num
    calc _ ≤ r^j + (r^m)⁻¹ * (C * N^(-(5/3):ℝ)) := by gcongr
      _ = r^j + C * ((r^m)⁻¹ * N^(-(5/3):ℝ)) := by ring
      _ = _ := by rw [h4]; ring
  obtain ⟨a1, a2⟩ := key 1 7 rfl
  obtain ⟨b1, b2⟩ := key 2 6 rfl
  simp only [pow_one] at a1 a2
  refine ⟨a1, b1, a2, b2.trans_eq ?_⟩
  rw [hrp]; norm_num

/-- **Lemma 1, the suprema.** One variable K_n dominates R(x) + R_h(x), h = n^{-1/3}, for all x in
[0,1], with E K_n = o(n^{-1/6}) and E K_n² = o(n^{-1/3}). -/
theorem noise_sup_small (hf : H1Density f) (hε : Radius ε) :
    ∃ K : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, Measurable (K n) ∧ (∀ X, 0 ≤ K n X) ∧ Integrable (K n) (sampleLaw f n) ∧
        Integrable (fun X => K n X ^ 2) (sampleLaw f n) ∧
        ∀ᵐ X ∂sampleLaw f n, ∀ x ∈ Icc (0:ℝ) 1,
          noise f X (ε n) x + farNoise f X ((n:ℝ)^(-(1/3):ℝ)) x ≤ K n X) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(1/6:ℝ) * ∫ X, K n X ∂sampleLaw f n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * ∫ X, K n X ^ 2 ∂sampleLaw f n) atTop (𝓝 0) := by
  obtain ⟨C₁, N₀, hC₁, hN₀, h1⟩ := noise_sup hf (k := 8) (by norm_num)
  obtain ⟨C₂, hC₂, h2⟩ := farNoise_sup hf (k := 8) (by norm_num)
  let C := 2^7 * (C₁ + C₂)
  have hC : 0 ≤ C := by positivity
  have hprob (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := by
    have := hf.prob; exact inferInstance
  let P (n : ℕ) (K : (Fin n → ℝ) → ℝ) : Prop := Measurable K ∧ (∀ X, 0 ≤ K X) ∧
    Integrable K (sampleLaw f n) ∧ Integrable (fun X => K X ^ 2) (sampleLaw f n) ∧
    (∀ᵐ X ∂sampleLaw f n, ∀ x ∈ Icc (0:ℝ) 1,
      noise f X (ε n) x + farNoise f X ((n:ℝ)^(-(1/3):ℝ)) x ≤ K X) ∧
    (∫ X, K X ∂sampleLaw f n) ≤ (1+C) * (n:ℝ)^(-(5/24):ℝ) ∧
    (∫ X, K X ^ 2 ∂sampleLaw f n) ≤ (1+C) * (n:ℝ)^(-(5/12):ℝ)
  have hP : ∀ᶠ n : ℕ in atTop, ∃ K, P n K := by
    filter_upwards [hε.eventually_large (max N₀ 1), eventually_ge_atTop 2] with n hn hn2
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : (0:ℝ) < n := by linarith
    have hN : N₀ ≤ n * ε n := (le_max_left _ _).trans hn.1
    have hnε : 0 < n * ε n := by linarith
    have e1 : 1/(n * ε n) ≤ (n:ℝ)^(-(1/3):ℝ) :=
      (le_mul_of_one_le_left (by positivity) (le_max_right _ _)).trans hn.2
    have e2 : √(1/(n*(n:ℝ)^(-(1/3):ℝ))) = (n:ℝ)^(-(1/3):ℝ) := by
      have e0 : 1/(n*(n:ℝ)^(-(1/3):ℝ)) = ((n:ℝ)^(-(1/3):ℝ))^2 := by
        rw [div_eq_iff (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, mul_left_comm,
          ← Real.rpow_add hn0]
        nth_rw 1 [← Real.rpow_one (n:ℝ)]
        rw [← Real.rpow_add hn0]; norm_num
      rw [e0, Real.sqrt_sq (by positivity)]
    have hh : 1 ≤ n*(n:ℝ)^(-(1/3):ℝ) := by
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn0]; exact Real.one_le_rpow hn1 (by norm_num)
    have e3 : (n:ℝ) * ((n:ℝ)^(-(1/3):ℝ))^8 = (n:ℝ)^(-(5/3):ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn0]; norm_num
    obtain ⟨K₁, m₁, p₁, i₁, s₁, a₁⟩ := h1 n hn2 (ε n) hN
    obtain ⟨K₂, m₂, p₂, i₂, s₂, a₂⟩ := h2 n hn2 _ hh
    have hdom (X : Fin n → ℝ) : (K₁ X + K₂ X)^8 ≤ 2^7 * (K₁ X ^ 8 + K₂ X ^ 8) :=
      add_pow_le (p₁ X) (p₂ X) 8
    have hi := (i₁.add i₂).const_mul (2^7)
    have hi' : Integrable (fun X => (K₁ X + K₂ X)^8) (sampleLaw f n) :=
      hi.mono' ((m₁.add m₂).pow_const 8).aestronglyMeasurable (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (pow_nonneg (add_nonneg (p₁ X) (p₂ X)) 8)]; exact hdom X)
    have hs : (∫ X, (K₁ X + K₂ X)^8 ∂sampleLaw f n) ≤ C * (n:ℝ)^(-(5/3):ℝ) := by
      refine (integral_mono hi' hi hdom).trans ?_
      rw [integral_const_mul]
      have h3 : (∫ X, (K₁ X ^ 8 + K₂ X ^ 8) ∂sampleLaw f n) ≤
          C₁ * n * ((n:ℝ)^(-(1/3):ℝ))^8 + C₂ * n * ((n:ℝ)^(-(1/3):ℝ))^8 := by
        rw [integral_add i₁ i₂]
        refine add_le_add (s₁.trans ?_) (s₂.trans_eq (by rw [e2]))
        gcongr
      calc _ ≤ 2^7 * (C₁ * n * ((n:ℝ)^(-(1/3):ℝ))^8 + C₂ * n * ((n:ℝ)^(-(1/3):ℝ))^8) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2^7 * (C₁ + C₂) * (n * ((n:ℝ)^(-(1/3):ℝ))^8) := by ring
        _ = _ := by rw [e3]
    obtain ⟨b1, b2, b3, b4⟩ := small_of_eighth (m₁.add m₂)
      (fun X => add_nonneg (p₁ X) (p₂ X)) hi' hn1 hs
    refine ⟨fun X => K₁ X + K₂ X, m₁.add m₂, fun X => add_nonneg (p₁ X) (p₂ X), b1, b2, ?_, b3, b4⟩
    filter_upwards [a₁, a₂] with X hX₁ hX₂ x hx using add_le_add (hX₁ x hx) (hX₂ x hx)
  have hchoice : ∀ n, ∃ K, (∃ K', P n K') → P n K := fun n => by
    by_cases h : ∃ K', P n K'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose K hK using hchoice
  have hK' : ∀ᶠ n in atTop, P n (K n) := hP.mono hK
  refine ⟨K, hK'.mono fun n h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => (1+C) * (n:ℝ)^(-(1/24):ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/24)).comp
        tendsto_natCast_atTop_atTop).const_mul (1+C)
    refine squeeze_zero' (hK'.mono fun n h => mul_nonneg (by positivity) (integral_nonneg h.2.1))
      ?_ hlim
    filter_upwards [hK', eventually_gt_atTop 0] with n h hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    calc _ ≤ (n:ℝ)^(1/6:ℝ) * ((1+C) * (n:ℝ)^(-(5/24):ℝ)) :=
          mul_le_mul_of_nonneg_left h.2.2.2.2.2.1 (by positivity)
      _ = (1+C) * ((n:ℝ)^(1/6:ℝ) * (n:ℝ)^(-(5/24):ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  · have hlim : Tendsto (fun n : ℕ => (1+C) * (n:ℝ)^(-(1/12):ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/12)).comp
        tendsto_natCast_atTop_atTop).const_mul (1+C)
    refine squeeze_zero' (hK'.mono fun n h => mul_nonneg (by positivity)
      (integral_nonneg fun X => sq_nonneg _)) ?_ hlim
    filter_upwards [hK', eventually_gt_atTop 0] with n h hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    calc _ ≤ (n:ℝ)^(1/3:ℝ) * ((1+C) * (n:ℝ)^(-(5/12):ℝ)) :=
          mul_le_mul_of_nonneg_left h.2.2.2.2.2.2 (by positivity)
      _ = (1+C) * ((n:ℝ)^(1/3:ℝ) * (n:ℝ)^(-(5/12):ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num

/-- E ∫ R^k ≤ C (nε)^{-k}. -/
theorem noise_integral (hf : H1Density f) {k : ℕ} (hk : 2 ≤ k) : ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, N₀ ≤ n*ε →
      Integrable (fun p : (Fin n → ℝ) × ℝ => noise f p.1 ε p.2 ^ k)
        ((sampleLaw f n).prod (volume.restrict (Ioc 0 1))) ∧
      (∫ X, (∫ x in (0:ℝ)..1, noise f X ε x ^ k) ∂sampleLaw f n) ≤ C * (1/(n*ε))^k := by
  obtain ⟨C, N₀, hC, hN₀, h⟩ := noise_moment hf hk
  refine ⟨C, N₀, hC, hN₀, fun n hn ε hε => ?_⟩
  have := hf.prob
  have hprob : IsProbabilityMeasure (sampleLaw f n) := inferInstance
  have hm : Measurable fun p : (Fin n → ℝ) × ℝ => noise f p.1 ε p.2 ^ k :=
    (noise_measurable hf ε).pow_const k
  have hb : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),
      Integrable (fun X => noise f X ε x ^ k) (sampleLaw f n) ∧
        (∫ X, noise f X ε x ^ k ∂sampleLaw f n) ≤ C * (1/(n*ε))^k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      using h n hn ε hε x (Ioc_subset_Icc_self hx)
  have hn0 (X : Fin n → ℝ) (x : ℝ) : 0 ≤ noise f X ε x ^ k := pow_nonneg noise_nonneg k
  have hi : Integrable (fun p : (Fin n → ℝ) × ℝ => noise f p.1 ε p.2 ^ k)
      ((sampleLaw f n).prod (volume.restrict (Ioc 0 1))) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨hb.mono fun x hx => hx.1, ?_⟩
    simp only [Real.norm_of_nonneg (hn0 _ _)]
    refine (integrable_const (C * (1/(n*ε))^k)).mono'
      hm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun X => hn0 X x)]; exact hx.2
  refine ⟨hi, ?_⟩
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [integral_integral_swap hi]
  refine (integral_mono_ae hi.integral_prod_right (integrable_const _)
    (hb.mono fun x hx => hx.2)).trans_eq ?_
  simp

/-! ### One interval and windows of one length -/

/-- E |Γ(J)|^k ≤ C (|J|/n)^{k/2} for an interval J of length at least 1/n, with any kind of ends. -/
theorem gapErr_moment (hf : H1Density f) : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ y z : ℝ, 0 ≤ y → z ≤ 1 → 1 ≤ n*(z-y) → ∀ k : ℕ,
      Integrable (fun X => gapErr f X y z ^ k) (sampleLaw f n) ∧
        (∫ X, gapErr f X y z ^ k ∂sampleLaw f n) ≤ M k * √((z-y)/n)^k := by
  obtain ⟨M, hM, h⟩ := dev_moment hf
  refine ⟨M, hM, fun n hn y z hy hz hnw k => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw : 0 < z - y := pos_of_mul_pos_right (by linarith) hn0.le
  have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨hy, by linarith⟩
  have hm (b : Bool) (t : ℝ) : Measurable fun X : Fin n → ℝ => gam f X b t := by
    unfold gam upCdf loCdf
    refine Measurable.sub ?_ measurable_const
    cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · exact (Finset.measurable_fun_sum _ fun i _ => Measurable.ite
        (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const
        measurable_const).div_const _
    · exact (Finset.measurable_fun_sum _ fun i _ => Measurable.ite
        (measurableSet_le (measurable_pi_apply i) measurable_const) measurable_const
        measurable_const).div_const _
  have hd (b c : Bool) := ((hm b z).sub (hm c y)).norm
  exact moment_of_le (((hd true false).max (hd true true)).max ((hd false false).max (hd false true)))
    (fun _ => gapErr_nonneg) (h n hn (z-y) hnw y hy1 k).1 (h n hn (z-y) hnw y hy1 k).2
    (ae_of_all _ fun X => gapErr_le_dev hf hy1 hw ⟨by linarith, by linarith⟩ hy1
      ⟨by linarith, by linarith⟩ ⟨by linarith, hz⟩)

/-- Joint measurability of the error of the interval with ends x and q. The clip only matters
outside [0,1]. -/
theorem gapErr_measurable (hf : H1Density f) (q : ℝ) :
    Measurable fun p : (Fin n → ℝ) × ℝ => gapErr f p.1 (max 0 (min 1 p.2)) q := by
  have h0 : Measurable fun p : (Fin n → ℝ) × ℝ => max 0 (min 1 p.2) := by fun_prop
  have h1 (i : Fin n) : Measurable fun p : (Fin n → ℝ) × ℝ => p.1 i := by fun_prop
  have hF : Measurable fun p : (Fin n → ℝ) × ℝ => prim f (max 0 (min 1 p.2)) := by
    convert (prim_cont hf.dens.cont).measurable.comp h0 using 2 with p
    exact (prim_clip ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).symm
  have key (b : Bool) (t : (Fin n → ℝ) × ℝ → ℝ) (ht : Measurable t)
      (hP : Measurable fun p => prim f (t p)) : Measurable fun p => gam f p.1 b (t p) := by
    unfold gam upCdf loCdf
    refine Measurable.sub ?_ hP
    cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · exact (Finset.measurable_fun_sum _ fun i _ => Measurable.ite (measurableSet_lt (h1 i) ht)
        measurable_const measurable_const).div_const _
    · exact (Finset.measurable_fun_sum _ fun i _ => Measurable.ite (measurableSet_le (h1 i) ht)
        measurable_const measurable_const).div_const _
  have hd (b c : Bool) := ((key b (fun _ => q) measurable_const measurable_const).sub
    (key c _ h0 hF)).norm
  exact ((hd true false).max (hd true true)).max ((hd false false).max (hd false true))

/-- One variable dominates D_l(x) for all x in [u, v]. Its k-th moment is at most the number of
windows times (l/n)^{k/2}. -/
theorem dev_cover (hf : H1Density f) : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ n : ℕ, 2 ≤ n → ∀ l : ℝ,
    1 ≤ n*l → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → ∀ k : ℕ, 1 ≤ k →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧
      Integrable (fun X => K X ^ k) (sampleLaw f n) ∧
      (∫ X, K X ^ k ∂sampleLaw f n) ≤ M k * ((v-u)/l + 1) * √(l/n)^k ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ x ∈ Icc u v, dev f X l x ≤ K X := by
  obtain ⟨M, hM, h⟩ := dev_lintegral hf
  refine ⟨M, hM, fun n hn l hnl u v hu huv hv k hk => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < l := pos_of_mul_pos_right (by linarith) hn0.le
  have hq : 0 ≤ (v-u)/l := div_nonneg (by linarith) hl.le
  let N := ⌊(v-u)/l⌋₊
  have hc (j : Fin (N+1)) : u + j*l ∈ Icc (0:ℝ) 1 := by
    have h1 : (j:ℝ) ≤ (v-u)/l :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 j.isLt)).trans (Nat.floor_le hq)
    have h2 := (le_div_iff₀ hl).1 h1
    have h3 : 0 ≤ (j:ℝ)*l := by positivity
    constructor <;> linarith
  have hS : 0 ≤ M k * √(l/n)^k := mul_nonneg (hM k) (by positivity)
  have hsum : ∑' j : Fin (N+1), ∫⁻ X, ENNReal.ofReal (dev f X (2*l) (u + j*l) ^ k) ∂sampleLaw f n ≤
      ENNReal.ofReal (((v-u)/l + 1) * (M k * √(l/n)^k)) := by
    rw [tsum_fintype]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (M k * √(l/n)^k)) fun j _ => ?_).trans ?_
    · simpa only [one_mul] using
        h n hn l (2*l) hnl (by linarith) le_rfl _ (hc j) k 1 zero_le_one
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hS)
      push_cast
      linarith [Nat.floor_le hq]
  obtain ⟨K, hK, hK0, hKi, hKS, hall⟩ := sup_moment
    (fun j : Fin (N+1) => dev_measurable_left hf (2*l) (u + j*l)) (by omega)
    (mul_nonneg (by linarith) hS) hsum
  refine ⟨K, hK, hK0, hKi, hKS.trans_eq (by ring), ?_⟩
  filter_upwards [hall] with X hX x hx
  have hq' : 0 ≤ (x-u)/l := div_nonneg (by linarith [hx.1]) hl.le
  have h1 : ⌊(x-u)/l⌋₊ ≤ N := Nat.floor_le_floor
    (div_le_div_of_nonneg_right (by linarith [hx.2]) hl.le)
  let j : Fin (N+1) := ⟨_, Nat.lt_succ_of_le h1⟩
  have h2 := (le_div_iff₀ hl).1 (Nat.floor_le hq')
  have h3 := (div_lt_iff₀ hl).1 (Nat.lt_floor_add_one ((x-u)/l))
  refine (dev_mono hf ⟨hu.trans hx.1, hx.2.trans hv⟩ (hc j) hl.le (by linarith) ?_ ?_).trans (hX j)
  · change u + (⌊(x-u)/l⌋₊:ℝ)*l - 2*l ≤ _; linarith
  · change _ ≤ u + (⌊(x-u)/l⌋₊:ℝ)*l + 2*l; linarith

/-- **(S).** With a probability that is smaller than every power of n, some window shorter than 1/n
has an error of order ε. (The outer probability, so no measurability is needed.) -/
theorem short_rare (hf : H1Density f) (hε : Radius ε) {a : ℝ} (ha : 0 < a) (κ : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^κ * (sampleLaw f n).real
      {X | ∃ x ∈ Icc (0:ℝ) 1, ∃ l : ℝ, 0 < l ∧ l ≤ 1/n ∧ a * ε n ≤ dev f X l x}) atTop (𝓝 0) := by
  obtain ⟨M, hM, h⟩ := dev_cover hf
  have := hf.prob
  let k := 3*κ + 6
  have hlim : Tendsto (fun n : ℕ => 2 * M k * (1/(n:ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * M k)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [hε.eventually_large (max (1/a) 1), eventually_ge_atTop 2] with n hn hn2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hnε : 0 < n * ε n := by linarith [le_max_right (1/a) 1]
  have hε0 : 0 < ε n := pos_of_mul_pos_right hnε hn0.le
  obtain ⟨K, hK, hK0, hKi, hS, hall⟩ := h n hn2 (1/n) (mul_one_div_cancel hn0.ne').ge 0 1 le_rfl
    zero_le_one le_rfl k (by omega)
  have h1 : (sampleLaw f n).real {X | ∃ x ∈ Icc (0:ℝ) 1, ∃ l : ℝ, 0 < l ∧ l ≤ 1/n ∧
      a * ε n ≤ dev f X l x} ≤ (sampleLaw f n).real {X | (a * ε n)^k ≤ K X ^ k} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hall] with X hX hmem
    obtain ⟨x, hx, l, hl, hl1, h2⟩ := hmem
    exact pow_le_pow_left₀ (by positivity) (h2.trans ((dev_mono hf hx hx hl.le
      (one_div_pos.2 hn0) (by linarith) (by linarith)).trans (hX x hx))) k
  have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => pow_nonneg (hK0 X) k) hKi
    ((a * ε n)^k)
  have h3 : √(1/(n:ℝ)/n) = 1/n := by
    rw [div_div, one_div, Real.sqrt_inv, Real.sqrt_mul_self hn0.le, one_div]
  have h4 : (1/(n:ℝ))^k ≤ (a * ε n)^k * (1/(n:ℝ))^(κ+2) := by
    have h5 : (1/a) * (1/(n * ε n)) ≤ (n:ℝ)^(-(1/3):ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hn.2
    have h6 : ((n:ℝ)^(-(1/3):ℝ))^k = (1/(n:ℝ))^(κ+2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div (n:ℝ), inv_pow,
        ← Real.rpow_natCast (n:ℝ) (κ+2), ← Real.rpow_neg hn0.le]
      congr 1; simp only [k]; push_cast; ring
    calc (1/(n:ℝ))^k = (a * ε n)^k * ((1/a) * (1/(n * ε n)))^k := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ (a * ε n)^k * ((n:ℝ)^(-(1/3):ℝ))^k := by gcongr
      _ = _ := by rw [h6]
  have h7 : (sampleLaw f n).real {X | (a * ε n)^k ≤ K X ^ k} ≤ 2 * M k * n * (1/(n:ℝ))^(κ+2) := by
    refine le_of_mul_le_mul_left (h2.trans (hS.trans ?_)) (by positivity : 0 < (a * ε n)^k)
    rw [h3]
    have h8 : (1-0)/(1/(n:ℝ)) + 1 ≤ 2*n := by rw [sub_zero, one_div_one_div]; linarith
    calc _ ≤ M k * (2*n) * ((a * ε n)^k * (1/(n:ℝ))^(κ+2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h8 (hM k)) h4 (by positivity)
            (mul_nonneg (hM k) (by positivity))
      _ = _ := by ring
  calc _ ≤ (n:ℝ)^κ * (2 * M k * n * (1/(n:ℝ))^(κ+2)) :=
        mul_le_mul_of_nonneg_left (h1.trans h7) (by positivity)
    _ = _ := by rw [one_div, inv_pow, pow_add]; field_simp

end OracleCount.TautString
