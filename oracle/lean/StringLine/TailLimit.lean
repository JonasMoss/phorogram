module

public import StringLine.TailMean

/-! # The mean loss in a tail, for large n

`tail_mean`: if the tail beyond c has mass and energy at most ν³, then for large n the loss of the
slope and of the histogram beyond b > c has mean at most M ν n^{-2/3}. The constant M depends only on
the radii and on a bound for f. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

/-- The main terms after scaling. -/
theorem main_terms {C C₂ v s ν q e₁ e₂ : ℝ} (hC : 1 ≤ C) (hC₂ : 0 ≤ C₂) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (h1 : v^3*(s^3)^2 ≤ C) (hq : q ≤ ν^3) (h2 : e₁ ≤ ν)
    (h3 : e₂ ≤ ν^3) :
    726*(4*ν^3 + e₁ + 7*(ν*(v^3*(s^3)^2) + (16*ν^2*(v*s^2) + 2*ν^3)/ν)) +
      726*(1+7/ν)*(e₂ + C₂*q) ≤ 726*(27+119*C+8*C₂)*ν := by
  have h4 : v*s^2 ≤ C := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by linarith) ?_
    calc (v*s^2)^3 = v^3*(s^3)^2 := by ring
      _ ≤ C := h1
      _ ≤ C^3 := le_self_pow₀ hC (by norm_num)
  have h5 : ν^2 ≤ ν := by nlinarith
  have h6 : ν^3 ≤ ν := by nlinarith
  have h7 : (16*ν^2*(v*s^2) + 2*ν^3)/ν ≤ 16*ν*C + 2*ν := by
    rw [div_le_iff₀ hν]
    have : 16*ν^2*(v*s^2) ≤ 16*ν^2*C := by gcongr
    nlinarith
  have h8 : (1+7/ν)*(e₂+C₂*q) ≤ 8*(1+C₂)*ν := by
    calc (1+7/ν)*(e₂+C₂*q) ≤ (1+7/ν)*(ν^3+C₂*ν^3) := by gcongr
      _ = (ν^3 + 7*ν^2)*(1+C₂) := by field_simp
      _ ≤ (ν + 7*ν)*(1+C₂) := by gcongr
      _ = _ := by ring
  have h9 : ν*(v^3*(s^3)^2) ≤ ν*C := by gcongr
  nlinarith

/-- **The loss in a tail.** -/
theorem tail_mean {ε : ℕ → ℝ} (hε : Rates ε) {B : ℝ} (hB : 0 < B) : ∃ M : ℝ, 0 < M ∧
    ∀ (f : ℝ → ℝ) (c ν b : ℝ), TailOf f c (ν^3) → (∀ x, f x ≤ B) → 0 < ν → ν ≤ 1 → 0 < f c →
      0 < lineCDF f c → 1 - lineCDF f c ≤ ν^3 → c < b →
      ∀ (k : Bool) (T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ), (∀ᶠ n in atTop, ∀ᵐ X ∂lineSample f n,
        ∃ l u, Within X l u ∧ Kind X (ε n) k l u (T n X)) →
      ∀ᶠ n in atTop, scale n * ∫⁻ X, lineErr f (T n X) (Ici b) ∂lineSample f n ≤
        ENNReal.ofReal (M*ν) := by
  obtain ⟨C₁, N₀, hC₁, hN, hnear⟩ := near_mean
  obtain ⟨C₂, hC₂, hfar⟩ := far_mean
  obtain ⟨C, hC, hsq⟩ := hε.sq
  refine ⟨726*(27+119*(C+1)+8*C₂) + 1, by positivity,
    fun f c ν b hT hfB hν hν1 hfc hFc hq hcb k T hK => ?_⟩
  have hf := hT.h1.density
  let s : ℕ → ℝ := fun n => (ε n)^(1/3:ℝ)
  have hs3 : ∀ᶠ n in atTop, s n^3 = ε n ∧ 0 < s n := by
    filter_upwards [hε.pos] with n h
    refine ⟨?_, Real.rpow_pos_of_pos h _⟩
    simp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have := hε.zero.rpow_const (p := 1/3) (.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  have hv0 : Tendsto (fun n => 1/cube n) atTop (𝓝 0) := cube_top.const_div_atTop 1
  -- the end zone exists
  have hroom : ∀ᶠ n in atTop, 4*ν*s n ≤ f (c+2*(1/cube n)) := by
    have h1 : Tendsto (fun n => 4*ν*s n) atTop (𝓝 0) := by simpa using hs0.const_mul (4*ν)
    have h2 : Tendsto (fun n => f (c+2*(1/cube n))) atTop (𝓝 (f c)) := by
      have : Tendsto (fun n => c+2*(1/cube n)) atTop (𝓝 c) := by
        simpa using (hv0.const_mul 2).const_add c
      refine (hT.h1.cont c self_mem_Ici).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨this, ?_⟩)
      filter_upwards [cube_top.eventually_gt_atTop 0] with n h
      exact (by linarith [one_div_pos.mpr h] : c ≤ c+2*(1/cube n))
    exact (h1.eventually_lt h2 hfc).mono fun _ h => h.le
  let P : ℕ → ℝ × ℝ → Prop := fun n z => c+2*(1/cube n) ≤ z.1 ∧ z.1 ≤ z.2 ∧ f z.1 = 4*ν*s n ∧
    lineCDF f z.2 = 1 - s n^3/2 ∧
      ∀ u ≥ z.2, ∀ y ∈ Icc c z.1, lineCDF f u - lineCDF f y + s n^3 ≤ f y*(u-y)
  have hP (n : ℕ) : ∃ z, 0 < cube n ∧ 0 < s n ∧ 4*ν*s n ≤ f (c+2*(1/cube n)) → P n z := by
    by_cases h : 0 < cube n ∧ 0 < s n ∧ 4*ν*s n ≤ f (c+2*(1/cube n))
    · obtain ⟨d, t, h1⟩ := hT.exists_zone rfl hν h.2.1 (show c ≤ c+2*(1/cube n) by
        linarith [one_div_pos.mpr h.1]) h.2.2
      exact ⟨(d,t), fun _ => h1⟩
    · exact ⟨(0,0), fun h1 => (h h1).elim⟩
  choose z hz using hP
  have hPz : ∀ᶠ n in atTop, P n (z n) := by
    filter_upwards [cube_top.eventually_gt_atTop 0, hs3, hroom] with n h1 h2 h3
    exact hz n ⟨h1, h2.2, h3⟩
  -- the rare event
  have hrare := short_rare hf hFc (t := fun n => (z n).2) hε (by
    filter_upwards [hPz, hs3] with n h1 h2
    rw [h1.2.2.2.1, h2.1])
  have L3 := crude_rare hf hB hfB hε hK (μ := fun n => lineSample f n) (Φ := fun n X => X)
    (fun n => measurable_id) (fun n => Measure.map_id) hrare
  -- the small terms
  have hbc : 0 < b-c := sub_pos.mpr hcb
  have t1 : Tendsto (fun n => cube n^2*ε n^2/(b-c)) atTop (𝓝 0) := by
    simpa using hε.square.div_const (b-c)
  have t2 : Tendsto (fun n => C₁*B*(cube n^2*(1/(n*ε n))^2)) atTop (𝓝 0) := by
    simpa using hε.noise.const_mul (C₁*B)
  have hG := clock_right hf hB hfB c
  have L4 : ∀ᶠ n in atTop, scale n * ∫⁻ X in (Short n c (z n).2)ᶜ, lineErr f (T n X) (Ici b)
      ∂lineSample f n ≤ ENNReal.ofReal (726*(27+119*(C+1)+8*C₂)*ν) := by
    filter_upwards [hPz, hs3, hK, hε.big N₀, hsq, t1.eventually_le_const hν,
      t2.eventually_le_const (by positivity : 0 < ν^3), eventually_ge_atTop 2,
      cube_top.eventually_gt_atTop 0,
      hv0.eventually_le_const hbc] with n ⟨p1, p2, p3, p4, p5⟩ ⟨q1, q2⟩ q3 q4 q5 q6 q7 q8 q9 q10
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    set G := fun x => lineCDF f (max c x)
    let I₁ : (Fin n → ℝ) → ℝ≥0∞ := fun X => ∫⁻ x, rho (near (ε n)) G (times f X) x
    let I₂ : (Fin n → ℝ) → ℝ≥0∞ := fun X => ∫⁻ x, rho (far (1/cube n)) G (times f X) x
    have m1 : ∫⁻ X, I₁ X ∂lineSample f n ≤ ENNReal.ofReal (C₁*B*(1/(n*ε n))^2) := by
      rw [noise_mean hf (near_meas _)]
      exact hnear n q8 _ q4 G B _ hG (by linarith [(lineCDF_mem hf c).1])
    have m2 : ∫⁻ X, I₂ X ∂lineSample f n ≤ ENNReal.ofReal (C₂*((1-lineCDF f c)/(n*(1/cube n)))) := by
      rw [noise_mean hf (far_meas _)]
      exact hfar n q8 _ (by positivity) G B _ hG
    have mm1 : Measurable I₁ := noise_int_measurable hf (near_meas _) G n
    have mm2 : Measurable I₂ := noise_int_measurable hf (far_meas _) G n
    set α := 726*(4*(1/cube n)^2*ν^3 + ε n^2/(b-c) +
      7*(ν*cube n*ε n^2 + ((4*ν*s n)^2+2*ν^3/cube n)/(ν*cube n)))
    have hpt : ∀ᵐ X ∂lineSample f n, X ∈ (Short n c (z n).2)ᶜ → lineErr f (T n X) (Ici b) ≤
        ENNReal.ofReal α + ENNReal.ofReal (726*(1+7/ν))*(I₁ X+I₂ X) := by
      filter_upwards [q3, clean_ae hf G n, ae_lt_top mm1 (m1.trans_lt ENNReal.ofReal_lt_top).ne,
        ae_lt_top mm2 (m2.trans_lt ENNReal.ofReal_lt_top).ne, fine_ae (ε := ε n) (h := 1/cube n) hf G n
          (by rw [← noise_mean hf (near_meas _)]; exact (m1.trans_lt ENNReal.ofReal_lt_top).ne)
          (by rw [← noise_mean hf (far_meas _)]; exact (m2.trans_lt ENNReal.ofReal_lt_top).ne)]
        with X ⟨l, u, r1, r2⟩ r3 r4 r5 r6 r7
      obtain ⟨r8, r9⟩ := short_compl r7 r1
      have key := tail_point (θ := ν) (b := b) hT hB hfB rfl hν q2 q9 hν p1 p2 p3 p4 p5 (by linarith)
        (q1.symm ▸ r2) r8 r9 r3 (q1.symm ▸ r6) rfl rfl
      rw [q1] at key
      exact key (ENNReal.add_ne_top.mpr ⟨r4.ne, r5.ne⟩)
    have hα : 0 ≤ α := by positivity
    have hq0 : 0 ≤ 1-lineCDF f c := by linarith [(lineCDF_mem hf c).2]
    calc _ ≤ scale n * ∫⁻ X in (Short n c (z n).2)ᶜ, (ENNReal.ofReal α +
          ENNReal.ofReal (726*(1+7/ν))*(I₁ X+I₂ X)) ∂lineSample f n :=
          mul_le_mul_right (lintegral_mono_ae ((ae_restrict_iff' (short_measurable _ _ _).compl).mpr hpt)) _
      _ ≤ scale n * ∫⁻ X, (ENNReal.ofReal α +
          ENNReal.ofReal (726*(1+7/ν))*(I₁ X+I₂ X)) ∂lineSample f n :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ ≤ scale n * (ENNReal.ofReal α + ENNReal.ofReal (726*(1+7/ν))*
          (ENNReal.ofReal (C₁*B*(1/(n*ε n))^2) + ENNReal.ofReal (C₂*((1-lineCDF f c)/(n*(1/cube n)))))) := by
          have := line_prob hf n
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left mm1]
          gcongr
      _ = ENNReal.ofReal (cube n^2*(α + 726*(1+7/ν)*(C₁*B*(1/(n*ε n))^2 +
          C₂*((1-lineCDF f c)/(n*(1/cube n)))))) := by
          rw [scale, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hα (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have key := main_terms (C := C+1) (v := cube n) (s := s n) (q := 1-lineCDF f c)
            (e₁ := cube n^2*ε n^2/(b-c)) (e₂ := C₁*B*(cube n^2*(1/(n*ε n))^2))
            (by linarith) hC₂ hν hν1 (by rw [q1]; linarith) hq q6 q7
          refine le_of_eq_of_le ?_ key
          rw [q1]
          have e : cube n^2*((1-lineCDF f c)/(n*(1/cube n))) = 1-lineCDF f c := by
            rw [← cube_pow n]; field_simp
          have e' : cube n^2*(726*(1+7/ν)*(C₁*B*(1/(n*ε n))^2 + C₂*((1-lineCDF f c)/(n*(1/cube n))))) =
              726*(1+7/ν)*(C₁*B*(cube n^2*(1/(n*ε n))^2) + C₂*(1-lineCDF f c)) := by
            calc _ = 726*(1+7/ν)*(C₁*B*(cube n^2*(1/(n*ε n))^2) +
                  C₂*(cube n^2*((1-lineCDF f c)/(n*(1/cube n))))) := by ring
              _ = _ := by rw [e]
          rw [mul_add, e']
          congr 1
          simp only [α]; field_simp; ring
  filter_upwards [L4, (tendsto_order.mp L3).2 _ (ENNReal.ofReal_pos.mpr hν)] with n h1 h2
  rw [← lintegral_add_compl _ (short_measurable n c (z n).2), mul_add]
  calc _ ≤ ENNReal.ofReal ν + ENNReal.ofReal (726*(27+119*(C+1)+8*C₂)*ν) := by
        refine add_le_add (le_trans ?_ h2.le) h1
        exact mul_le_mul_right (lintegral_mono fun X => lintegral_mono_set (subset_univ _)) _
    _ = _ := by
        rw [← ENNReal.ofReal_add hν.le (by positivity)]; congr 1; ring

end OracleCount.StringLine
