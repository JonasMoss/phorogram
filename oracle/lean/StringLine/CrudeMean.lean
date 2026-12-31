module

public import StringLine.Sample
public import TautString.ErrorBound
public import TautString.Risk

/-! # A bound for the loss on rare events

`crude_mean`: on an event E the mean loss of the slope and of the histogram is at most
C (P(E) + 1/(nε)²). So an event with probability o(n^{-2/3}) can be neglected. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B ε l u : ℝ} {k : Bool} {T : ℝ → ℝ}

/-- T is the slope (k = false) or the histogram (k = true) of a taut path for X on [l,u]. -/
def Kind (X : Fin n → ℝ) (ε : ℝ) (k : Bool) (l u : ℝ) (T : ℝ → ℝ) : Prop :=
  ∃ s H S m t w, Drawn (upCdf X) (loCdf X) ε l u s H S m t w ∧ T = cond k H s

theorem Kind.or (h : Kind X ε k l u T) : ∃ s H S m t w,
    Drawn (upCdf X) (loCdf X) ε l u s H S m t w ∧ (T = s ∨ T = H) := by
  obtain ⟨s, H, S, m, t, w, h1, h2⟩ := h
  refine ⟨s, H, S, m, t, w, h1, ?_⟩
  cases k
  · exact .inl h2
  · exact .inr h2

/-- The loss on the line. -/
def lineErr (f T : ℝ → ℝ) (K : Set ℝ) : ℝ≥0∞ := ∫⁻ x in K, ENNReal.ofReal ((T x - f x)^2)

theorem sq_int (hf : SquareDensity f) (hB0 : 0 < B) (hB : ∀ x, f x ≤ B) :
    ∫⁻ x, ENNReal.ofReal (f x^2) ≤ ENNReal.ofReal B := by
  calc ∫⁻ x, ENNReal.ofReal (f x^2) ≤ ∫⁻ x, ENNReal.ofReal B * ENNReal.ofReal (f x) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hB0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sq]; exact mul_le_mul_of_nonneg_right (hB x) (hf.nonneg x)
    _ = ENNReal.ofReal B := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg), hf.total,
          ENNReal.ofReal_one, mul_one]

/-- **A bound for the loss**, whose variable part has a small mean. -/
theorem crude_mean : ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧ ∀ (f : ℝ → ℝ) (B : ℝ), SquareDensity f → 0 < B →
    (∀ x, f x ≤ B) → ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, N₀ ≤ n*ε → ε ≤ 1 → ∀ (k : Bool) (T : (Fin n → ℝ) → ℝ → ℝ),
    (∀ᵐ X ∂lineSample f n, ∃ l u, Within X l u ∧ Kind X ε k l u (T X)) →
    ∃ P : (Fin n → ℝ) → ℝ≥0∞, Measurable P ∧
      ∫⁻ X, P X ∂lineSample f n ≤ ENNReal.ofReal (C*B*(1/(n*ε))^2) ∧
      ∀ᵐ X ∂lineSample f n, lineErr f (T X) univ ≤ ENNReal.ofReal (10*B) + P X := by
  obtain ⟨C, N₀, hC, hN, h1⟩ := near_mean
  obtain ⟨C', hC', h2⟩ := far_mean
  refine ⟨2*C, N₀, by positivity, hN, fun f B hf hB0 hB n hn ε hε hε1 k T hT => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hε0 : 0 < ε := pos_of_mul_pos_right (by linarith : 0 < n*ε) hn0.le
  have hG := clock_all hf hB0 hB
  have h3 := h1 n hn ε hε _ _ _ hG le_rfl
  have h4 := h2 n hn 1 one_pos _ _ _ hG
  have key : ∀ᵐ X ∂lineSample f n, lineErr f (T X) univ ≤
      ENNReal.ofReal (10*B) + 2 * ∫⁻ x, rho (near ε) (lineCDF f) (times f X) x := by
    filter_upwards [hT, clean_ae hf (lineCDF f) n, fine_ae (ε := ε) (h := 1) hf (lineCDF f) n
      (h3.trans_lt ENNReal.ofReal_lt_top).ne (h4.trans_lt ENNReal.ofReal_lt_top).ne] with X hX hc hA
    obtain ⟨l, u, hW, hX⟩ := hX
    obtain ⟨s, H, S, m, t, w, hD, hT⟩ := hX.or
    have hE := sample_env (ε := ε) (h := 1) hf hG (J := univ) (fun _ _ => rfl) hε0 hc
    have g1 := hD.square hE hB0.le (fun y z h => lineCDF_lip hf hB h) hε1
      (upCdf_high (by omega) fun i => (hW i).2) (loCdf_low fun i => (hW i).1) hA hT
    have g2 : ∫⁻ x, ENNReal.ofReal (nearR ε (lineCDF f) (times f X) x ^ 2) ≤
        ∫⁻ x, rho (near ε) (lineCDF f) (times f X) x := lintegral_mono fun x => root_sq_le _
    have hfm : AEMeasurable (fun x => 2*ENNReal.ofReal (f x^2)) :=
      ((hf.integrable.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal).const_mul 2
    rw [lineErr, setLIntegral_univ]
    calc ∫⁻ x, ENNReal.ofReal ((T X x - f x)^2) ≤
        ∫⁻ x, (2*ENNReal.ofReal (T X x^2) + 2*ENNReal.ofReal (f x^2)) := by
          refine lintegral_mono fun x => ?_
          rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (T X x + f x)])
      _ = 2*(∫⁻ x, ENNReal.ofReal (T X x^2)) + 2*∫⁻ x, ENNReal.ofReal (f x^2) := by
          rw [lintegral_add_right' _ hfm, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2*(ENNReal.ofReal (4*B) + ∫⁻ x, rho (near ε) (lineCDF f) (times f X) x) +
          2*ENNReal.ofReal B := by
          gcongr
          · exact g1.trans (by gcongr)
          · exact sq_int hf hB0 hB
      _ = _ := by
          have e : ENNReal.ofReal (10*B) = 2*ENNReal.ofReal (4*B) + 2*ENNReal.ofReal B := by
            rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
          rw [e]; ring
  refine ⟨_, (noise_int_measurable hf (near_meas ε) _ n).const_mul 2, ?_, key⟩
  rw [lintegral_const_mul' _ _ (by norm_num)]
  refine (mul_le_mul_right ((noise_mean hf (near_meas ε) _ n).trans_le h3) 2).trans_eq ?_
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
  congr 1; ring

/-! ### Rates -/

/-- The factor n^{2/3}. -/
def scale (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (cube n^2)

/-- What we use of a radius. -/
structure Rates (ε : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < ε n
  one : ∀ᶠ n in atTop, ε n ≤ 1
  zero : Tendsto ε atTop (𝓝 0)
  big : ∀ N : ℝ, ∀ᶠ n : ℕ in atTop, N ≤ n*ε n
  noise : Tendsto (fun n => cube n^2*(1/(n*ε n))^2) atTop (𝓝 0)
  sq : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, cube n^3*ε n^2 ≤ c
  square : Tendsto (fun n => cube n^2*ε n^2) atTop (𝓝 0)

theorem cube_top : Tendsto cube atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

theorem cube_pow (n : ℕ) : cube n^3 = n := by
  rw [cube, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num

theorem _root_.OracleCount.TautString.Radius.rates {ε : ℕ → ℝ} (hε : Radius ε) : Rates ε := by
  have h1 : Tendsto (fun n => cube n^2*ε n) atTop atTop := by simpa only [cube_sq] using hε.large
  have hbig : Tendsto (fun n : ℕ => n*ε n) atTop atTop := by
    refine (cube_top.atTop_mul_atTop₀ h1).congr fun n => ?_
    rw [← mul_assoc, show cube n*cube n^2 = cube n^3 by ring, cube_pow]
  have h2 := cube_top.eventually_gt_atTop 0
  have h3 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, cube n^3*ε n^2 ≤ c := by
    obtain ⟨c, hc⟩ := hε.small
    refine ⟨c^2+1, by positivity, ?_⟩
    filter_upwards [hc, h1.eventually_ge_atTop 0, h2, eventually_gt_atTop 0] with n g1 g2 g3 g4
    have g5 : 0 ≤ ε n := nonneg_of_mul_nonneg_right g2 (by positivity)
    have g6 : (0:ℝ) < n := by exact_mod_cast g4
    have g7 : ((n:ℝ)^(-(1/2):ℝ))^2 = 1/n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul g6.le]; norm_num [Real.rpow_neg_one]
    have g8 : ε n^2 ≤ (c*(n:ℝ)^(-(1/2):ℝ))^2 := by gcongr
    rw [mul_pow, g7] at g8
    rw [cube_pow]
    calc n*ε n^2 ≤ n*(c^2*(1/n)) := by gcongr
      _ = c^2 := by field_simp
      _ ≤ _ := by linarith
  have h4 : Tendsto ε atTop (𝓝 0) := (hε.basic.choose_spec.2.1).mono_right nhdsWithin_le_nhds
  refine ⟨?_, h4.eventually_le_const one_pos, h4, hbig.eventually_ge_atTop, ?_, h3, ?_⟩
  · filter_upwards [hbig.eventually_gt_atTop 0] with n h
    exact pos_of_mul_pos_right h n.cast_nonneg
  · refine (h1.inv_tendsto_atTop.pow 2).congr' ?_ |>.trans (by norm_num)
    filter_upwards [h2, h1.eventually_gt_atTop 0] with n g1 g2
    have g3 : 0 < ε n := pos_of_mul_pos_right g2 (by positivity)
    simp only [Pi.inv_apply]
    rw [← cube_pow]; field_simp
  · obtain ⟨c, hc, h3⟩ := h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (cube_top.const_div_atTop c) (.of_forall fun n => by positivity) ?_
    filter_upwards [h3, h2] with n g1 g2
    rw [le_div_iff₀ g2]; linarith

/-- **Rare events can be neglected.** The sample may be a function Φ of another one with law μ, and the
event may depend on the latter. -/
theorem crude_rare (hf : SquareDensity f) (hB0 : 0 < B) (hB : ∀ x, f x ≤ B) {ε : ℕ → ℝ}
    (hε : Rates ε) {k : Bool} {T : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hT : ∀ᶠ n in atTop,
      ∀ᵐ X ∂lineSample f n, ∃ l u, Within X l u ∧ Kind X (ε n) k l u (T n X))
    {μ : (n : ℕ) → Measure (Fin n → ℝ)} {Φ : (n : ℕ) → (Fin n → ℝ) → Fin n → ℝ}
    (hΦ : ∀ n, Measurable (Φ n)) (hμ : ∀ n, (μ n).map (Φ n) = lineSample f n)
    {W : (n : ℕ) → Set (Fin n → ℝ)} (hW : Tendsto (fun n => scale n * μ n (W n)) atTop (𝓝 0)) :
    Tendsto (fun n => scale n * ∫⁻ X in W n, lineErr f (T n (Φ n X)) univ ∂μ n) atTop (𝓝 0) := by
  obtain ⟨C, N₀, hC, hN, h1⟩ := crude_mean
  have h2 : Tendsto (fun n => ENNReal.ofReal (10*B) * (scale n * μ n (W n)) +
      ENNReal.ofReal (C*B*(cube n^2*(1/(n*ε n))^2))) atTop (𝓝 0) := by
    have g1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (10*B)) hW (.inr ENNReal.ofReal_ne_top)
    have g2 := ENNReal.tendsto_ofReal (hε.noise.const_mul (C*B))
    simpa using g1.add g2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (.of_forall fun _ => zero_le)
    ?_
  filter_upwards [hT, hε.big N₀, hε.one, eventually_ge_atTop 2] with n g1 g2 g3 g4
  obtain ⟨P, p1, p2, p3⟩ := h1 f B hf hB0 hB n g4 (ε n) g2 g3 k (T n) g1
  rw [← hμ n] at p2 p3
  replace p3 := ae_of_ae_map (hΦ n).aemeasurable p3
  rw [lintegral_map p1 (hΦ n)] at p2
  have e : ENNReal.ofReal (C*B*(cube n^2*(1/(n*ε n))^2)) =
      scale n * ENNReal.ofReal (C*B*(1/(n*ε n))^2) := by
    rw [scale, ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  calc _ ≤ scale n * ∫⁻ X in W n, (ENNReal.ofReal (10*B) + P (Φ n X)) ∂μ n :=
        mul_le_mul_right (lintegral_mono_ae (ae_restrict_of_ae p3)) _
    _ ≤ scale n * (ENNReal.ofReal (10*B) * μ n (W n) + ENNReal.ofReal (C*B*(1/(n*ε n))^2)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
        exact mul_le_mul_right (add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans p2)) _
    _ = _ := by rw [e]; ring

end OracleCount.StringLine
