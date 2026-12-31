import ScanCount.Main

/-! # The least mean loss at two sample sizes with the same least width

Far below n^(-1/3) the mean loss of k bins, in units of 1/d², is read off at a price that is nearly
the best one for k/d. When d is nearly the same for two sample sizes, one price serves both. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber CountCurve
open Penalised.Extreme.Fast (Dense)

variable {f g : ℝ → ℝ} {c₁ F K : ℝ} {u : ℕ → ℝ}

theorem lo_mean {n : ℕ} {x d : ℝ} (hd : 0 < d) (c : ∀ k : Numbers x, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (k : Numbers x) : ∫ X, lo f d c k X ∂sampleLaw f n = d^2*∫ X, listLoss f c k X ∂sampleLaw f n := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [lo, ShortBins.los]; field_simp

/-- The mean loss at a price that is nearly the best one. -/
theorem mean_price (h₀ : H1Density f) (h : Reg (ext f) g c₁ F K) (hu : Dense u) {δ M ε : ℝ} (hδ : 0 < δ)
    (hM : δ ≤ M) (hε : 0 < ε) : ∃ P, F ≤ P ∧ ∃ η > 0, η ≤ ε ∧ ∀ᶠ n : ℕ in atTop, ∀ x, x = u n →
      ∀ (τ : ℝ) (c : ∀ k : Numbers x, (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits x τ c → dd u n^2*τ ≤ η →
      ∀ k : Numbers x, δ ≤ ((k:ℕ):ℝ)/dd u n → ((k:ℕ):ℝ)/dd u n ≤ M → ∀ p, F ≤ 2*p → p ≤ P →
        val (ext f) g F P (((k:ℕ):ℝ)/dd u n) - η < curve (ext f) g p - p*(((k:ℕ):ℝ)/dd u n) →
        |dd u n^2*(∫ X, listLoss f c k X ∂sampleLaw f n) -
          (2*(curve (ext f) g p/3) - val (ext f) g F P (((k:ℕ):ℝ)/dd u n))| ≤ 2*ε := by
  obtain ⟨P, hP, η, hη, hηε, hn⟩ := h.moderate_price hu hδ hM hε
  have hfacts := h.facts hu F (show (0:ℝ) < 1/4 by norm_num)
  simp only [ext_law h₀] at hn hfacts
  refine ⟨P, hP, η, hη, hηε, ?_⟩
  filter_upwards [hn, hfacts, (dd_top hu).eventually_ge_atTop 1, hu.positive, wide_enough hu 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1, eventually_gt_atTop 0]
    with n ⟨Z, Z0, Zi, Zm, hZ⟩ ⟨Y, Y0, Yi, Ym, hY⟩ hd hw0 b1 b2 hn0
  rintro x rfl τ c hc hτ k k1 k2 p p1 p2 p3
  have hprob := sampleLaw_prob h₀ n
  change 1 ≤ Real.log n at b2
  have S : Stage f g c₁ F K F (1/4) (dd u n) (u n) n Y := ⟨h₀, h, by norm_num, le_rfl, hn0, hw0, hd,
    by rw [div_le_iff₀ hw0]; linarith, Y0, Yi, Ym, hY⟩
  set d := dd u n
  set t := 2*(curve (ext f) g p/3) - val (ext f) g F P (((k:ℕ):ℝ)/d)
  rw [← lo_mean S.d_pos]
  have hpt : ∀ᵐ X ∂sampleLaw f n, |lo f d c k X - t| ≤ ε + Z X := by
    filter_upwards [hZ] with X hZ
    obtain ⟨l, l1, l2, _, l4⟩ := S.list hc k X
    have := (hZ τ l hτ l1 (by rw [l2]; exact k1) (by rw [l2]; exact k2) p p1 p2 (by rw [l2]; exact p3)).2
    rw [l2] at this
    rw [l4]; exact this
  have h1 : |∫ X, (lo f d c k X - t) ∂sampleLaw f n| ≤ ∫ X, (ε + Z X) ∂sampleLaw f n :=
    norm_integral_le_of_norm_le (f := fun X => lo f d c k X - t) ((integrable_const ε).add Zi) hpt
  rw [integral_sub (S.lo_int hc k) (integrable_const t), integral_add (integrable_const ε) Zi] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  linarith

/-- The value of the price problem changes slowly with the number of bins. -/
theorem val_near (h : Reg f g c₁ F K) {P κ κ' : ℝ} (hP : F ≤ P) (h1 : 0 ≤ κ) (h2 : 0 ≤ κ') :
    val f g F P κ' ≤ val f g F P κ + P*|κ-κ'| := by
  have hF := h.F_pos
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨p, p1, p2, p3⟩ := (h.val_spec hP h2).2 e he
  have h3 := (h.val_spec hP h1).1 p p1 p2
  have h4 : p*(κ-κ') ≤ P*|κ-κ'| := by
    have : p*(κ-κ') ≤ p*|κ-κ'| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
    exact this.trans (mul_le_mul_of_nonneg_right p2 (abs_nonneg _))
  linarith

/-- **Two sample sizes.** With the same least width and nearly the same unit d the mean of the least
loss, in units of 1/d², is nearly the same. -/
theorem two_sizes (h₀ : H1Density f) (h : Reg (ext f) g c₁ F K) (hu : Dense u) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∃ ε₁ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ b ≥ N₀, ∀ x, x = u n → x = u b →
      |dd u b/dd u n - 1| ≤ ρ → ∀ (τ : ℝ) (c : ∀ k : Numbers x, (Fin n → ℝ) → Fin (k + 1) → ℝ)
      (a : ∀ k : Numbers x, (Fin b → ℝ) → Fin (k + 1) → ℝ), Fits x τ c → Fits x τ a →
      dd u n^2*τ ≤ ε₁ → dd u b^2*τ ≤ ε₁ →
      dd u b^2*meanHindsight f a ≤ dd u n^2*meanHindsight f c + ε := by
  have hF := h.F_pos
  obtain ⟨m₀, _, C, δ, hδ, M, hM, H⟩ := select_count h₀ h hu
  have hM0 : 0 < M := lt_of_lt_of_le hδ hM
  obtain ⟨ε₂, hε₂, h1⟩ := H (ε/8) (by positivity)
  obtain ⟨P, hP, η, hη, hηε, h2⟩ := mean_price h₀ h hu (δ := δ/2) (M := 2*M) (half_pos hδ) (by linarith)
    (show 0 < ε/8 by positivity)
  have hP0 : 0 < P := by linarith
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp (h1.and (h2.and ((dd_top hu).eventually_gt_atTop 0 |>.and
    (hu.scales.identity))))
  refine ⟨min (1/2) (η/(8*P*M)), by positivity, min ε₂ η, by positivity, N₀, ?_⟩
  rintro n hn b hb x rfl hxb hr τ c a hc ha hτ hτ'
  obtain ⟨⟨s, _, k, k1, k2, g1⟩, g2, hd, hw0, hw1, _⟩ := hN n hn
  obtain ⟨-, g3, hd', _⟩ := hN b hb
  obtain ⟨a1, _, a2, _⟩ := g1 τ c hc (hτ.trans (min_le_left _ _))
  rw [lo_mean hd] at a1
  change s - ε/8 ≤ dd u n^2*meanHindsight f c at a2
  set d := dd u n
  set d' := dd u b
  set κ := ((k:ℕ):ℝ)/d with hκ
  have r1 := hr.trans (min_le_left _ _)
  have r2 := hr.trans (min_le_right _ _)
  set r := d'/d with hrd
  have r3 := abs_le.mp r1
  have hκ0 : 0 < κ := hδ.trans_le k1
  have eκ : ((k:ℕ):ℝ)/d' = κ/r := by rw [hκ, hrd]; field_simp
  have hr0 : 0 < r := by positivity
  have hclose : |κ - κ/r| ≤ 2*M*|r-1| := by
    have : κ - κ/r = κ*(r-1)/r := by field_simp
    rw [this, abs_div, abs_mul, abs_of_pos hκ0, abs_of_pos hr0, div_le_iff₀ hr0]
    have h5 : κ*|r-1| ≤ M*|r-1| := by gcongr
    have h6 : 0 ≤ M*|r-1| := by positivity
    nlinarith
  have hc2 : P*|κ - κ/r| ≤ η/4 := by
    calc _ ≤ P*(2*M*(η/(8*P*M))) := by gcongr; exact hclose.trans (by gcongr)
      _ = η/4 := by field_simp; norm_num
  have q1 : δ/2 ≤ κ/r := by
    rw [le_div_iff₀ hr0]; nlinarith
  have q2 : κ/r ≤ 2*M := by
    rw [div_le_iff₀ hr0]; nlinarith
  obtain ⟨p, p1, p2, p3⟩ := (h.val_spec hP hκ0.le).2 (η/2) (half_pos hη)
  have v1 := val_near h hP hκ0.le (by positivity : 0 ≤ κ/r)
  have v2 := val_near h hP (by positivity : 0 ≤ κ/r) hκ0.le
  rw [abs_sub_comm] at v2
  have p4 : p*(κ/r-κ) ≤ P*|κ-κ/r| := by
    rw [abs_sub_comm]
    have : p*(κ/r-κ) ≤ p*|κ/r-κ| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
    exact this.trans (mul_le_mul_of_nonneg_right p2 (abs_nonneg _))
  have b1 := g2 _ rfl τ c hc (hτ.trans (min_le_right _ _)) k (by linarith) (by linarith) p p1 p2 (by linarith)
  have b2 := g3 _ hxb τ a ha (hτ'.trans (min_le_right _ _)) k (by rw [eκ]; exact q1) (by rw [eκ]; exact q2)
    p p1 p2 (by rw [eκ]; linarith)
  rw [eκ] at b2
  have b3 : meanHindsight f a ≤ ∫ X, listLoss f a k X ∂sampleLaw f b := by
    refine integral_mono (ShortBins.hind_int h₀ hw0 hw1 ha) ?_ fun X => hindsight_le X k
    have := ShortBins.los_int h₀ hw0 one_pos ha k
    have e : ShortBins.los f 1 a k = listLoss f a k := by funext X; simp [ShortBins.los]
    rwa [e] at this
  have b4 := mul_le_mul_of_nonneg_left b3 (sq_nonneg d')
  have b1 := abs_le.mp b1
  have b2 := abs_le.mp b2
  linarith [b1.1, b2.2]

end OracleCount.ScanCount
