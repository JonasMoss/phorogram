module

public import RegularSecond.Values.Scales
public import RegularSecond.Values.Slow

/-! # Goal 4: every value in $[0,2/\sqrt3]$ is a limit point, for one density

For the density of `exists_slope`, $\Phi_n=0$ for some large n and $\Phi_n\ge2/\sqrt3-η$ for others.
As Φ changes slowly, it comes close to everything in between infinitely often. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace Values
open Formula

variable {h : ℝ → ℝ} {n N m : ℕ}

/-- $\Phi_n\le0$ infinitely often. -/
theorem often_low (H : Adm h) (S : Swings h Low) : ∃ᶠ n in atTop, formulaValue (dens h) h n ≤ 0 := by
  have hf := H.unitH1
  have hA := H.energy
  obtain ⟨D, hD, hR⟩ := risk_rough H
  rw [frequently_iff]
  intro U hU'
  have hU : ∀ᶠ n in atTop, n ∈ U := hU'
  obtain ⟨N, n, ⟨p1, p2, p3, p4⟩, hN, -, hn, c1, c2, c3, c4, δ, d0, d1, L⟩ := S.pick H
    (show 0 < 1 / (2 * slopeEnergy h + 2 * D + 1) by positivity)
    (hU.and ((level_window hf (T := 20) (by norm_num)).and ((level_le hf one_pos).and (unitScale_pos hf))))
  refine ⟨n, p1, ?_⟩
  set A := slopeEnergy h
  have hs := scale_pos (by omega : 2 ≤ N)
  have : Nonempty {t : ℝ // 0 ≤ t} := ⟨⟨0, le_rfl⟩⟩
  refine ciSup_le fun ⟨t, ht⟩ => ?_
  change lev (bestCount h n) (levelCount (dens h) h n t) - t ≤ _
  rcases le_or_gt 2 t with h2 | h2
  · linarith [(p3 t ht).2 h2]
  obtain ⟨T, hT, hc⟩ := level_set hf hn t
  have hN0 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hD1 : D / N * scale N ≤ D * scale N := by
    gcongr; exact div_le_self hD.le hN0
  have hsub : T ⊆ {N} := by
    intro m hm
    obtain ⟨m0, m1⟩ := (hT m).mp hm
    have hγ : t * unitScale (dens h) h n ≤ 2 * unitScale (dens h) h n := by gcongr
    have hw := win_of_near c1 m0 hN (p2 m m0 (by linarith))
    rw [Finset.mem_singleton]
    by_contra hne
    have k1 := L m hw hne
    have k2 := (abs_le.mp (hR N n m hN hn c4 hw)).1
    have k3 := (abs_le.mp (hR N n N hN hn c4 ⟨by omega, by simp⟩)).2
    have k4 := unitRisk_le (dens h) n (by omega : 0 < N)
    have k5 : (2 * A + 2 * D + 1) * scale N ≤ scale N / δ := by
      rw [le_div_iff₀ (by positivity)] at d1
      rw [le_div_iff₀ d0]; nlinarith
    linarith
  have h3 := Finset.card_le_card hsub
  rw [hc, Finset.card_singleton] at h3
  have h4 : log (levelCount (dens h) h n t : ℝ) = 0 := by
    interval_cases levelCount (dens h) h n t <;> simp
  rw [lev, h4]; simp [ht]

/-- $\Phi_n\ge2/\sqrt3-η$ infinitely often. -/
theorem often_high (H : Adm h) (S : Swings h High) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ n in atTop, 2 / √3 - η ≤ formulaValue (dens h) h n := by
  have hf := H.unitH1
  have hA := H.energy
  obtain ⟨D, hD, hR⟩ := risk_rough H
  set A := slopeEnergy h
  rw [frequently_iff]
  intro U hU'
  have hU : ∀ᶠ n in atTop, n ∈ U := hU'
  -- the tolerance
  set r := 96 * (1 + D) / A with hr
  have hr0 : 0 < r := by positivity
  set ε := min (1 / 2) (min (η / (4 * r)) (min (η / 16) (exp (-(16 / η))))) with hεd
  have hε : 0 < ε := by positivity
  obtain ⟨N, n, ⟨p1, p2, p3, p4⟩, hN, e0, hn, c1, c2, c3, c4, δ, d0, d1, L⟩ := S.pick H hε
    (hU.and ((level_window hf (T := 20) (by norm_num)).and ((value_facts hf one_pos).and (unitScale_pos hf))))
  refine ⟨n, p1, ?_⟩
  have e1 : ε ≤ 1 / 2 := min_le_left _ _
  have e2 : ε ≤ η / (4 * r) := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ η / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε ≤ exp (-(16 / η)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs := scale_pos (by omega : 2 ≤ N)
  have hN0 : (10:ℝ) ≤ N := by exact_mod_cast hN
  have eN : 1 / (N:ℝ) ≤ ε := by rw [div_le_comm₀ (by linarith) hε]; exact e0
  have hl : 16 / η ≤ log N := by
    rw [le_log_iff_exp_le (by linarith)]
    refine le_trans ?_ e0
    rw [le_div_iff₀ hε]
    calc _ ≤ exp (16 / η) * exp (-(16 / η)) := by gcongr
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  obtain ⟨l, h1, T, hT, h2⟩ := L
  set γ := unitScale (dens h) h n
  set q := (∫ x, dens h x ^ 2) / (n:ℝ)
  have hD1 : D / N * scale N ≤ D * ε * scale N := by
    gcongr
    calc D / N = D * (1 / N) := by ring
      _ ≤ _ := by gcongr
  have hδs : δ * scale N ≤ ε * scale N := by gcongr
  -- the least risk
  have hU2 : l - q - (1 + D) * ε * scale N ≤ unitRisk (dens h) n := by
    refine le_of_forall_pos_le_add fun x hx => ?_
    obtain ⟨m, hm, h3⟩ := exists_risk (dens h) n (show 0 < min x (2 * γ) by positivity)
    have hw := win_of_near c1 hm hN (p2 m hm (h3.trans (by linarith [min_le_right x (2 * γ)])))
    have k1 := h1 m hw
    have k2 := (abs_le.mp (hR N n m hN hn c4 hw)).1
    linarith [min_le_left x (2 * γ)]
  set t := r * ε with htd
  have ht : 0 ≤ t := by positivity
  have hrγ : 2 * ((1 + D) * ε * scale N) ≤ t * γ := by
    calc _ = r * ε * (A / 48 * scale N) := by rw [hr]; field_simp; norm_num
      _ ≤ _ := by gcongr
  have hcount : (N:ℝ) ^ (1 - δ) ≤ levelCount (dens h) h n t := by
    obtain ⟨T', hT', hc⟩ := level_set hf hn t
    rw [← hc]
    refine hT.trans ?_
    exact_mod_cast Finset.card_le_card fun m hm => by
      obtain ⟨hw, h3⟩ := h2 m hm
      refine (hT' m).mpr ⟨hw.1, ?_⟩
      have k2 := (abs_le.mp (hR N n m hN hn c4 hw)).2
      change _ ≤ _ + t * γ
      linarith
  have h5 := p3.2.1 t ht
  refine le_trans ?_ h5
  set b := bestCount h n
  obtain ⟨c5, c6⟩ := abs_le.mp c1
  have hlN : 0 < log (N:ℝ) := lt_of_lt_of_le (by positivity) hl
  have l2 : log b ≤ log N + 1 := by
    have k := log_le_log (by linarith : 0 < b) (show b ≤ 101 / 100 * N by linarith)
    rw [log_mul (by norm_num) (by positivity)] at k
    have := log_le_sub_one_of_pos (show (0:ℝ) < 101 / 100 by norm_num)
    linarith
  have l1 : 0 < log b := log_pos (by linarith)
  have hy : 1 - η / 4 ≤ log (levelCount (dens h) h n t : ℝ) / log b := by
    have k1 : (1 - δ) * log N ≤ log (levelCount (dens h) h n t : ℝ) := by
      rw [← log_rpow (by linarith)]
      exact log_le_log (by positivity) hcount
    rw [le_div_iff₀ l1]
    refine le_trans ?_ k1
    rw [div_le_iff₀ hη] at hl
    rcases le_or_gt (1 - η / 4) 0 with h0 | h0
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - δ) hlN.le]
    · calc _ ≤ (1 - η / 4) * (log N + 1) := by gcongr
        _ ≤ _ := by nlinarith
  have hsq3 : (2 / √3 : ℝ) ^ 2 = 4 / 3 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have h32 : (2 / √3 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ √(3:ℝ) := one_le_sqrt.mpr (by norm_num)
    linarith
  have hlev : 2 / √3 * (1 - η / 4) ≤ lev b (levelCount (dens h) h n t) := by
    rcases le_or_gt (1 - η / 4) 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0).trans (lev_nonneg _ _)
    · apply le_sqrt_of_sq_le
      rw [mul_pow, hsq3]
      have : (1 - η / 4) ^ 2 ≤ 1 - η / 4 := by nlinarith
      linarith
  have ht2 : t ≤ η / 4 := by
    calc t ≤ r * (η / (4 * r)) := by rw [htd]; gcongr
      _ = _ := by field_simp
  have : 2 / √3 * (η / 4) ≤ 2 * (η / 4) := by gcongr
  linarith

/-- A slowly varying sequence is near every value between two that it nearly attains. -/
theorem often_between {x : ℕ → ℝ} {a b c ε : ℝ} (hε : 0 < ε) (hac : a ≤ c) (hcb : c ≤ b)
    (hs : ∀ᶠ n in atTop, |x (n + 1) - x n| ≤ ε) (ha : ∃ᶠ n in atTop, x n ≤ a + ε)
    (hb : ∃ᶠ n in atTop, b - ε ≤ x n) : ∃ᶠ n in atTop, |x n - c| ≤ ε := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hs
  rw [frequently_atTop]
  intro k
  obtain ⟨i, hi, h1⟩ := frequently_atTop.mp ha (max k n₀)
  obtain ⟨j, hj, h2⟩ := frequently_atTop.mp hb i
  by_contra hc
  push Not at hc
  have key : ∀ p, i + p ≤ j → x (i + p) < c - ε := by
    intro p
    induction p with
    | zero =>
      intro _
      have := hc i ((le_max_left _ _).trans hi)
      rw [add_zero]
      rcases lt_abs.mp this with h | h <;> linarith
    | succ p ih =>
      intro hp
      have h3 := ih (by omega)
      have h4 := (abs_le.mp (hn₀ (i + p) (by have := (le_max_right k n₀).trans hi; omega))).2
      have := hc (i + p + 1) (by have := (le_max_left k n₀).trans hi; omega)
      rw [← add_assoc]
      rcases lt_abs.mp this with h | h <;> linarith
  have := key (j - i) (by omega)
  rw [Nat.add_sub_cancel' hj] at this
  linarith

/-- One density for which $\Phi_n$ has all limit points in $[0,2/\sqrt3]$. -/
theorem exists_density : ∃ f f' : ℝ → ℝ, UnitH1 f f' ∧ (∀ x ∈ Icc (0:ℝ) 1, 1 / 2 ≤ f x) ∧
    ∀ c ∈ Icc 0 (2 / √3), ∀ ε > (0:ℝ), ∃ᶠ n in atTop, |formulaValue f f' n - c| ≤ ε := by
  obtain ⟨h, H, S1, S2⟩ := exists_slope
  refine ⟨dens h, h, H.unitH1, H.half_le, fun c hc ε hε => ?_⟩
  exact often_between hε hc.1 hc.2 (value_slow H.unitH1 hε)
    ((often_low H S1).mono fun n hn => by linarith) (often_high H S2 hε)

end Values

/-- **Goal 4.** -/
theorem limit_points_unit : LimitPointsUnit := by
  refine ⟨fun f f' hf c hc => Formula.limit_points_mem hf hc, ?_⟩
  obtain ⟨f, f', hf, hhalf, h⟩ := Values.exists_density
  refine ⟨f, f', hf, hhalf, fun c hc => ?_⟩
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have h1 := Metric.tendsto_nhds.mp (Formula.gain_tendsto hf) (ε / 2) (half_pos hε)
  refine ((h c hc (ε / 2) (half_pos hε)).and_eventually h1).mono fun n ⟨a1, a2⟩ => hsub ?_
  rw [Real.dist_eq, sub_zero] at a2
  rw [Metric.mem_ball, Real.dist_eq]
  have := abs_add_le (unitGain f n / unitScale f f' n - formulaValue f f' n) (formulaValue f f' n - c)
  rw [sub_add_sub_cancel] at this
  linarith

end OracleCount.RegularSecond
