import Survey.NoLog
import NoLog.Uncut

/-! # The floor K log n costs a power of log n

The trees of `Survey.flat_rule` cut only intervals with at least K log n observations. On the densities of
`Survey.no_log_upper`, already on those with f ≤ 2, every such rule has a mean loss of at least (log n / n)^(2/3) / 4, and
`noLog` has the rate n^(-2/3). This is Proposition 8 of `oracle/explore/addresses.md` for the floor K log n. The density
depends on n: it has many steps at the height (log n / n)^(1/3). -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Survey
open NoLog SampleTree

variable {lam K p : ℝ} {B : ∀ n, Sample n → Bins}

/-- **Every tree with the floor K log n loses a logarithm**, for every K > 0 and p > 0, whatever it does above the floor. -/
theorem floor_log (hK : 0 < K) (hp : 0 < p) (hB : ∀ n X, ∃ T, FullTree K X T ∧ B n X = treeBins T) :
    ∀ᶠ n : ℕ in atTop, ∃ f, DyadicClass p ((4 + 8/K)^p) f ∧ (∀ x, f x ≤ 2) ∧
      ENNReal.ofReal (1/4 * (Real.log n / n)^(2/3:ℝ)) ≤
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n := by
  have hlim : Tendsto (fun n : ℕ => (Real.log n / n)^(2/3:ℝ)) atTop (nhds 0) := by
    have h := (OracleCount.PrunedTree.FloorTame.log_div_zero).rpow_const (p := 2/3) (.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at h
  filter_upwards [hlim.eventually_lt_const (show 0 < min 1 (2/K) by positivity), eventually_ge_atTop 2] with n hs hn
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos hn1
  set q := Real.log n / n with hq
  have hq0 : 0 < q := by positivity
  set g := q^(1/3:ℝ) with hg
  have g0 : 0 < g := by positivity
  have g2 : g^2 = q^(2/3:ℝ) := by rw [hg, ← Real.rpow_mul_natCast hq0.le]; norm_num
  have g3 : g^3 = q := by rw [hg, ← Real.rpow_mul_natCast hq0.le]; norm_num
  rw [← g2] at hs ⊢
  have g1 : g ≤ 1 := by
    have := hs.le.trans (min_le_left _ _)
    nlinarith
  have hY : 1 ≤ 2/(K*g^2) := by
    have := hs.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hK] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hY one_lt_two
  rw [le_div_iff₀ (by positivity)] at hm1
  rw [div_lt_iff₀ (by positivity)] at hm2
  have hD : 4 + 2*g^2*2^(m+1) ≤ 4 + 8/K := by
    rw [add_le_add_iff_left, le_div_iff₀ hK, pow_succ _ m]; linarith
  have hmean : n * (g/2^(m+1)) ≤ K * Real.log n / 2 := by
    have e : Real.log n = n * g^3 := by rw [g3, hq]; field_simp
    rw [e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    have := mul_le_mul_of_nonneg_left hm2.le (by positivity : 0 ≤ n * g)
    linarith
  refine ⟨pairs g (m+1), ⟨pairs_meas _ _, fun x => (pairs_mem g0.le g1 x).1, ?_, ?_, fun S hS =>
    pairs_rough hp.le g0.le g1 hD hS⟩, fun x => (pairs_mem g0.le g1 x).2, ?_⟩
  · rw [← avg_eq]; exact pairs_avg g0.le g1 m
  · refine (integrable_const ((2:ℝ)^4)).mono' ((pairs_meas _ _).pow_const 4).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨a, b⟩ := pairs_mem (m := m+1) g0.le g1 x
    rw [Real.norm_of_nonneg (by positivity)]; gcongr
  · rw [one_div_mul_eq_div]
    exact floor_loss g0.le g1 (by positivity) hmean fun X =>
      let ⟨T, hT, e⟩ := hB n X
      ⟨T, hT.1, hT.2, e⟩

/-- The same for the rule of `Survey.flat_rule`, with any lam and K > 0. -/
theorem FlatRule.floor_log (hB : FlatRule lam K B) (hK : 0 < K) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∃ f, DyadicClass p ((4 + 8/K)^p) f ∧ (∀ x, f x ≤ 2) ∧
      ENNReal.ofReal (1/4 * (Real.log n / n)^(2/3:ℝ)) ≤
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n :=
  Survey.floor_log hK hp fun n X => let ⟨T, h1, h2, _⟩ := hB n X; ⟨T, h1, h2⟩

end Survey
