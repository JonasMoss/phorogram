module

public import RegularSecond.Share.Few

/-! # An estimated number of bins on a coarse list has share zero

Theorem 6 of `oracle/notes/regular-ranking.md` on [0,1]. This is not a case of `share_law`. That
rule has noise of the size of the loss noise and chooses among $m_0^{3/4}$ grids. This one chooses
among few grids, and there the loss is close to its mean. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- $n^{-1/12}(\log n)^{1/4}$, the accuracy that is needed for the best number of bins. -/
def plugError (n : ℕ) : ℝ := (n:ℝ) ^ (-(1 / 12) : ℝ) * (log n) ^ (1 / 4 : ℝ)

/-- A coarse list of numbers of bins. It has a member within a factor $1+Cn^{-1/12}$ of every x in
the range of the menu, and only $n^{o(1)}$ members within a factor $1\pm n^{-1/12}(\log n)^{1/4}$. -/
structure CoarseList (S : ℕ → Finset ℕ) : Prop where
  dense : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (n:ℝ) ^ (1 / 3 : ℝ) / log n ≤ x →
    x ≤ (n:ℝ) ^ (1 / 3 : ℝ) * log n → ∃ s ∈ S n, |(s:ℝ) - x| ≤ C * (n:ℝ) ^ (-(1 / 12) : ℝ) * x
  few : ∀ κ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (n:ℝ) ^ (1 / 3 : ℝ) / log n ≤ x →
    x ≤ (n:ℝ) ^ (1 / 3 : ℝ) * log n →
      (((S n).filter fun s : ℕ => |(s:ℝ) - x| ≤ plugError n * x).card : ℝ) ≤ (n:ℝ) ^ κ

variable {f f' : ℝ → ℝ}

namespace Share

theorem log_small {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, log n ≤ c * (n:ℝ) ^ r := by
  have h := ((isLittleO_log_rpow_atTop hr).comp_tendsto tendsto_natCast_atTop_atTop).def hc
  filter_upwards [h, eventually_ge_atTop 1] with n h1 h2
  have : (1:ℝ) ≤ n := by exact_mod_cast h2
  simpa [Real.norm_of_nonneg (log_nonneg this), abs_of_nonneg (log_nonneg this),
    abs_of_nonneg (rpow_nonneg (by linarith : (0:ℝ) ≤ n) r)] using h1

theorem plugError_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, plugError n ≤ ε := by
  filter_upwards [log_small (show 0 < ε ^ 4 by positivity) (by norm_num : (0:ℝ) < 1 / 3),
    eventually_ge_atTop 1] with n h1 h2
  have h3 : (1:ℝ) ≤ n := by exact_mod_cast h2
  have hn : (0:ℝ) < n := by linarith
  have h4 : (log n) ^ (1 / 4 : ℝ) ≤ ε * (n:ℝ) ^ (1 / 12 : ℝ) := by
    refine (rpow_le_rpow (log_nonneg h3) h1 (by norm_num)).trans_eq ?_
    rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul hε.le,
      ← rpow_mul hn.le]
    norm_num
  calc _ ≤ (n:ℝ) ^ (-(1 / 12) : ℝ) * (ε * (n:ℝ) ^ (1 / 12 : ℝ)) := by
        unfold plugError; gcongr
    _ = ε * ((n:ℝ) ^ (-(1 / 12) : ℝ) * (n:ℝ) ^ (1 / 12 : ℝ)) := by ring
    _ = ε := by rw [← rpow_add hn]; norm_num

/-- $n^{-1/12}$ in terms of $m_0$. -/
theorem twelfth (hA : 0 < slopeEnergy f') {n : ℕ} (hn : 0 < n) :
    (n:ℝ) ^ (-(1 / 12) : ℝ) * bestCount f' n ^ (1 / 4 : ℝ) =
      ((slopeEnergy f' / 6) ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [bestCount_eq hA, mul_rpow (by positivity) (by positivity), ← rpow_mul hn'.le,
    mul_left_comm, ← rpow_add hn']
  norm_num

/-- The accuracy is that of the window. -/
theorem plug_window (hA : 0 < slopeEnergy f') {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    plugError n * bestCount f' n ≤ bestCount f' n ^ (3 / 4 + η) := by
  set c := (slopeEnergy f' / 6) ^ (1 / 3 : ℝ)
  have hc : 0 < c := by positivity
  filter_upwards [log_small (show 0 < c ^ (4 * η) / c by positivity)
    (show 0 < 4 * η / 3 by positivity), eventually_ge_atTop 1] with n h1 h2
  have h3 : (1:ℝ) ≤ n := by exact_mod_cast h2
  have hn : (0:ℝ) < n := by linarith
  have hM := bestCount_pos hA h2
  have e := twelfth hA h2
  have e' : bestCount f' n = c * (n:ℝ) ^ (1 / 3 : ℝ) := bestCount_eq hA n
  set M := bestCount f' n
  have h4 : c * log n ≤ M ^ (4 * η) := by
    rw [e', mul_rpow hc.le (by positivity), ← rpow_mul hn.le]
    calc _ ≤ c * (c ^ (4 * η) / c * (n:ℝ) ^ (4 * η / 3)) := by gcongr
      _ = c ^ (4 * η) * (n:ℝ) ^ (4 * η / 3) := by field_simp
      _ = _ := by congr 2; ring
  have h5 : c ^ (1 / 4 : ℝ) * (log n) ^ (1 / 4 : ℝ) ≤ M ^ η := by
    rw [← mul_rpow hc.le (log_nonneg h3)]
    refine (rpow_le_rpow (mul_nonneg hc.le (log_nonneg h3)) h4 (by norm_num)).trans_eq ?_
    rw [← rpow_mul hM.le]; congr 1; ring
  have h6 : M = M ^ (1 / 4 : ℝ) * M ^ (3 / 4 : ℝ) := by rw [← rpow_add hM]; norm_num
  calc plugError n * M = ((n:ℝ) ^ (-(1 / 12) : ℝ) * M ^ (1 / 4 : ℝ)) * (log n) ^ (1 / 4 : ℝ) *
        M ^ (3 / 4 : ℝ) := by nth_rw 1 [h6]; unfold plugError; ring
    _ ≤ M ^ η * M ^ (3 / 4 : ℝ) := by rw [e]; gcongr
    _ = _ := by rw [← rpow_add hM, add_comm]

/-- An error of this size in the number of bins costs $O(\gamma_n)$. -/
theorem plug_cost (hf : UnitH1 f f') : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    plugError n ^ 2 * bestCount f' n / n ≤ C * unitScale f f' n := by
  have hA : 0 < slopeEnergy f' := hf.nonuniform
  set c := (slopeEnergy f' / 6) ^ (1 / 3 : ℝ)
  have hc : 0 < c := by positivity
  have hq : 0 < √(∫ x in (0:ℝ)..1, f x ^ 2) := Noise.l2_pos hf
  set q := √(∫ x in (0:ℝ)..1, f x ^ 2)
  refine ⟨(c ^ (1 / 4 : ℝ)) ^ 2 * 2 / q, by positivity, ?_⟩
  filter_upwards [eventually_log_ge (-12 * log c), eventually_ge_atTop 1] with n h1 h2
  have h3 : (1:ℝ) ≤ n := by exact_mod_cast h2
  have hn : (0:ℝ) < n := by linarith
  have hM := bestCount_pos hA h2
  have e := twelfth hA h2
  have e' : bestCount f' n = c * (n:ℝ) ^ (1 / 3 : ℝ) := bestCount_eq hA n
  change _ ≤ _ * (q * √(bestCount f' n * log (bestCount f' n)) / n)
  set M := bestCount f' n
  have hL := log_nonneg h3
  have h4 : log n ≤ 4 * log M := by
    rw [e', log_mul hc.ne' (by positivity), log_rpow hn]; linarith
  have h5 : √(log n) ≤ 2 * √(log M) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by linarith)]; linarith
  have h6 : M = (M ^ (1 / 4 : ℝ)) ^ 2 * √M := by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hM.le, ← rpow_add hM]; norm_num
  have h7 : ((log n) ^ (1 / 4 : ℝ)) ^ 2 = √(log n) := by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hL]; norm_num
  have h8 : plugError n ^ 2 * M = (c ^ (1 / 4 : ℝ)) ^ 2 * √(log n) * √M := by
    calc _ = ((n:ℝ) ^ (-(1 / 12) : ℝ) * M ^ (1 / 4 : ℝ)) ^ 2 *
          ((log n) ^ (1 / 4 : ℝ)) ^ 2 * √M := by nth_rw 1 [h6]; unfold plugError; ring
      _ = _ := by rw [e, h7]
  rw [h8, Real.sqrt_mul hM.le]
  calc _ ≤ (c ^ (1 / 4 : ℝ)) ^ 2 * (2 * √(log M)) * √M / n := by gcongr
    _ = _ := by field_simp

/-- The number of bins computed from the estimate is as accurate as the estimate. -/
theorem estimate_close (hA : 0 < slopeEnergy f') {n : ℕ} (hn : 0 < n) {A e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1 / 2) (hr : 0 ≤ plugError n) (hr1 : plugError n ≤ 1 / 2)
    (h : |A / slopeEnergy f' - 1| ≤ e / 2 * plugError n) :
    |(A * n / 6) ^ (1 / 3 : ℝ) - bestCount f' n| ≤ e / 2 * plugError n * bestCount f' n := by
  have hM := bestCount_pos hA hn
  have hcube := bestCount_cube hA n
  set M := bestCount f' n
  set y := A / slopeEnergy f' with hy
  have y0 : 0 ≤ y := by
    have : e / 2 * plugError n ≤ 1 / 2 * (1 / 2) := by gcongr; linarith
    linarith [(abs_le.mp h).1]
  have hx : (A * n / 6) ^ (1 / 3 : ℝ) = y ^ (1 / 3 : ℝ) * M := by
    have : A * n / 6 = y * M ^ 3 := by rw [hcube, hy]; field_simp
    rw [this, mul_rpow y0 (by positivity), ← rpow_natCast, ← rpow_mul hM.le]; norm_num
  have hz : |y ^ (1 / 3 : ℝ) - 1| ≤ |y - 1| := by
    have z0 : 0 ≤ y ^ (1 / 3 : ℝ) := by positivity
    have z3 : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by rw [← rpow_natCast, ← rpow_mul y0]; norm_num
    generalize y ^ (1 / 3 : ℝ) = z at z0 z3
    rw [← z3, show z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) by ring, abs_mul]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity)]; linarith [sq_nonneg z]
  rw [hx, show y ^ (1 / 3 : ℝ) * M - M = (y ^ (1 / 3 : ℝ) - 1) * M by ring, abs_mul, abs_of_pos hM]
  gcongr
  exact hz.trans h

/-- Rounding to the list costs less than the allowed error. -/
theorem member_close {n : ℕ} {M x m s e C : ℝ} (he : 0 < e) (hC : 0 < C) (hM : 0 < M)
    (hn : (0:ℝ) < n) (hlog : (4 * C / e) ^ 4 ≤ log n) (hx : |x - M| ≤ M)
    (hxM : |x - M| ≤ e / 2 * plugError n * M) (hs : |s - x| ≤ C * (n:ℝ) ^ (-(1 / 12) : ℝ) * x)
    (hm : |m - x| ≤ |s - x|) : |m - M| ≤ e * plugError n * M := by
  have hlist : C * (n:ℝ) ^ (-(1 / 12) : ℝ) * x ≤ e / 2 * plugError n * M := by
    have k1 : 4 * C / e ≤ (log n) ^ (1 / 4 : ℝ) := by
      have := rpow_le_rpow (by positivity) hlog (by norm_num : (0:ℝ) ≤ 1 / 4)
      rw [← rpow_natCast, ← rpow_mul (by positivity)] at this
      norm_num at this ⊢; exact this
    rw [div_le_iff₀ he] at k1
    have k2 : x ≤ 2 * M := by linarith [(abs_le.mp hx).2]
    calc _ ≤ C * (n:ℝ) ^ (-(1 / 12) : ℝ) * (2 * M) := by gcongr
      _ = (4 * C) * ((n:ℝ) ^ (-(1 / 12) : ℝ) * M) / 2 := by ring
      _ ≤ ((log n) ^ (1 / 4 : ℝ) * e) * ((n:ℝ) ^ (-(1 / 12) : ℝ) * M) / 2 := by gcongr
      _ = _ := by rw [plugError]; ring
  have k2 := abs_add_le (m - x) (x - M)
  rw [show m - x + (x - M) = m - M by ring] at k2
  linarith

end Share

/-- **An estimated number of bins on a coarse list has share zero.** The estimate `A` of
$\int f'^2$ has relative error $o(n^{-1/12}(\log n)^{1/4})$ in probability, and the rule takes a
member of the list closest to $(An/6)^{1/3}$. Then $(R^*-L_{\hat m})/\gamma_n\to0$ in probability. -/
theorem plug_in_share (hf : UnitDensity f f') {S : ℕ → Finset ℕ} (hS : CoarseList S)
    {A : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ}
    (hA : ∀ ε > (0:ℝ), Likely f fun n X => |A X / slopeEnergy f' - 1| ≤ ε * plugError n)
    {ε : ℝ} (hε : 0 < ε) :
    Likely f fun n X => ∀ m ∈ S n,
      (∀ s ∈ S n, |(m:ℝ) - (A X * n / 6) ^ (1 / 3 : ℝ)| ≤ |(s:ℝ) - (A X * n / 6) ^ (1 / 3 : ℝ)|) →
      |(unitRisk f n - lossAt f m X) / unitScale f f' n| ≤ ε := by
  have hE : 0 < slopeEnergy f' := hf.nonuniform
  have hδ : 0 < ε / 5 := by positivity
  obtain ⟨C, hC, hd⟩ := hS.dense
  obtain ⟨D, hD, hcost⟩ := Share.plug_cost hf.toUnitH1
  obtain ⟨C', hC', hR⟩ := hf.risk_expansion
  obtain ⟨B, hB, hnear⟩ := near_error hE hC'
  set e := min (1 / 2) (ε / 5 / (16 * D))
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he2 : 16 * D * e ≤ ε / 5 := by
    have : e ≤ ε / 5 / (16 * D) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨η₀, p0, hη₀⟩ := Share.few_loss hf hδ
  obtain ⟨κ, hκ, hfew⟩ := hη₀ (min η₀ 1 / 2)
    ⟨by positivity, by linarith [min_le_left η₀ 1, show 0 < min η₀ 1 by positivity]⟩
  have hη : 0 < min η₀ 1 / 2 := by positivity
  let T (n : ℕ) : Finset ℕ := (S n).filter fun s : ℕ =>
    |(s:ℝ) - bestCount f' n| ≤ plugError n * bestCount f' n
  set c := (slopeEnergy f' / 6) ^ (1 / 3 : ℝ) with hc'
  have hc : 0 < c := by positivity
  -- numbers within a factor two of m₀ are in the range of the menu
  have range : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x - bestCount f' n| ≤ bestCount f' n / 2 →
      (n:ℝ) ^ (1 / 3 : ℝ) / log n ≤ x ∧ x ≤ (n:ℝ) ^ (1 / 3 : ℝ) * log n := by
    filter_upwards [eventually_log_ge (2 / c), eventually_log_ge (2 * c), eventually_log_ge 1,
      eventually_ge_atTop 1] with n h1 h2 h3 h4 x hx
    have hn : (0:ℝ) < n := by exact_mod_cast h4
    obtain ⟨a1, a2⟩ := abs_le.mp hx
    rw [show bestCount f' n = c * (n:ℝ) ^ (1 / 3 : ℝ) from bestCount_eq hE n] at a1 a2
    set N := (n:ℝ) ^ (1 / 3 : ℝ)
    have hN : 0 < N := by positivity
    constructor
    · rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hc] at h1
      calc N ≤ c * N / 2 * log n := by nlinarith
        _ ≤ _ := by gcongr; linarith
    · nlinarith
  have hT : ∀ᶠ n : ℕ in atTop, T n ⊆ window f' (min η₀ 1 / 2) n ∧
      ((T n).card : ℝ) ≤ bestCount f' n ^ κ := by
    filter_upwards [Share.plug_window hE hη, range, hS.few (κ / 6) (by positivity),
      (tendsto_natCast_rpow (show 0 < κ / 6 by positivity)).eventually_ge_atTop (1 / c ^ κ),
      eventually_ge_atTop 1] with n h1 h2 h3 h4 h5
    have hn : (0:ℝ) < n := by exact_mod_cast h5
    have hM := bestCount_pos hE h5
    refine ⟨fun m hm => mem_window.mpr ((Finset.mem_filter.mp hm).2.trans h1), ?_⟩
    obtain ⟨a1, a2⟩ := h2 (bestCount f' n) (by rw [sub_self, abs_zero]; positivity)
    refine (h3 _ a1 a2).trans ?_
    rw [show bestCount f' n = c * (n:ℝ) ^ (1 / 3 : ℝ) from bestCount_eq hE n,
      mul_rpow hc.le (by positivity), ← rpow_mul hn.le]
    rw [div_le_iff₀ (by positivity)] at h4
    have e1 : (n:ℝ) ^ (1 / 3 * κ) = (n:ℝ) ^ (κ / 6) * (n:ℝ) ^ (κ / 6) := by
      rw [← rpow_add hn]; congr 1; ring
    rw [e1]
    have h6 : 0 < (n:ℝ) ^ (κ / 6) := by positivity
    nlinarith
  refine (((hA (e / 2) (by positivity)).and (hfew T hT)).and (likely_inside hf.toUnitH1)).mono ?_
  filter_upwards [hd, hcost, hnear, range, Share.plugError_small (by norm_num : (0:ℝ) < 1 / 2),
    eventually_log_ge ((4 * C / e) ^ 4), eventually_ge_atTop 1, unitScale_pos hf.toUnitH1,
    small_scale hf.toUnitH1 B hδ, unitRisk_near hf hδ]
    with n b1 b2 b3 b4 b5 b6 b7 hγ b8 b9 X hX m hm hmin
  obtain ⟨⟨x1, x2⟩, x0⟩ := hX
  have hn : (0:ℝ) < n := by exact_mod_cast b7
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast b7
  have hM := bestCount_pos hE b7
  have hr : 0 ≤ plugError n := by
    have := log_nonneg hn1
    unfold plugError; positivity
  have hxM := Share.estimate_close hE b7 he he1 hr b5 x1
  have hrM : 0 ≤ plugError n * bestCount f' n := by positivity
  have her : e * plugError n * bestCount f' n ≤ bestCount f' n / 4 := by
    have := mul_le_mul he1 b5 hr (by norm_num)
    calc _ ≤ 1 / 2 * (1 / 2) * bestCount f' n := by gcongr
      _ = _ := by ring
  obtain ⟨c1, c2⟩ := b4 _ (hxM.trans (by linarith))
  obtain ⟨s, hs, hsx⟩ := b1 _ c1 c2
  have hmM := Share.member_close he hC hM hn b6 (hxM.trans (by linarith)) hxM hsx (hmin s hs)
  set M := bestCount f' n
  set r := plugError n with hr'
  have hclose : CloseTo f' n m := hmM.trans (by linarith)
  have hmT : m ∈ T n := Finset.mem_filter.mpr ⟨hm, hmM.trans (by
    rw [mul_assoc]; exact mul_le_of_le_one_left hrM (by linarith))⟩
  have hm0 := hclose.pos hE b7
  -- the loss
  have g1 := (gap_near hE b7 hclose).2
  have g2 : gap f' n m ≤ ε / 5 * unitScale f f' n := by
    have k1 : ((m:ℝ) - M) ^ 2 ≤ (e * r * M) ^ 2 := by
      rw [← sq_abs]; gcongr
    calc _ ≤ 4 * (e * r * M) ^ 2 / (M * n) := g1.trans (by gcongr)
      _ = 4 * e ^ 2 * (r ^ 2 * M / n) := by field_simp
      _ ≤ 4 * e ^ 2 * (D * unitScale f f' n) := by gcongr
      _ = (4 * D * e) * e * unitScale f f' n := by ring
      _ ≤ _ := by
        gcongr
        have : 0 < D * e := by positivity
        nlinarith
  have g0 := gap_nonneg hE b7 (Nat.cast_pos.mpr hm0 : (0:ℝ) < m)
  have R1 := abs_le.mp (hR n m b7 hm0)
  have R2 := b3 m hclose
  have R3 : (0:ℝ) ≤ (n:ℝ) ^ (-(7 / 8) : ℝ) := by positivity
  have U := abs_le.mp b9
  have V := abs_le.mp (x2 m hmT)
  have em : smoothRisk f' n m = floorRisk f' n + gap f' n m := by rw [gap]; ring
  rw [abs_div, abs_of_pos hγ, div_le_iff₀ hγ, lossAt_split hf.toUnitH1 hm0 b7 x0, abs_le]
  rw [em] at R1
  constructor <;> linarith

end OracleCount.RegularSecond
