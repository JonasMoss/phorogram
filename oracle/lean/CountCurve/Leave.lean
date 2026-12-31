import CountCurve.TopMean
import CountCurve.Main
import CountCurve.HalvesExists

/-! # Hindsight and the perfect correction against the largest number of bins -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ}

/-- A number of bins between z/2 and z times 1/w. -/
theorem exists_part {w z : ℝ} (hw : 0 < w) (hz : z ≤ 1) (h : w ≤ z/2) :
    ∃ k : Numbers w, z/2 ≤ k*w ∧ k*w ≤ z := by
  have h1 : (⌊z/w⌋₊:ℝ) ≤ z/w := Nat.floor_le (div_nonneg (by linarith) hw.le)
  have h2 : z/w < ⌊z/w⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hw] at h1
  rw [div_lt_iff₀ hw] at h2
  have h3 : 0 < ⌊z/w⌋₊ := by
    rcases Nat.eq_zero_or_pos ⌊z/w⌋₊ with h0 | h0
    · rw [h0] at h2; simp at h2; linarith
    · exact h0
  exact ⟨⟨⌊z/w⌋₊, h3, h1.trans hz⟩, by change z/2 ≤ (⌊z/w⌋₊:ℝ)*w; linarith, h1⟩

/-- **The mean loss of equal bins.** With T = ⌊1/w⌋ equal bins it is
(1 + c³/12 ∫ f'^2)/(n w) to first order. -/
theorem even_mean (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => n*w n*∫ X, histLoss f X (cutBins (evenCuts ⌊1/w n⌋₊)) ∂sampleLaw f n)
      atTop (𝓝 (packedLoss f c)) := by
  have hwin := width_window hc (show (0:ℝ) < 1/2 by norm_num) hw
  have up : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*upWidth (w n)) atTop (𝓝 c) :=
    close_width hc hw (hwin.mono fun n hn => (up_facts hn.2.1 hn.2.2.1).2.2.1)
  have key : Tendsto (fun n : ℕ => n*upWidth (w n)*∫ X, histLoss f X
      (cutBins (evenCuts ⌊1/w n⌋₊)) ∂sampleLaw f n) atTop (𝓝 (packedLoss f c)) := by
    refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
    obtain ⟨ρ, κ, hρ, hκ, H⟩ := top_mean h hne hc up (half_pos hε)
    refine eventually_atTop.mp ?_ |>.imp fun N hN n hn => hN n hn.le
    filter_upwards [H, hwin, width_window hc one_pos up] with n h1 h2 h3
    obtain ⟨n2, hpos, -⟩ := h3
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h4 := (up_facts h2.2.1 h2.2.2.1).2.2.2.1
    have hτ : 0 < κ/(n*upWidth (w n)) := by positivity
    choose d hd hd' using fun k : Numbers (upWidth (w n)) =>
      exists_nearBest n hpos k.2.1 k.2.2 hτ
    have T0 : 0 < ⌊1/w n⌋₊ := by
      rcases Nat.eq_zero_or_pos ⌊1/w n⌋₊ with h | h
      · rw [h] at h4; simp at h4
      · exact h
    let l : Numbers (upWidth (w n)) := ⟨⌊1/w n⌋₊, T0, h4.le⟩
    have el : listLoss f d l = fun X => histLoss f X (cutBins (evenCuts ⌊1/w n⌋₊)) := by
      funext X
      have : d l X = evenCuts ⌊1/w n⌋₊ := even_unique (k := ⌊1/w n⌋₊) T0 h4 (hd' l X).wide
      change histLoss f X (cutBins (d l X)) = _
      rw [this]
    have h5 := h1 _ d ⟨hd, hd'⟩ hτ.le (by field_simp; exact le_rfl) l (by
      change 1-ρ ≤ (⌊1/w n⌋₊:ℝ)*upWidth (w n); rw [h4]; linarith)
    rw [el] at h5
    rw [Real.dist_eq]; linarith
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n/((n:ℝ)^(1/3:ℝ)*upWidth (w n))) atTop (𝓝 1) := by
    have := hw.div up hc.ne'
    rwa [div_self hc.ne'] at this
  have := hr.mul key
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [width_window hc one_pos up] with n h3
  obtain ⟨n2, hpos, -⟩ := h3
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have : (n:ℝ)^(1/3:ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
  field_simp

section rows
variable {c : ℝ} {w τ : ℕ → ℝ}
  {d : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ} {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}

/-- **A choice that matches hindsight is never worse than equal bins of width w**, to first
order. -/
theorem match_le_even (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0)) (hd : ∀ n, Fits (w n) (τ n) (d n))
    (hK : ∀ n k, MeasurableSet {X | K n X = k})
    (hr : Tendsto (fun n => (∫ X, listLoss f (d n) (K n X) X ∂sampleLaw f n) /
      ∫ X, hindsight f (d n) X ∂sampleLaw f n) atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, n*w n*∫ X, listLoss f (d n) (K n X) X ∂sampleLaw f n ≤
      (1+ε)*(n*w n*∫ X, histLoss f X (cutBins (evenCuts ⌊1/w n⌋₊)) ∂sampleLaw f n) := by
  have hp := packed_ge f hc
  let e := min (ε/8) (1/8)
  have he : 0 < e := by positivity
  have he1 : e ≤ ε/8 := min_le_left _ _
  have he2 : e ≤ 1/8 := min_le_right _ _
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  obtain ⟨ρ, κ, hρ, hκ, H⟩ := top_mean h hne hc hw he
  filter_upwards [H, width_window hc (show 0 < min (min ρ 1/2) w₀ by positivity) hw,
    hτ0.eventually (gt_mem_nhds hκ), hr.eventually (gt_mem_nhds (show 1 < 1+e by linarith)),
    (even_mean h hne hc hw).eventually (lt_mem_nhds (show packedLoss f c - e < packedLoss f c by
      linarith))] with n h1 h2 h3 h4 h5
  obtain ⟨n2, hpos, hle, hone, -⟩ := h2
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  have w3 : w n ≤ ρ/2 := w1.trans (by have := min_le_left ρ 1; linarith)
  have w4 : w n ≤ 1/2 := w1.trans (by have := min_le_right ρ 1; linarith)
  obtain ⟨k, hk, -⟩ : ∃ k : Numbers (w n), 1-ρ ≤ k*w n ∧ True := by
    have u := up_facts hpos w4
    have t1 : (⌊1/w n⌋₊:ℝ) ≤ 1/w n := Nat.floor_le (by positivity)
    have t2 : 1/w n < ⌊1/w n⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hpos] at t1
    rw [div_lt_iff₀ hpos] at t2
    have t3 : 0 < ⌊1/w n⌋₊ := by
      rcases Nat.eq_zero_or_pos ⌊1/w n⌋₊ with h0 | h0
      · rw [h0] at t2; simp at t2; linarith
      · exact h0
    exact ⟨⟨⌊1/w n⌋₊, t3, t1⟩, by change 1-ρ ≤ (⌊1/w n⌋₊:ℝ)*w n; linarith, trivial⟩
  have h6 := (abs_le.mp (h1 _ _ (hd n) (hτ n) h3.le k hk)).2
  obtain ⟨R, Z, H'⟩ := hctl n n2 (w n) hpos w2 hone
  have hs0 : 0 < n*w n := zero_lt_one.trans_le hone
  obtain ⟨-, i2⟩ := H'.choice_int h.h1 hpos hC ha (hd n) (hK n) (hτ n)
  have h7 := mul_le_mul_of_nonneg_left (integral_mono i2 (H'.loss_int h.h1 hpos hC (hd n) k)
    fun X => hindsight_le X k) hs0.le
  have hH : 0 < ∫ X, hindsight f (d n) X ∂sampleLaw f n :=
    (mul_pos ha (pow_pos hpos 2)).trans_le
      (H'.hindsight_ge h.h1 hpos hC ha (hd n) (hK n) (hτ n)).1
  rw [div_lt_iff₀ hH] at h4
  have h8 := mul_le_mul_of_nonneg_left h4.le hs0.le
  generalize n*w n*∫ X, histLoss f X (cutBins (evenCuts ⌊1/w n⌋₊)) ∂sampleLaw f n = E at *
  generalize packedLoss f c = p at *
  have h9 : n*w n*∫ X, hindsight f (d n) X ∂sampleLaw f n ≤ p + e := by linarith
  have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 1+e by linarith)
  have h11 : (1+e)*(p+e) ≤ (1+ε)*(p-e) := by
    have : 0 ≤ (ε-8*e)*(p-e) := mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg he.le (show 0 ≤ p-1 by linarith)
    nlinarith
  have h12 := mul_le_mul_of_nonneg_left h5.le (show 0 ≤ 1+ε by linarith)
  linarith

end rows
end OracleCount.CountCurve
