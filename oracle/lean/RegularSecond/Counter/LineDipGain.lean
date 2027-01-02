module

public import RegularSecond.Counter.LineDipMixed

/-! # A resonant gain outside a bounded number of cells

The Riemann sum at mesh 1/N has no oscillation. Summation by parts
bounds every translate at distance at least T from the resonance. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter.LineDip
open LineValues

variable {g g' ψ : ℝ → ℝ} {A h T : ℝ} {N : ℕ}

private theorem resonant (ψ : ℝ → ℝ) (hN : 0 < N) :
    trig ψ N (1 / N) 0 = 1 / N * ∑' j : ℤ, ψ (0 + j * (1 / N)) := by
  unfold trig
  congr 1
  apply tsum_congr
  intro j
  rw [show π * ((2*N:ℕ):ℝ) * (0 + j * (1 / N)) = j * (2*π) by
    push_cast; field_simp; simp, cos_int_mul_two_pi, mul_one]

private theorem off_grid (B : Bdd ψ (deriv ψ) (1/2)) (hT : 0 < T)
    (hV : 2 * (∫ x, |deriv ψ x|) ≤ T * ∫ x, ψ x) (hw : Win N h)
    (ht : T ≤ |1/h - N|) (a : ℝ) : trig ψ N h a ≤ (∫ x, ψ x) / 8 := by
  have hh := hw.1
  let w := π * ((2*N:ℕ):ℝ)
  have hd : w*h/2 = π * (N * h) := by unfold w; push_cast; ring
  have he (j : ℤ) : w*a + w*h*j = w * (a + j*h) := by ring
  have hb := B.osc hh a (w*a) (w*h)
  simp_rw [hd, he] at hb
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  let S := ∑' j : ℤ, ψ (a + j*h) * cos (w * (a + j*h))
  have hs : 2 * (h * T) ≤ |sin (π * (N * h))| := le_trans (by gcongr) (sin_ge hw)
  change h * S ≤ _
  apply le_of_mul_le_mul_left _ hT
  calc
    T * (h * S) ≤ T * (h * |S|) := by gcongr; exact le_abs_self _
    _ = 2 * (2 * (h * T)) * |S| / 4 := by ring
    _ ≤ 2 * |sin (π * (N * h))| * |S| / 4 := by gcongr
    _ ≤ (∫ x, |deriv ψ x|) / 4 := by gcongr
    _ ≤ _ := by linarith only [hV]

theorem gain (hg : Smooth g g') (hA : 0 < A)
    (ha : ∀ x ∈ Icc (1/4:ℝ) (1/2), |g' x + A| ≤ A/16)
    (H : Bump ψ) (B : Bdd ψ (deriv ψ) (1/2)) :
    ∃ T : ℕ, ∀ᶠ N : ℕ in atTop, ∀ b > (0:ℝ), ∀ h a, Win N h → (T:ℝ) ≤ |1/h - N| →
      projEdge g (wave b ψ (2*N)) h a + b*A*(∫ x, ψ x)/4 ≤
        projEdge g (wave b ψ (2*N)) (1/N) 0 := by
  obtain ⟨L, hL, hl⟩ := hg.lip
  let I := ∫ x, ψ x
  let V := ∫ x, |deriv ψ x|
  have hI : 0 < I := H.pos
  have hv : 0 ≤ V := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨T, ht⟩ := exists_nat_ge (2 * V / I + 1)
  have hT : (0:ℝ) < T := lt_of_lt_of_le (by positivity) ht
  have hV : 2 * V ≤ T * I := by rw [← div_le_iff₀ hI]; linarith
  have t : Tendsto (fun N : ℕ => (10/9:ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨T, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (t.const_mul L).eventually_le_const (show L * 0 < A/16 by linarith),
    (t.mul_const V).eventually_le_const (show 0 * V < I/8 by linarith)]
    with N hN hL' hV' b hb h a hw hd
  have el {x : ℝ} (w : Win N x) : L * x ≤ A/16 :=
    le_trans (mul_le_mul_of_nonneg_left (w.le hN) hL) hL'
  have ev {x : ℝ} (w : Win N x) : x * V ≤ I/8 :=
    le_trans (mul_le_mul_of_nonneg_right (w.le hN) hv) hV'
  have ws := win_self hN
  have p1 := (abs_le.mp (compare hg hA hw.1 hl hL (el hw) ha H B hb N a)).2
  have p2 := (abs_le.mp (compare hg hA ws.1 hl hL (el ws) ha H B hb N 0)).1
  rw [resonant ψ hN] at p2
  have q1 := (abs_le.mp ((B.riemann hw.1 a).trans (ev hw))).2
  have q2 := (abs_le.mp ((B.riemann ws.1 0).trans (ev ws))).1
  have q3 := off_grid B hT hV hw hd a
  have hp : 0 ≤ b*A := by positivity
  linarith only [p1, p2, mul_le_mul_of_nonneg_left q1 hp, mul_le_mul_of_nonneg_left q2 hp,
    mul_le_mul_of_nonneg_left q3 hp, mul_nonneg hp H.pos.le]

end OracleCount.RegularSecond.Counter.LineDip
