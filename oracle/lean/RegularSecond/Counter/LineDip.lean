module

public import RegularSecond.Counter.LineDipGain
public import RegularSecond.Counter.LineDipSize

/-! # One stage of the line and half-line counterexample

At the resonant grid the slope interaction gains order log N / N^(5/2).
This dominates the oracle scale, the smooth remainder and the quadratic
cost of the added wave. The proof is uniform over grid translations. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open LineValues LineDip

private theorem small_terms {C D I A δ : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hI : 0 < I) (hA : 0 < A) : ∀ᶠ N : ℕ in atTop,
    LineValues.scale N / δ + 2 * (C / N^3) + D * amp N^2 ≤ coeff N * A * I / 2 := by
  let K := A*I/(4*π)
  have hK : 0 < K := by unfold K; positivity
  have ht := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually_ge_atTop (2*(1/δ+2*C)/K),
    env_tendsto.eventually_le_const (show 0 < K/(2*D) by positivity),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop 2] with N ht he hl hN
  change 2*(1/δ+2*C)/K ≤ √(log N) at ht
  change 1 ≤ log (N:ℝ) at hl
  have hn : (0:ℝ) < N := by positivity
  have hb : 0 ≤ amp N := div_nonneg (by linarith) (by positivity)
  have ha : amp N * N ≤ K/(2*D) := by
    apply le_trans _ he
    rw [amp, show (3/2:ℝ) = 1+1/2 by norm_num, rpow_add hn, rpow_one, ← sqrt_eq_rpow, env]
    field_simp; linarith
  have hs : amp N / N = √(log N) * LineValues.scale N := by
    rw [amp, show (3/2:ℝ) = 1+1/2 by norm_num, rpow_add hn, rpow_one, ← sqrt_eq_rpow,
      LineValues.scale, sqrt_mul hn.le, ← mul_div_assoc, mul_left_comm, mul_self_sqrt (by linarith : 0 ≤ log N)]
    rw [show (N:ℝ)^3 = N * (N:ℝ) * (√N*√N) by rw [mul_self_sqrt hn.le]; ring]
    field_simp
  have hsc : 1 / (N:ℝ)^3 ≤ LineValues.scale N := by
    have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    unfold LineValues.scale
    gcongr
    exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hn1 hl)
  have h1 : LineValues.scale N / δ + 2 * (C / N^3) ≤ K/2 * (amp N / N) := by
    rw [hs, div_eq_mul_one_div (LineValues.scale N) δ, div_eq_mul_one_div C ((N:ℝ)^3)]
    rw [div_le_iff₀ hK] at ht
    have h0 : 0 ≤ LineValues.scale N := le_trans (by positivity) hsc
    linarith only [mul_le_mul_of_nonneg_right ht h0, mul_le_mul_of_nonneg_left hsc hC.le]
  have h2 : D * amp N^2 ≤ K/2 * (amp N / N) := by
    rw [le_div_iff₀ (by positivity)] at ha
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ha hb]
  rw [show coeff N * A * I / 2 = K * (amp N / N) by unfold coeff K; field_simp; norm_num]
  linarith only [h1, h2]

/-- A single resonant wave forces all near-minimizers into a bounded
number of cells. The background can be constant on either tail. -/
theorem line_dip {g g' ψ : ℝ → ℝ} {A δ : ℝ} (hg : Smooth g g') (hB : 0 < ∫ x, g' x ^ 2)
    (hA : 0 < A) (ha : ∀ x ∈ Icc (1/4:ℝ) (1/2), |g' x + A| ≤ A/16)
    (H : Bump ψ) (B : Bdd ψ (deriv ψ) (1/2)) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, LineValues.Low
      (LineValues.rough (g + inc ψ N) (Values.size (∫ x, g' x ^ 2) N)) δ N := by
  obtain ⟨C, hC, hb⟩ := LineValues.rough_base hg hB
  obtain ⟨D, hD, hq⟩ := wave_energy B
  obtain ⟨T, ht⟩ := LineDip.gain hg hA ha H B
  filter_upwards [ht, small_terms (δ := δ) hC hD H.pos hA, eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (log (2*T+2)/δ)]
    with N hgain hsmall hN2 hs
  change log (2*T+2)/δ ≤ log (N:ℝ) at hs
  have hN : 0 < N := by omega
  have hp : 0 < coeff N := by
    have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    unfold coeff amp
    have := log_pos hn
    positivity
  refine ⟨Finset.Icc (N - T - 1) (N + T), ?_, fun h a hw hS => ?_⟩
  · have c1 : ((Finset.Icc (N - T - 1) (N + T)).card : ℝ) ≤ 2 * T + 2 := by
      rw [Nat.card_Icc]
      have : N + T + 1 - (N - T - 1) ≤ 2 * T + 2 := by omega
      exact_mod_cast this
    have c2 : 0 < (Finset.Icc (N - T - 1) (N + T)).card :=
      Finset.card_pos.mpr ⟨N, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    refine (log_le_log (by exact_mod_cast c2) c1).trans ?_
    rw [div_le_iff₀ hd] at hs
    linarith only [hs]
  · have hh := hw.1
    have ht : (T:ℝ) ≤ |1 / h - N| := by
      by_contra hc
      obtain ⟨c1, c2⟩ := abs_lt.mp (not_le.mp hc)
      have hp : 0 ≤ 1 / h := by positivity
      refine hS ⌊1 / h⌋₊ (Finset.mem_Icc.mpr ⟨?_, ?_⟩) ⟨Nat.floor_le hp, Nat.lt_floor_add_one _⟩
      · have k1 := Nat.lt_floor_add_one (1 / h)
        have k2 : (N:ℝ) < ((⌊1 / h⌋₊ + 1 + T : ℕ) : ℝ) := by push_cast; linarith
        have k3 : N < ⌊1 / h⌋₊ + 1 + T := by exact_mod_cast k2
        omega
      · refine Nat.floor_le_of_le ?_; push_cast; linarith
    have gw := hgain _ hp h a hw ht
    have ws := LineValues.win_self hN
    obtain ⟨hc, hf, hz, hz'⟩ := packet_facts B N
    have r1 := edge_expansion hg.ev hc hf hz hz' ws.1 0
    have r2 := edge_expansion hg.ev hc hf hz hz' hh a
    have b1 := (abs_le.mp (hb N _ 0 hN2 ws)).2
    have b2 := (abs_le.mp (hb N h a hN2 hw)).1
    have b3 := LineValues.lead_ge hB hN hh
    rw [LineValues.lead_self hN] at b1
    have b4 := (LineValues.bias_le_sq (memLp_of_supp hc hz') ws.1 0).trans (hq N hN2)
    have b5 := bias_nonneg (inc ψ N) h a
    unfold LineValues.rough at b1 b2 ⊢
    rw [r1, r2]
    unfold packet
    linarith only [gw, b1, b2, b3, b4, b5, hsmall]

end OracleCount.RegularSecond.Counter
