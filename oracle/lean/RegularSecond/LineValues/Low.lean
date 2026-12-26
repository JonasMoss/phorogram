module

public import RegularSecond.LineValues.LowParts
public import RegularSecond.LineValues.High
public import RegularSecond.Values.Wave

/-! # The stage where a bounded number of cells is much better than all others

$φ=βψ\cos(πNx)$ with $N=M^5$, $β=M^{-11}$. Only grids with |1/h-N| ≤ T resonate, with T fixed by ψ. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues
open Values (size size_bounds size_near)

variable {g g' ψ ψ' : ℝ → ℝ} {δ ρ β R h : ℝ} {N : ℕ}

/-- Away from resonance. -/
theorem sin_ge (hw : Win N h) : 2 * (h * |1 / h - N|) ≤ |sin (π * (N * h))| := by
  obtain ⟨hh, w1, w2, w3, w4⟩ := hw.bounds
  have e1 : sin (π * (N * h)) = -sin (π * (N * h - 1)) := by
    rw [mul_sub, mul_one, sin_sub_pi, neg_neg]
  have e2 : h * |1 / h - N| = |N * h - 1| := by
    rw [abs_sub_comm (N * h), ← abs_of_pos hh, ← abs_mul, abs_of_pos hh]; congr 1; field_simp
  rw [e1, abs_neg, e2]
  have h1 : |π * (N * h - 1)| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    have : |N * h - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [pi_pos]
  have h2 := mul_abs_le_abs_sin h1
  rw [abs_mul, abs_of_pos pi_pos] at h2
  refine le_trans (le_of_eq ?_) h2
  field_simp

/-- **The gain at (1/N, 0)** compared with every grid that does not resonate. -/
theorem wave_gain (H : Bdd ψ ψ' R) {I V W T : ℝ} (hI : ∫ x, ψ x ^ 2 = I) (hV : ∫ x, |2 * ψ x * ψ' x| = V)
    (hW : ∫ x, ψ' x ^ 2 = W) (hI0 : 0 < I) (hT0 : 0 < T) (hT : 4 * V ≤ T * I) (hN : 0 < N)
    (hNV : 40 * V ≤ N * I) (hNW : 10 * W ≤ N * I) (hw : Win N h) (ht : T ≤ |1 / h - N|) (a : ℝ) :
    (∑' k : ℤ, (wave β ψ N (a + (k + 1 : ℤ) * h) - wave β ψ N (a + k * h)) ^ 2) / h + β ^ 2 * N ^ 2 * I / 2 ≤
      (∑' k : ℤ, (wave β ψ N (0 + (k + 1 : ℤ) * (1 / N)) - wave β ψ N (0 + k * (1 / N))) ^ 2) /
        (1 / N) := by
  obtain ⟨hh, w1, w2, w3, w4⟩ := hw.bounds
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have V0 : 0 ≤ V := hV ▸ integral_nonneg fun _ => abs_nonneg _
  have W0 : 0 ≤ W := hW ▸ integral_nonneg fun _ => sq_nonneg _
  have s1 := sin_ge hw
  have s2 : 0 < 2 * (h * T) := by positivity
  have s3 : 2 * (h * T) ≤ |sin (π * (N * h))| := le_trans (by gcongr) s1
  have b1 := H.wave_le (β := β) hh a (abs_pos.mp (s2.trans_le s3))
  have b2 := H.wave_ge (β := β) hN
  rw [hI, hV] at b1 b2
  rw [hW] at b2
  set S1 := ∑' k : ℤ, (wave β ψ N (a + (k + 1 : ℤ) * h) - wave β ψ N (a + k * h)) ^ 2
  set S2 := ∑' k : ℤ, (wave β ψ N (0 + (k + 1 : ℤ) * (1 / N)) - wave β ψ N (0 + k * (1 / N))) ^ 2
  have hβ : 0 ≤ β ^ 2 := sq_nonneg _
  have c1 : V / (2 * |sin (π * (N * h))|) ≤ I / 16 / h := by
    calc _ ≤ V / (2 * (2 * (h * T))) := by gcongr
      _ ≤ T * I / 4 / (2 * (2 * (h * T))) := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  have c2 : V ≤ I / 32 / h := by
    rw [le_div_iff₀ hh]
    nlinarith [mul_le_mul_of_nonneg_right hNV hh.le]
  have c3 : S1 / h ≤ 35 / 16 * (β ^ 2 * (1 / h) ^ 2 * I) := by
    rw [div_le_iff₀ hh]
    calc _ ≤ 2 * β ^ 2 * (I / h + I / 32 / h + I / 16 / h) := b1.trans (by gcongr)
      _ = 35 / 16 * (β ^ 2 * (1 / h) ^ 2 * I) * h := by field_simp; ring
  have c4 : S1 / h ≤ 3 * (β ^ 2 * N ^ 2 * I) := by
    calc _ ≤ 35 / 16 * (β ^ 2 * (11 / 10 * N) ^ 2 * I) := c3.trans (by gcongr)
      _ = 847 / 320 * (β ^ 2 * N ^ 2 * I) := by ring
      _ ≤ _ := by gcongr; norm_num
  have c5 : 3.5 * (β ^ 2 * N ^ 2 * I) ≤ S2 / (1 / N) := by
    have : W / (N:ℝ) ≤ N * I / 10 := by rw [div_le_iff₀ (by linarith)]; nlinarith [mul_pos (by linarith : (0:ℝ) < N) hI0]
    calc _ = N * (β ^ 2 * (3.5 * (N * I))) := by ring
      _ ≤ N * (β ^ 2 * (4 * (N * I - V) - W / N)) := by gcongr; linarith
      _ ≤ N * S2 := by gcongr
      _ = _ := by field_simp
  linarith

theorem low_stage (H : Smooth g g') (hB : 0 < ∫ x, g' x ^ 2) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (r r' : ℝ → ℝ) (p : ℝ) (N n : ℕ), Stage (∫ x, g' x ^ 2) ρ δ r r' p N n ∧
      Low (fun h a => rough g n h a + bias r h a) δ N := by
  obtain ⟨C₀, hC₀, hb⟩ := rough_base H hB
  obtain ⟨ψ, hψ, z, hI⟩ := exists_bump hρ
  obtain ⟨ψ₁, ψ₂, D, G, hD, hwave⟩ := wave_facts hψ z (by positivity) (by linarith) (by linarith)
  set B := ∫ x, g' x ^ 2
  set I := ∫ x, ψ x ^ 2 with hId
  set V := ∫ x, |2 * ψ x * ψ₁ x| with hVd
  set W := ∫ x, ψ₁ x ^ 2 with hWd
  have V0 : 0 ≤ V := integral_nonneg fun _ => abs_nonneg _
  have W0 : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨T, hT⟩ := exists_nat_ge (4 * V / I + 1)
  have hT0 : (0:ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have hT1 : 4 * V ≤ T * I := by rw [← div_le_iff₀ hI]; linarith
  -- a large M
  have l1 : Tendsto (fun x : ℝ => (1 / δ) * √(5 * log x / x) + 2 * C₀ * (1 / x ^ 3)) atTop (𝓝 0) := by
    have k1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have k2 : Tendsto (fun x : ℝ => √(5 * log x / x)) atTop (𝓝 0) := by
      have := (k1.const_mul 5).sqrt
      simpa [mul_div_assoc] using this
    have k3 : Tendsto (fun x : ℝ => 1 / x ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    simpa using (k2.const_mul (1 / δ)).add (k3.const_mul (2 * C₀))
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨M, e1, e2, e3⟩ := ((cast.eventually (l1.eventually_le_const (show 0 < I / 2 by positivity))).and
    ((cast.eventually_ge_atTop (2 + D / δ + 1 / δ + B / δ + 10 / ρ + 40 * V / I + 10 * W / I)).and
      ((tendsto_log_atTop.comp cast).eventually_ge_atTop (log (2 * T + 2) / δ)))).exists
  change log (2 * T + 2) / δ ≤ log (M:ℝ) at e3
  have q1 : 0 < D / δ := by positivity
  have q2 : 0 < 1 / δ := by positivity
  have q3 : 0 < B / δ := by positivity
  have q4 : 0 < 10 / ρ := by positivity
  have q5 : 0 ≤ 40 * V / I := by positivity
  have q6 : 0 ≤ 10 * W / I := by positivity
  have hM2 : (2:ℝ) ≤ M := by linarith
  have hM' : (0:ℝ) < M := by linarith
  have hM0 : 0 < M := by exact_mod_cast hM'
  obtain ⟨N, hNd⟩ : ∃ N, N = M ^ 5 := ⟨_, rfl⟩
  have hNR : (N:ℝ) = (M:ℝ) ^ 5 := by rw [hNd]; push_cast; rfl
  have hMN : (M:ℝ) ≤ N := by rw [hNR]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hN' : (0:ℝ) < N := by linarith
  have hN : 0 < N := by exact_mod_cast hN'
  have hN2 : 2 ≤ N := by exact_mod_cast hM2.trans hMN
  set β := 1 / (M:ℝ) ^ 11 with hβd
  have hβ : 0 < β := by positivity
  obtain ⟨w1, w2, w3, w4, w5⟩ := hwave β N hβ hN
  have hsm : β * N ^ 2 * D ≤ δ := by
    have : β * N ^ 2 * D = D / M := by rw [hNR, hβd]; field_simp
    rw [this, div_le_iff₀ hM']
    have : D / δ ≤ M := by linarith
    rw [div_le_iff₀ hδ] at this; linarith
  have far (x : ℝ) (hx : ρ / 2 < |x|) : x ∉ Icc (ρ / 4) (ρ / 2) := fun hc => by
    rw [abs_of_nonneg (by linarith [hc.1])] at hx; linarith [hc.2]
  refine ⟨waveR β ψ ψ₁ N, waveR' β ψ ψ₁ ψ₂ N, ρ / 4, N, size B N, ⟨w2, mean_zero w1 w2.cont
    (R := ρ / 2) (fun x hx => by rw [wave, z x (far x hx)]; ring) fun x hx => w3 x (far x hx), w3,
    by positivity, by linarith, fun x => (w4 x).trans hsm, w5.trans (by gcongr), hN2, by linarith, ?_,
    Nat.ceil_pos.mpr (by positivity), ?_⟩, ?_⟩
  · have k : 10 / ρ ≤ N := by linarith
    rw [div_le_iff₀ hρ] at k
    rw [div_lt_iff₀ hN']; linarith
  · refine (size_near hB hN).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : B / δ ≤ N := by linarith
    rw [div_le_iff₀ hδ] at this
    nlinarith
  refine ⟨Finset.Icc (N - T - 1) (N + T), ?_, fun h a hw hS => ?_⟩
  · have c1 : ((Finset.Icc (N - T - 1) (N + T)).card : ℝ) ≤ 2 * T + 2 := by
      rw [Nat.card_Icc]
      have : N + T + 1 - (N - T - 1) ≤ 2 * T + 2 := by omega
      exact_mod_cast this
    have c2 : 0 < (Finset.Icc (N - T - 1) (N + T)).card :=
      Finset.card_pos.mpr ⟨N, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    refine (log_le_log (by exact_mod_cast c2) c1).trans ?_
    rw [div_le_iff₀ hδ] at e3
    have : log (M:ℝ) ≤ log N := log_le_log hM' hMN
    nlinarith
  · obtain ⟨hh, _⟩ := hw.bounds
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
    have gain := wave_gain (β := β) G hId.symm hVd.symm hWd.symm hI hT0 hT1 hN
      (by rw [← div_le_iff₀ hI]; linarith) (by rw [← div_le_iff₀ hI]; linarith) hw ht a
    have r0 (x : ℝ) (hx : ρ / 2 < |x|) := w3 x (far x hx)
    have a1 := bias_deriv (a := a) hh w1 w2.cont r0
    have a2 := bias_deriv (a := 0) (h := 1 / N) (by positivity) w1 w2.cont r0
    have a3 := (abs_le.mp (hb N h a hN2 hw)).1
    have a4 := (abs_le.mp (hb N _ 0 hN2 (win_self hN))).2
    have a5 := lead_ge hB hN hh
    rw [lead_self hN] at a4
    push_cast at gain
    have key : scale N / δ + 2 * (C₀ / N ^ 3) ≤ β ^ 2 * N ^ 2 * I / 2 := by
      have k1 : scale N = √(5 * log M / M) * (1 / (M:ℝ) ^ 12) := by
        rw [hNd]; exact Values.scale_five M hM0
      have k2 : β ^ 2 * N ^ 2 = 1 / (M:ℝ) ^ 12 := by rw [hβd, hNR]; field_simp
      have k3 : C₀ / (N:ℝ) ^ 3 = C₀ * (1 / M ^ 3) * (1 / M ^ 12) := by rw [hNR]; field_simp
      rw [k1, k2, k3]
      have := mul_le_mul_of_nonneg_right e1 (show 0 ≤ 1 / (M:ℝ) ^ 12 by positivity)
      calc _ = _ := by ring
        _ ≤ _ := this
        _ = _ := by ring
    simp only
    rw [a1, a2]
    linarith

end OracleCount.RegularSecond.LineValues
