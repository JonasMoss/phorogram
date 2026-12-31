import HoldOut.Price
import HoldOut.Merge

/-! # Far below n^(-1/3) the least loss is stable in the sample size -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber CountCurve HoldOut
open Penalised.Extreme.Fast (Dense)

variable {f : ℝ → ℝ} {b : ℕ → ℕ} {w τ : ℕ → ℝ}
  {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
  {a : ∀ n, ∀ k : Numbers (w n), (Fin (b n) → ℝ) → Fin (k + 1) → ℝ}

/-- The units of two sizes that are close, at one width. -/
theorem unit_ratio {N B : ℕ → ℕ} {x : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hr : Tendsto (fun i => (B i:ℝ)/N i) atTop (𝓝 1))
    (hg : Tendsto (fun i => 2*Real.log ((N i:ℝ)^(-(1/3:ℝ))/x i)) atTop atTop) (hx : ∀ i, 0 < x i) :
    Tendsto (fun i => ((B i:ℝ)/(2*Real.log ((B i:ℝ)^(-(1/3:ℝ))/x i)))^(1/3:ℝ)/
      ((N i:ℝ)/(2*Real.log ((N i:ℝ)^(-(1/3:ℝ))/x i)))^(1/3:ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun i => Real.log ((B i:ℝ)/N i)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
    rwa [Real.log_one] at this
  have h2 : Tendsto (fun i => 1 - 2/3*Real.log ((B i:ℝ)/N i)*(2*Real.log ((N i:ℝ)^(-(1/3:ℝ))/x i))⁻¹)
      atTop (𝓝 1) := by
    simpa using ((h1.const_mul (2/3)).mul hg.inv_tendsto_atTop).const_sub 1
  have h3 := (hr.div h2 one_ne_zero).rpow_const (p := 1/3) (Or.inl (by norm_num))
  rw [div_one, Real.one_rpow] at h3
  refine h3.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0, hr.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    hg.eventually_gt_atTop 0, h2.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i a1 a2 a3 a4
  have hN0 : (0:ℝ) < N i := by exact_mod_cast a1
  have hB0 : (0:ℝ) < B i := by rwa [lt_div_iff₀ hN0, zero_mul] at a2
  have e : 2*Real.log ((B i:ℝ)^(-(1/3:ℝ))/x i) = 2*Real.log ((N i:ℝ)^(-(1/3:ℝ))/x i)*
      (1 - 2/3*Real.log ((B i:ℝ)/N i)*(2*Real.log ((N i:ℝ)^(-(1/3:ℝ))/x i))⁻¹) := by
    rw [mul_sub, mul_one, mul_comm (2/3*_) _, ← mul_assoc, mul_inv_cancel₀ a3.ne', one_mul,
      Real.log_div (Real.rpow_pos_of_pos hB0 _).ne' (hx i).ne', Real.log_div (Real.rpow_pos_of_pos hN0 _).ne' (hx i).ne',
      Real.log_div hB0.ne' hN0.ne', Real.log_rpow hB0, Real.log_rpow hN0]
    ring
  rw [e]
  simp only [Pi.div_apply]
  generalize 1 - 2/3*Real.log ((B i:ℝ)/N i)*(2*Real.log ((N i:ℝ)^(-(1/3:ℝ))/x i))⁻¹ = V at a4 ⊢
  generalize 2*Real.log ((N i:ℝ)^(-(1/3:ℝ))/x i) = G at a3 ⊢
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- **Stability far below n^(-1/3).** -/
theorem narrow_sizes (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hb : Close b)
    (hw : ∀ n, 0 < w n) (hd : Tendsto (fun n : ℕ => n*w n/Real.log n) atTop atTop) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (ha : ∀ n, Fits (w n) (τ n) (a n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun i => (φ i:ℝ)^(1/3:ℝ)*w (φ i)) atTop (𝓝 0)) :
    Tendsto (fun i => meanHindsight f (a (φ i))/meanHindsight f (c (φ i))) atTop (𝓝 1) := by
  refine reduce (q := fun n => meanHindsight f (a n)/meanHindsight f (c n)) hφ hb fun ψ hψ s1 s2 => ?_
  have hN : StrictMono fun i => φ (ψ i) := hφ.comp hψ
  have tN := hN.tendsto_atTop
  have tB := hb.top.comp tN
  have tr := hb.ratio.comp tN
  obtain ⟨u, hu, hG⟩ := merge (φ := fun i => φ (ψ i)) s1 s2 w (fun m => (m:ℝ)^(-(1/2):ℝ))
  have n1 := hlim.comp hψ.tendsto_atTop
  have n2 : Tendsto (fun i => (b (φ (ψ i)):ℝ)^(1/3:ℝ)*w (φ (ψ i))) atTop (𝓝 0) :=
    squeeze_zero (fun i => mul_nonneg (by positivity) (hw _).le) (fun i => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (s1 i).le) (by norm_num)) (hw _).le) n1
  have n3 : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(-(1/2):ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/6 by norm_num)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    rw [← Real.rpow_add hn']; norm_num
  have m1 := hd.comp tN
  have m2 : Tendsto (fun i => (b (φ (ψ i)):ℝ)*w (φ (ψ i))/Real.log (b (φ (ψ i)))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (m1.atTop_div_const two_pos)
    filter_upwards [tr.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num)), tB.eventually_ge_atTop 2]
      with i a1 a2
    simp only [Function.comp] at a1 a2 ⊢
    have hB : (1:ℝ) < b (φ (ψ i)) := by exact_mod_cast (by omega : 1 < b (φ (ψ i)))
    have hBN : (b (φ (ψ i)):ℝ) ≤ φ (ψ i) := Nat.cast_le.mpr (s1 i).le
    have l1 := Real.log_pos hB
    have l2 := Real.log_le_log (by linarith) hBN
    rw [lt_div_iff₀ (by linarith)] at a1
    have hw0 := hw (φ (ψ i))
    calc _ = ((φ (ψ i):ℝ)/2*w (φ (ψ i)))/Real.log (φ (ψ i)) := by ring
      _ ≤ (b (φ (ψ i))*w (φ (ψ i)))/Real.log (b (φ (ψ i))) := by
        refine div_le_div₀ (by positivity) ?_ l1 l2
        exact mul_le_mul_of_nonneg_right (by linarith) hw0.le
  have u1 := hG (fun m x => (m:ℝ)^(1/3:ℝ)*x) _ n1 n2 n3
  have u2 := hG (fun m x => (m:ℝ)*x/Real.log m) _ m1 m2 half_dense
  have hD : Dense u := by
    refine dense_of ?_ u1 u2
    filter_upwards [u2.eventually_gt_atTop 0, eventually_ge_atTop 2] with m a1 a2
    have a3 : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have a4 := Real.log_pos a3
    by_contra a5
    exact absurd a1 (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp a5)) a4.le))
  obtain ⟨g, c₁, F, L, hR⟩ := exists_reg h hne
  -- the units
  have hdr : Tendsto (fun i => dd u (b (φ (ψ i)))/dd u (φ (ψ i))) atTop (𝓝 1) := by
    refine (unit_ratio (x := fun i => w (φ (ψ i))) tN tr ?_ fun i => hw _).congr fun i => ?_
    · refine (hD.gap_top.comp tN).congr fun i => ?_
      simp only [Function.comp, Extreme.Fast.gap, (hu i).1]
    · simp only [dd, Extreme.Fast.countScale, Extreme.Fast.gap, (hu i).1, (hu i).2]
  have t1 : ∀ e > 0, ∀ᶠ i in atTop, dd u (φ (ψ i))^2*τ (φ (ψ i)) ≤ e := fun e he => by
    filter_upwards [tN.eventually (dd_sq hD), tN.eventually (hτ0.eventually (gt_mem_nhds he))] with i a1 a2
    exact (mul_le_mul_of_nonneg_right a1.1 (hτ _)).trans a2.le
  have t2 : ∀ e > 0, ∀ᶠ i in atTop, dd u (b (φ (ψ i)))^2*τ (φ (ψ i)) ≤ e := fun e he => by
    filter_upwards [tB.eventually (dd_sq hD), tN.eventually (hτ0.eventually (gt_mem_nhds he))] with i a1 a2
    refine (mul_le_mul_of_nonneg_right (a1.1.trans ?_) (hτ _)).trans a2.le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (s1 i).le) (by norm_num)
  obtain ⟨m, hm, C, hrule⟩ := dense_rule h hne hD
  obtain ⟨e₀, he₀, hr0⟩ := hrule 1 one_pos
  have key : Tendsto (fun i => (dd u (b (φ (ψ i)))^2*meanHindsight f (a (φ (ψ i))))/
      (dd u (φ (ψ i))^2*meanHindsight f (c (φ (ψ i))))) atTop (𝓝 1) := by
    refine ratio_one hm ?_ fun ε hε => ?_
    · filter_upwards [tN.eventually hr0, t1 e₀ he₀] with i a1 a2
      generalize dd u (φ (ψ i)) = D at a1 a2 ⊢
      rw [(hu i).1] at a1
      exact (a1 _ _ (hc _) a2).1
    · obtain ⟨ρ, hρ, e₁, he₁, N₀, H⟩ := two_sizes h.h1 hR hD hε
      have hdr' : Tendsto (fun i => dd u (φ (ψ i))/dd u (b (φ (ψ i)))) atTop (𝓝 1) := by
        simpa using hdr.inv₀ one_ne_zero
      filter_upwards [tN.eventually_ge_atTop N₀, tB.eventually_ge_atTop N₀, t1 e₁ he₁, t2 e₁ he₁,
        Metric.tendsto_nhds.mp hdr ρ hρ, Metric.tendsto_nhds.mp hdr' ρ hρ] with i a1 a2 a3 a4 a5 a6
      rw [Real.dist_eq] at a5 a6
      have b1 := H _ a1 _ a2 _ (hu i).1.symm (hu i).2.symm a5.le _ _ _ (hc _) (ha _) a3 a4
      have b2 := H _ a2 _ a1 _ (hu i).2.symm (hu i).1.symm a6.le _ _ _ (ha _) (hc _) a4 a3
      simp only [Function.comp] at b1 b2
      rw [abs_le]; constructor <;> linarith
  have h2 := key.div (hdr.pow 2) (by norm_num)
  rw [one_pow, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [tN.eventually ((dd_top hD).eventually_gt_atTop 0),
    tB.eventually ((dd_top hD).eventually_gt_atTop 0)] with i a1 a2
  simp only [Function.comp] at a1 a2
  simp only [Pi.div_apply]
  have a3 := a1.ne'
  have a4 := a2.ne'
  by_cases h0 : meanHindsight f (c (φ (ψ i))) = 0
  · simp [h0]
  · field_simp

end OracleCount.ScanCount
