module

public import RegularSecond.Noise.Avg

/-! # Covariances in the window after removing the window average (Lemmas 2 and 3) -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Noise

variable {f f' : ℝ → ℝ} {K : ℕ} {a : ℕ → ℝ} {v : ℝ}

theorem slopeData' (hf : UnitDensity f f') : ∃ (s : ℝ → ℝ) (C : ℝ), Slope s (slopeEnergy f') C ∧
    Prim f s ∧ ∫ x in (0:ℝ)..1, s x ^ 2 * f x = ∫ x in (0:ℝ)..1, f' x ^ 2 * f x := by
  obtain ⟨s, C, h, hv⟩ := hf.version
  refine ⟨s, C, h, fun x hx => ?_, ?_⟩
  · rw [hf.ftc x hx, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    congr 1
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hv] with t ht h1
    exact (ht ⟨h1.1.le, h1.2.trans hx.2⟩).symm
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hv] with t ht h1
    rw [uIoc_of_le zero_le_one] at h1
    rw [ht (Ioc_subset_Icc_self h1)]

/-- The limit of the variances after removing the average, over m₀/n². -/
def tau2 (f f' : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (v : ℝ) : ℝ := 2/3 * l2 f ^ 2 * formSize f f' K a v ^ 2

theorem l2_sq (f : ℝ → ℝ) : l2 f ^ 2 = ∫ x in (0:ℝ)..1, f x ^ 2 :=
  sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)

theorem tau2_eq (hf : UnitH1 f f') (ha : ∀ l, K < l → a l = 0) : tau2 f f' K a v =
    (2 * ((∫ x in (0:ℝ)..1, f x ^ 2) * sameLimit K a) +
        v ^ 2 / (2 * slopeEnergy f') * ∫ x in (0:ℝ)..1, f' x ^ 2 * f x) -
      2 * ((∫ x in (0:ℝ)..1, f x ^ 2) * farLimit K a) := by
  have hA := energy_pos hf
  have hl := l2_pos hf
  have hJ : 0 ≤ ∫ x in (0:ℝ)..1, f' x ^ 2 * f x :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => mul_nonneg (sq_nonneg _) (hf.nonneg x)
  have h1 := same_sub_far ha
  have h2 : sameLimit K a = farLimit K a + (∑ l ∈ Finset.range (K + 1), (a l - a (l + 1)) ^ 2) / 3 := by
    linarith
  rw [tau2, formSize, sq_sqrt (by
    have : 0 ≤ slopeRatio f f' := by
      unfold slopeRatio; rw [← l2_sq]; positivity
    positivity), slopeRatio, h2, ← l2_sq]
  field_simp
  ring

theorem window_card (hf : UnitH1 f f') {η : ℝ} (hη : η < 1/4) (h0 : -(3/4) < η) :
    ∀ᶠ n : ℕ in atTop, bestCount f' n ^ (3/4 + η) ≤ (window f' η n).card ∧
      ((window f' η n).card : ℝ) ≤ 3 * bestCount f' n ^ (3/4 + η) := by
  filter_upwards [window_near hf hη h0 1, (best_tendsto hf).eventually_ge_atTop 1]
    with n ⟨_, _, h3, h4⟩ hb
  set b := bestCount f' n
  set w := b ^ (3/4 + η)
  have hw1 : 1 ≤ w := one_le_rpow hb (by linarith)
  have h5 : ⌈b - w⌉₊ ≤ ⌊b + w⌋₊ + 1 := by
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp h4
    exact (a1.trans a2).trans (Nat.le_succ _)
  have h6 : ((window f' η n).card : ℝ) = ⌊b + w⌋₊ + 1 - ⌈b - w⌉₊ := by
    rw [window, Nat.card_Icc, Nat.cast_sub h5]; push_cast; rfl
  have c1 := Nat.floor_le (show 0 ≤ b + w by linarith)
  have c2 := Nat.lt_floor_add_one (b + w)
  have c3 := Nat.le_ceil (b - w)
  have c4 := Nat.ceil_lt_add_one (show 0 ≤ b - w by linarith)
  rw [h6]
  constructor <;> linarith

/-- The errors in the covariances are small against m₀/n². -/
theorem frame_cov_near (hf : UnitH1 f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ M m m' : ℕ, 0 < M → n ≤ M → m ∣ M → m' ∣ M →
    |(m:ℝ) - bestCount f' n| ≤ bestCount f' n / 2 → |(m':ℝ) - bestCount f' n| ≤ bestCount f' n / 2 →
    |gCov (frA K a f n M m) (frB v f n M m) (frA K a f n M m') (frB v f n M m') -
      bestCount f' n / n ^ 2 * covN K a v f (bestCount f') n m m'| ≤
      δ * (bestCount f' n / n ^ 2) := by
  obtain ⟨C, hC, h⟩ := frame_cov hf ha v
  have hA := energy_pos hf
  have hb := best_tendsto hf
  set R := 3 + 6 * 256 / slopeEnergy f'
  have hR : 0 < R := by positivity
  filter_upwards [hb.eventually_ge_atTop 4, hb.eventually_ge_atTop (C * R / δ),
    eventually_ge_atTop 1] with n h4 hbig hn M m m' hM hnM hd hd' hm hm'
  have hcube := best_cube hf n
  set b := bestCount f' n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb0 : 0 < b := by linarith
  have hnM' : (n:ℝ) ≤ M := by exact_mod_cast hnM
  have k0 : (⌊b/2⌋₊ : ℝ) ≤ b / 2 := Nat.floor_le (by positivity)
  have k1 : b / 4 ≤ ⌊b/2⌋₊ := by linarith [Nat.lt_floor_add_one (b/2)]
  have kpos : 0 < ⌊b/2⌋₊ := by
    have : (0:ℝ) < ⌊b/2⌋₊ := by linarith
    exact_mod_cast this
  have e1 {m : ℕ} (hm : |(m:ℝ) - b| ≤ b / 2) : ⌊b/2⌋₊ ≤ m := by
    have : (⌊b/2⌋₊ : ℝ) ≤ m := by linarith [(abs_le.mp hm).1]
    exact_mod_cast this
  have h1 := h hn (kpos.trans_le (e1 hm)) (kpos.trans_le (e1 hm')) hM hd hd' ⌊b/2⌋₊ kpos (e1 hm) (e1 hm')
  have e2 : b / n ^ 2 * covN K a v f (bestCount f') n m m' =
      2 * m' / n ^ 2 * quadJ K a f m m' + v ^ 2 / (n * m * m') * linJ f m m' := by
    rw [covN]
    have : b / (n:ℝ) ^ 2 ≠ 0 := by positivity
    exact mul_div_cancel₀ _ this
  rw [e2]
  refine h1.trans ?_
  set k := (⌊b/2⌋₊ : ℝ)
  have hk : 0 < k := by linarith
  have t2 : 1 / ((n:ℝ) * M * k) ≤ 1 / n ^ 2 := by
    have : 1 ≤ k := by linarith
    gcongr
    calc (n:ℝ) ^ 2 = n * n * 1 := by ring
      _ ≤ n * M * k := by gcongr
  have t3 : 1 / ((n:ℝ) * k ^ 4) ≤ 6 * 256 / slopeEnergy f' * (1 / n ^ 2) := by
    calc _ ≤ 1 / ((n:ℝ) * (b / 4) ^ 4) := by gcongr
      _ = 256 * n * b ^ 0 / (b ^ 4 * n ^ 2) := by field_simp; norm_num
      _ ≤ 256 * n * b / (b ^ 4 * n ^ 2) := by gcongr; rw [pow_zero]; linarith
      _ = 6 * 256 / slopeEnergy f' * (1 / n ^ 2) := by
          rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (-(256 * b * (n:ℝ) ^ 2)) * hcube
  have t4 : C * (1 / (n:ℝ) ^ 2 + 1 / (n * M * k) + 1 / (n * k ^ 4)) ≤ C * R * (1 / n ^ 2) := by
    have : (0:ℝ) ≤ 1 / n ^ 2 := by positivity
    calc _ ≤ C * (1 / (n:ℝ) ^ 2 + 1 / n ^ 2 + 6 * 256 / slopeEnergy f' * (1 / n ^ 2)) := by gcongr
      _ ≤ _ := by simp only [R]; nlinarith
  refine t4.trans ?_
  rw [div_le_iff₀ hδ] at hbig
  calc _ ≤ b * δ * (1 / n ^ 2) := by gcongr
    _ = _ := by ring

/-- **Covariances in the window.** -/
theorem window_cov (hf : UnitDensity f f') (ha : ∀ l, K < l → a l = 0) (v : ℝ) {η : ℝ}
    (hη : η < 1/4) (h0 : -(3/4) < η) {δ : ℝ} (hδ : 0 < δ) : ∃ T : ℕ, ∀ᶠ n : ℕ in atTop, ∀ M : ℕ,
    0 < M → n ≤ M → (∀ m ∈ menuF n, m ∣ M) → ∀ m ∈ window f' η n, ∀ m' ∈ window f' η n,
    (m = m' ∨ (T:ℝ) ≤ |(m:ℝ) - m'|) →
    |gCov (cenA (window f' η n) (frA K a f n M) m) (cenB (window f' η n) (frB v f n M) m)
      (cenA (window f' η n) (frA K a f n M) m') (cenB (window f' η n) (frB v f n M) m') -
      (if m = m' then tau2 f f' K a v else 0) * (bestCount f' n / n ^ 2)| ≤
      δ * (bestCount f' n / n ^ 2) := by
  obtain ⟨s, C0, hs, hp, hsf⟩ := slopeData' hf
  obtain ⟨F, hF, hflat⟩ := flat hf.toUnitH1
  obtain ⟨C1, hC1, hvar⟩ := frame_var hf.toUnitH1 ha v
  obtain ⟨C2, hC2, hsize⟩ := near_size hf.toUnitH1
  have hA := energy_pos hf.toUnitH1
  have hb := best_tendsto hf.toUnitH1
  set o := 2 * ((∫ x in (0:ℝ)..1, f x ^ 2) * farLimit K a)
  set o' := 2 * ((∫ x in (0:ℝ)..1, f x ^ 2) * sameLimit K a) +
        v ^ 2 / (2 * slopeEnergy f') * ∫ x in (0:ℝ)..1, s x ^ 2 * f x
  have htau : tau2 f f' K a v = o' - o := by rw [tau2_eq hf.toUnitH1 ha]; simp only [o, o', hsf]
  set δ₁ := δ / 11
  have hδ₁ : 0 < δ₁ := by positivity
  have hfar := cov_far (v := v) ha hs hp hflat hA (best_cube hf.toUnitH1) hb
  have hsame := cov_same (v := v) ha hs hp hflat hA (best_cube hf.toUnitH1) hb
  rw [Metric.tendsto_nhds] at hfar hsame
  obtain ⟨T1, -, hT1⟩ := (farF_basis _).eventually_iff.mp (hfar δ₁ hδ₁)
  obtain ⟨T2, -, hT2⟩ := (nearF_basis _).eventually_iff.mp (hsame δ₁ hδ₁)
  set B := C1 * C2 + |o|
  have hB : 0 < B := by positivity
  have hcard : Tendsto (fun n => bestCount f' n ^ (3/4 + η)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 3/4 + η by linarith)).comp hb
  refine ⟨T1, ?_⟩
  filter_upwards [frame_cov_near hf.toUnitH1 ha v hδ₁, near_menu hf.toUnitH1, hsize, window_near hf.toUnitH1 hη h0 T1,
    window_near hf.toUnitH1 hη h0 T2, window_half hf.toUnitH1 hη h0, window_card hf.toUnitH1 hη h0,
    hcard.eventually_ge_atTop (B * (2 * T1) / δ₁), hb.eventually_gt_atTop 0,
    eventually_ge_atTop (max 1 (max T1 T2))]
    with n hcov hmenu hsz hw1 hw2 hhalf hc1 hc2 hb0 hn M hM hnM hd m hm m' hm' hmm
  set b := bestCount f' n
  set W := window f' η n
  have hn1 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  set V := b / (n:ℝ) ^ 2
  have hV : 0 < V := by positivity
  have hdW {k} (hk : k ∈ W) : k ∣ M := hd k (hmenu k (hhalf.2 k hk))
  have h0W {k} (hk : k ∈ W) : 0 < k := (mem_menuF.mp (hmenu k (hhalf.2 k hk))).1.1
  let g (m k : ℕ) := gCov (frA K a f n M m) (frB v f n M m) (frA K a f n M k) (frB v f n M k)
  have hgc {k l} (hk : k ∈ W) (hl : l ∈ W) : |g k l - V * covN K a v f (bestCount f') n k l| ≤ δ₁ * V :=
    hcov M k l hM hnM (hdW hk) (hdW hl) (hhalf.2 k hk) (hhalf.2 l hl)
  have hdist {k l} (hk : k ∈ W) (hl : l ∈ W) (h : (T1:ℝ) ≤ |(k:ℝ) - l|) :
      |g k l - V * o| ≤ 2 * δ₁ * V := by
    have a1 := hT1 (x := (n, k, l)) ⟨by simp only; omega,
      (mul_le_mul_of_nonneg_left (hw1.2.1 k hk) (Nat.cast_nonneg _)).trans hw1.2.2.1,
      (mul_le_mul_of_nonneg_left (hw1.2.1 l hl) (Nat.cast_nonneg _)).trans hw1.2.2.1, h⟩
    rw [Real.dist_eq] at a1
    have a2 := hgc hk hl
    have a3 : |V * covN K a v f (bestCount f') n k l - V * o| ≤ V * δ₁ := by
      rw [← mul_sub, abs_mul, abs_of_pos hV]; gcongr
    have := abs_sub_le (g k l) (V * covN K a v f (bestCount f') n k l) (V * o)
    linarith
  have hdiag {k} (hk : k ∈ W) : |g k k - V * o'| ≤ 2 * δ₁ * V := by
    have a1 := hT2 (x := (n, k)) ⟨by simp only; omega,
      (mul_le_mul_of_nonneg_left (hw2.2.1 k hk) (Nat.cast_nonneg _)).trans hw2.2.2.1⟩
    rw [Real.dist_eq] at a1
    have a2 := hgc hk hk
    have a3 : |V * covN K a v f (bestCount f') n k k - V * o'| ≤ V * δ₁ := by
      rw [← mul_sub, abs_mul, abs_of_pos hV]; gcongr
    have := abs_sub_le (g k k) (V * covN K a v f (bestCount f') n k k) (V * o')
    linarith
  have hbd {k l} (hk : k ∈ W) (hl : l ∈ W) : |g k l - V * o| ≤ V * B := by
    have a1 {k} (hk : k ∈ W) : gVar (frA K a f n M k) (frB v f n M k) ≤ C1 * (C2 * V) :=
      (hvar hn1 (h0W hk) hM (hdW hk)).trans (by gcongr; exact hsz k (hhalf.2 k hk))
    have a2 := gCov_abs_le (frA K a f n M k) (frA K a f n M l) (frB v f n M k) (frB v f n M l)
    have a3 : |V * o| = V * |o| := by rw [abs_mul, abs_of_pos hV]
    refine (abs_sub _ _).trans ?_
    rw [a3]
    calc _ ≤ (C1 * (C2 * V) + C1 * (C2 * V)) / 2 + V * |o| := by
          gcongr; exact a2.trans (by linarith [a1 hk, a1 hl])
      _ = _ := by simp only [B]; ring
  have key := gCov_cen_close (I := W) (A := frA K a f n M) (b := frB v f n M) (g := g)
    (α := fun _ => 0) (c := 0) (o := V * o) (ε := 2 * δ₁ * V) (B := V * B) (T := T1) hhalf.1
    (fun m _ k _ => by simp [g]) (by positivity) (by positivity) (fun m hm k hk => hbd hm hk)
    (fun m hm k hk h => hdist hm hk h) hm hm'
  have hWpos : (0:ℝ) < W.card := by exact_mod_cast Finset.card_pos.mpr hhalf.1
  have hsmall : V * B * (2 * T1) / W.card ≤ δ₁ * V := by
    rw [div_le_iff₀ hWpos]
    have h1 := hc2.trans hc1.1
    rw [div_le_iff₀ hδ₁] at h1
    calc _ = V * (B * (2 * T1)) := by ring
      _ ≤ V * (W.card * δ₁) := by gcongr
      _ = _ := by ring
  have hδe : δ * V = 11 * δ₁ * V := by simp only [δ₁]; ring
  rw [hδe]
  have k1 := abs_le.mp key
  by_cases h : m = m'
  · subst h
    have k2 := abs_le.mp (hdiag hm)
    rw [ite_eq_left rfl, htau, abs_le]
    constructor <;> nlinarith
  · have k2 := abs_le.mp (hdist hm hm' (hmm.resolve_left h))
    rw [ite_eq_right h, abs_le]
    constructor <;> nlinarith

end OracleCount.RegularSecond.Noise
