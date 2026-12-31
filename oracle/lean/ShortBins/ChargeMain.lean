import ShortBins.ChargeRule
import Mathlib.Tactic

/-! # The charge on the short bins matches hindsight at the smallest widths -/

open MeasureTheory Set Filter
open scoped Topology
set_option maxRecDepth 4000
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot FrequencyRule BinNumber CountCurve

variable {f : ℝ → ℝ}

/-- The bound at one n, with x = n^(1/64). -/
theorem charge_at (h : H1Density f) {F a : ℝ} (hF0 : 0 ≤ F) (hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F) (ha0 : 0 < a)
    {n : ℕ} {w τ x B D : ℝ} (hx : (n:ℝ) = x^64) (hx1 : 1 ≤ x) (hB : B = 16+8*F) (hD : D = 4*B*(8+2*F))
    (ha : ∀ {k : ℕ} (X : Fin n → ℝ) (d : Fin (k+1) → ℝ), 0 < k → WideCuts w d → a/k^2 ≤ histLoss f X (cutBins d))
    (hw : 0 < w) (hu : (n:ℝ)^2*w ≤ x^8) (hτ : τ ≤ 1) (q1 : 2*Real.exp 1*F*Real.exp 1 ≤ x) (q2 : 8 ≤ x)
    (q3 : 2*D ≤ x) (q4 : 4*B < x) (q5 : 3*x^64*Real.exp (-x) ≤ 1/2)
    {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ} {K : (Fin n → ℝ) → Numbers w}
    (hc : Fits w τ c) (hK : ChargedChoice c K) :
    0 < ∫ X, hindsight f c X ∂sampleLaw f n ∧
    ∫ X, hindsight f c X ∂sampleLaw f n ≤ ∫ X, listLoss f c (K X) X ∂sampleLaw f n ∧
    ∫ X, listLoss f c (K X) X ∂sampleLaw f n ≤ (∫ X, hindsight f c X ∂sampleLaw f n)*(1 + 4*(D/x^21) +
      (4*(D/x^21) + 4*(x^64+F)*(3*x^64*Real.exp (-x)))*(2*(16*B^2)*x^18/min 1 a)) := by
  have hx0 : 0 < x := by linarith
  have hn' : (0:ℝ) < n := by rw [hx]; positivity
  have hn : 0 < n := by exact_mod_cast hn'
  have := sampleLaw_prob h n
  have hBp : 16 ≤ B := by linarith
  have hD0 : 0 < D := by rw [hD]; positivity
  have hxn : x ≤ n := by rw [hx]; exact le_self_pow₀ hx1 (by norm_num)
  have hn1 : (1:ℝ) ≤ n := hx1.trans hxn
  have pw {i j : ℕ} (hij : i ≤ j) : x^i ≤ x^j := pow_le_pow_right₀ hx1 hij
  have hwn : w ≤ 1/n := by
    rw [le_div_iff₀ hn']
    have : (n:ℝ)*(w*n) ≤ n*1 := by
      calc _ = (n:ℝ)^2*w := by ring
        _ ≤ x^8 := hu
        _ ≤ x^64 := pw (by norm_num)
        _ = _ := by rw [hx, mul_one]
    exact le_of_mul_le_mul_left this hn'
  have hw1 : w ≤ 1 := hwn.trans (by rw [div_le_one hn']; exact hn1)
  obtain ⟨t, ht⟩ : ∃ t, t = ⌈x⌉₊ := ⟨_, rfl⟩
  have t1 : x ≤ t := ht ▸ Nat.le_ceil x
  have t2 : (t:ℝ) ≤ 2*x := by have := Nat.ceil_lt_add_one hx0.le; rw [← ht] at this; linarith
  have t0 : (0:ℝ) < t := by linarith
  have tp : 0 < t := by exact_mod_cast t0
  obtain ⟨E, hE, hT, hP⟩ := tame_prob (η := 1/x^31) hn h hF0 hF tp (by positivity)
  have hp : (sampleLaw f n).real E ≤ 3*x^64*Real.exp (-x) := by
    refine hP.trans ?_
    have g1 : (2*Real.exp 1*F/t)^t ≤ Real.exp (-x) := by
      have g2 : 2*Real.exp 1*F/t ≤ Real.exp (-1) := by
        rw [div_le_iff₀ t0, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos 1)]; linarith
      calc _ ≤ (Real.exp (-1))^t := pow_le_pow_left₀ (by positivity) g2 t
        _ = Real.exp (-t) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have g3 : Real.exp (-2*n*(1/x^31)^2) ≤ Real.exp (-x) := by
      refine Real.exp_le_exp.mpr ?_
      have : -2*(n:ℝ)*(1/x^31)^2 = -(2*x^2) := by rw [hx]; field_simp
      rw [this]; nlinarith
    have g4 : 1 ≤ x^64 := one_le_pow₀ hx1
    have g5 := Real.exp_pos (-x)
    calc _ ≤ x^64*Real.exp (-x) + 2*Real.exp (-x) := by rw [hx] at g3 ⊢; gcongr
      _ ≤ _ := by nlinarith
  have huM : x^8*t ≤ 2*x^9 := by
    calc _ ≤ x^8*(2*x) := by gcongr
      _ = _ := by ring
  have hδ : 2*(2*t*(2*(1/x^31)) + F*t/n)*((16+8*F)*(x^8*t)) ≤ D/x^21 := by
    have g1 : 2*t*(2*(1/x^31)) ≤ 8*(1/x^30) := by
      calc _ ≤ 2*(2*x)*(2*(1/x^31)) := by gcongr
        _ = _ := by field_simp; ring
    have g2 : F*t/n ≤ 2*F*(1/x^30) := by
      have : (1:ℝ)/x^63 ≤ 1/x^30 := one_div_le_one_div_of_le (by positivity) (pw (by norm_num))
      calc _ ≤ F*(2*x)/x^64 := by rw [hx]; gcongr
        _ = 2*F*(1/x^63) := by field_simp
        _ ≤ _ := by gcongr
    rw [← hB]
    calc _ ≤ 2*(8*(1/x^30) + 2*F*(1/x^30))*(B*(2*x^9)) := by gcongr
      _ = _ := by rw [hD]; field_simp; ring
  have hδ1 : D/x^21 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    have : x^1 ≤ x^21 := pw (by norm_num)
    linarith
  have hbig : 2*((16+8*F)*(x^8*t)) < n := by
    rw [← hB]
    calc _ ≤ 2*(B*(2*x^9)) := by gcongr
      _ = 4*B*x^9 := by ring
      _ < x*x^9 := by gcongr
      _ = x^10 := by ring
      _ ≤ x^64 := pw (by norm_num)
      _ = _ := hx.symm
  have hm : 0 < min 1 a := lt_min one_pos ha0
  obtain ⟨l, hl⟩ : ∃ l, l = min 1 a/((16*B^2)*x^18) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one (by positivity)]
    refine (min_le_left _ _).trans ?_
    have := one_le_pow₀ (n := 18) hx1
    nlinarith
  have hl2 : l*(2*((16+8*F)*(x^8*t)))^2 ≤ a := by
    rw [← hB]
    calc _ ≤ l*(2*(B*(2*x^9)))^2 := by gcongr
      _ = min 1 a := by rw [hl]; field_simp; ring
      _ ≤ a := min_le_right _ _
  have h4t : 4*(t:ℝ) ≤ n := by
    rw [hx]
    calc _ ≤ 8*x := by linarith
      _ ≤ x*x := by gcongr
      _ = x^2 := by ring
      _ ≤ _ := pw (by norm_num)
  have h4s : 4*(2*(1/x^31)) ≤ 1 := by
    have : x^1 ≤ x^31 := pw (by norm_num)
    rw [← mul_assoc, mul_one_div, div_le_one (by positivity)]; linarith
  obtain ⟨r1, r2⟩ := hK.mean (l := l) hn h hF0 hF hw hwn hw1 (one_le_pow₀ hx1) hu (by linarith) h4t h4s hτ hc hδ hδ1
    (by positivity) ha hbig hl1 hl2 hl0.le hE hT hp
  set H := ∫ X, hindsight f c X ∂sampleLaw f n
  have r3 : l/2 ≤ H := by nlinarith
  have hH : 0 < H := by linarith
  refine ⟨hH, ?_, ?_⟩
  · refine integral_mono (hind_int h hw hw1 hc) ?_ fun X => hindsight_le X _
    obtain ⟨M', hM'⟩ := los_bound h hw one_pos hc
    refine Integrable.of_bound (choice_meas hK.meas h hw hc).aestronglyMeasurable M' (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ listLoss f c (K X) X from histLoss_nonneg _ _ _)]
    have := hM' (K X) X
    rwa [los, div_one] at this
  · have e : 2*(16*B^2)*x^18/min 1 a = 1/(l/2) := by rw [hl]; field_simp
    have r4 : 1 ≤ H*(1/(l/2)) := by rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    rw [e]
    set R := 4*(D/x^21) + 4*(x^64+F)*(3*x^64*Real.exp (-x)) with hR
    have hR0 : 0 ≤ R := by positivity
    have r5 : R*1 ≤ R*(H*(1/(l/2))) := by gcongr
    calc _ ≤ (1+4*(D/x^21))*H + 4*(D/x^21) + 4*(n+F)*(3*x^64*Real.exp (-x)) := r1
      _ = (1+4*(D/x^21))*H + R := by rw [hR, hx]; ring
      _ ≤ (1+4*(D/x^21))*H + R*(H*(1/(l/2))) := by linarith
      _ = _ := by ring

/-- **A charge on the bins of width at most 1/n.** Let f be a density on [0,1] that is absolutely
continuous with a square-integrable derivative, and not uniform. Let 0 < w and n² w ≤ n^(1/8) for all
large n; w may be as small as one likes. For every k with k w ≤ 1 fit k bins of width at least w, with
a training score within τ ≤ 1 of the least possible. Let K minimise the training score plus
2 ∑ N²/(n² |I|) over the fitted bins I with |I| ≤ 1/n, where N is the number of observations in I. This
uses the sample only.

Then the mean loss at K divided by the mean of the least loss over k tends to one. -/
theorem charge_matches (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {w τ : ℕ → ℝ}
    (hw : ∀ᶠ n : ℕ in atTop, 0 < w n ∧ n^2*w n ≤ (n:ℝ)^(1/8:ℝ)) (hτ : ∀ᶠ n in atTop, τ n ≤ 1)
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ} {K : ∀ n, (Fin n → ℝ) → Numbers (w n)}
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (hK : ∀ n, ChargedChoice (c n) (K n)) :
    Tendsto (fun n => (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) /
      ∫ X, hindsight f (c n) X ∂sampleLaw f n) atTop (𝓝 1) := by
  obtain ⟨F, hFb⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  have hF : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ F := fun x hx => by
    have := hFb x hx
    rw [ext_eq hx] at this
    exact (le_abs_self _).trans this
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hFb 0 (by simp))
  obtain ⟨a, ha0, ha⟩ := least_bias h hne hF
  obtain ⟨B, hB⟩ : ∃ B, B = 16+8*F := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 4*B*(8+2*F) := ⟨_, rfl⟩
  have hm : 0 < min 1 a := lt_min one_pos ha0
  have hxt : Tendsto (fun n : ℕ => (n:ℝ)^(1/64:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have ex (m : ℕ) : Tendsto (fun x : ℝ => x^m*Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have inv (m : ℕ) (hm : m ≠ 0) : Tendsto (fun x : ℝ => 1/x^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hm)
  have lim : Tendsto (fun x : ℝ => 1 + 4*(D/x^21) + (4*(D/x^21) + 4*(x^64+F)*(3*x^64*Real.exp (-x)))*
      (2*(16*B^2)*x^18/min 1 a)) atTop (𝓝 1) := by
    have h1 := ((((inv 21 (by norm_num)).const_mul (4*D)).const_add 1).add
      ((inv 3 (by norm_num)).const_mul (4*D*(2*(16*B^2)/min 1 a)))).add
      (((ex 146).const_mul (12*(2*(16*B^2)/min 1 a))).add ((ex 82).const_mul (12*F*(2*(16*B^2)/min 1 a))))
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
    ring
  have hp : ∀ᶠ x : ℝ in atTop, 3*x^64*Real.exp (-x) ≤ 1/2 := by
    have := (ex 64).const_mul 3
    rw [mul_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx
    rw [mul_assoc]; exact hx.le
  have key : ∀ᶠ n : ℕ in atTop, 1 ≤ (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) /
      (∫ X, hindsight f (c n) X ∂sampleLaw f n) ∧ (∫ X, listLoss f (c n) (K n X) X ∂sampleLaw f n) /
      (∫ X, hindsight f (c n) X ∂sampleLaw f n) ≤ (fun x : ℝ => 1 + 4*(D/x^21) + (4*(D/x^21) +
        4*(x^64+F)*(3*x^64*Real.exp (-x)))*(2*(16*B^2)*x^18/min 1 a)) ((n:ℝ)^(1/64:ℝ)) := by
    filter_upwards [hw, hτ, hxt.eventually_ge_atTop (2*Real.exp 1*F*Real.exp 1), hxt.eventually_ge_atTop 8,
      hxt.eventually_ge_atTop (2*D), hxt.eventually_gt_atTop (4*B), hxt.eventually hp]
      with n ⟨w1, w2⟩ t1 q1 q2 q3 q4 q5
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have e1 : (n:ℝ) = ((n:ℝ)^(1/64:ℝ))^64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    have e2 : (n:ℝ)^(1/8:ℝ) = ((n:ℝ)^(1/64:ℝ))^8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    obtain ⟨g1, g2, g3⟩ := charge_at h hF0 hF ha0 e1 (by linarith) hB hD
      (fun X d hk hd => ha X d w1 hk hd) w1 (e2 ▸ w2) t1 q1 q2 q3 q4 q5 (hc n) (hK n)
    exact ⟨(one_le_div g1).mpr g2, by rw [div_le_iff₀ g1, mul_comm]; exact g3⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lim.comp hxt)
    (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

end OracleCount.ShortBins
