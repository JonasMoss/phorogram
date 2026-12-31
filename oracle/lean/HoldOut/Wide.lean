import CountCurve.WideRegime
import CountCurve.Packed
import ShortBins.Main
import HoldOut.Merge

/-! # Far above n^(-1/3) the least loss is the least squared bias

The least squared bias over all partitions into bins of width at least w does not depend on n. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.HoldOut
open BinNumber FrequencyRule SharpRisk GeneralPilot CountCurve

variable {f : ℝ → ℝ} {n : ℕ} {w τ C a : ℝ} {R Z : (Fin n → ℝ) → ℝ}
  {c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ}

/-- The partitions into at least one bin, all of width at least w. -/
abbrev Parts (w : ℝ) := Σ k : Numbers w, {c : Fin (k+1) → ℝ // WideCuts w c}

/-- The least squared bias. -/
def base (f : ℝ → ℝ) (w : ℝ) : ℝ := ⨅ p : Parts w, stepLoss f p.2.1 (avg f p.2.1)

theorem base_le (hw : 0 < w) (p : Parts w) : base f w ≤ stepLoss f p.2.1 (avg f p.2.1) :=
  ciInf_le ⟨0, forall_mem_range.mpr fun q => stepLoss_nonneg (q.2.2.cuts hw)⟩ p

theorem base_hind (h : H1Density f) (hw : 0 < w) (hw1 : w ≤ 1) (hc : Fits w τ c) (X : Fin n → ℝ) :
    base f w ≤ hindsight f c X := by
  obtain ⟨k, hk⟩ := hindsight_attained (f := f) (c := c) hw X ⟨1, le_rfl, by simpa using hw1⟩
  have hC := (hc.near k X).wide.cuts hw
  rw [← hk, listLoss, loss_split h hC]
  have := base_le (f := f) hw ⟨k, c k X, (hc.near k X).wide⟩
  have h2 : 0 ≤ ∑ i : Fin (k:ℕ), massErr f X (c k X i.castSucc) (c k X i.succ)^2/(c k X i.succ - c k X i.castSucc) :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (sub_pos.mpr (hC.lt i)).le
  linarith

/-- The mean loss of a histogram with fixed cuts. -/
theorem fixed_mean (h : H1Density f) (hn : 0 < n) (hw : 0 < w) {k : ℕ} {d : Fin (k+1) → ℝ} (hd : WideCuts w d) :
    Integrable (fun X => histLoss f X (cutBins d)) (sampleLaw f n) ∧
    ∫ X, histLoss f X (cutBins d) ∂sampleLaw f n ≤ stepLoss f d (avg f d) + 1/(n*w) := by
  have := sampleLaw_prob h n
  have hD := h.dens
  have hC := hd.cuts hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv (i : Fin k) := hD.mass_var (n := n) hn (hC.mem i.castSucc).1 (hC.lt i).le (hC.mem i.succ).2
  have e : (fun X : Fin n → ℝ => histLoss f X (cutBins d)) = fun X => stepLoss f d (avg f d) +
      ∑ i : Fin k, massErr (ext f) X (d i.castSucc) (d i.succ)^2/(d i.succ - d i.castSucc) := by
    funext X; rw [loss_split h hC]; simp only [massErr_ext hC]
  have hi (i : Fin k) : Integrable (fun X => massErr (ext f) X (d i.castSucc) (d i.succ)^2/
      (d i.succ - d i.castSucc)) (sampleLaw f n) := by
    have := (hv i).1.div_const (d i.succ - d i.castSucc); rw [h.law_ext] at this; exact this
  have hI := (integrable_const (μ := sampleLaw f n) (stepLoss f d (avg f d))).add
    (integrable_finsetSum Finset.univ fun i _ => hi i)
  rw [e]
  refine ⟨hI, ?_⟩
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const, probReal_univ, one_smul]
  gcongr
  have h1 (i : Fin k) : ∫ X, massErr (ext f) X (d i.castSucc) (d i.succ)^2/(d i.succ - d i.castSucc) ∂sampleLaw f n ≤
      1/(n*w)*(prim (ext f) (d i.succ) - prim (ext f) (d i.castSucc)) := by
    have h2 := (hv i).2
    rw [h.law_ext] at h2
    rw [integral_div]
    have h3 : 0 ≤ ∫ X, massErr (ext f) X (d i.castSucc) (d i.succ)^2 ∂sampleLaw f n :=
      integral_nonneg fun X => sq_nonneg _
    calc _ ≤ ((prim (ext f) (d i.succ) - prim (ext f) (d i.castSucc))/n)/w :=
          div_le_div₀ (h3.trans h2) h2 hw (hd.wide i)
      _ = _ := by field_simp
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [← Finset.mul_sum, sum_steps fun j => prim (ext f) (d j), hC.first, hC.last,
    prim_ext (by simp), prim_ext (by simp)]
  simp [prim, h.mass]

theorem sq_young {x z y e : ℝ} (he : 0 < e) (hz : 0 ≤ z) (hy : 0 ≤ y) (h : x^2 ≤ z*y) : |x| ≤ z/(4*e) + e*y := by
  have h0 : 0 ≤ z/(4*e) := by positivity
  refine abs_le_of_sq_le_sq (h.trans ?_) (by positivity)
  have : (z/(4*e) + e*y)^2 = z*y + (z/(4*e) - e*y)^2 := by field_simp; ring
  rw [this]; linarith [sq_nonneg (z/(4*e) - e*y)]

/-- The least loss against the loss with any fixed cuts. -/
theorem hind_fixed (H : Control f n w C a R Z) (h : H1Density f) (hw : 0 < w) (hC : 0 < C)
    (hc : Fits w τ c) (p : Parts w) {e : ℝ} (he : 0 < e) (he1 : 2*e*C ≤ 1) : ∀ᵐ X ∂sampleLaw f n,
      (1-2*e*C)*hindsight f c X ≤ (1+2*e*C)*histLoss f X (cutBins p.2.1) + 1/e*Z X + 4*e*C*w^2 + τ := by
  filter_upwards [H.all, H.other] with X h1 h2
  obtain ⟨k, d, hd⟩ := p
  dsimp only
  have hD := hd.cuts hw
  have a1 := (h1 k (c k X) τ k.2.1 k.2.2 (hc.near k X)).1
  have a2 := h2 k d (fit X d) hd
  have hf := h.dens.cont
  have e1 : gapOf f X (cutBins d)/2 = ∑ i, fit X d i*massErr f X (d i.castSucc) (d i.succ) := by
    rw [← gapOf_ext, gapOf, half_gap hD hf]
    simp only [massErr_ext hD]
  have e2 : stepLoss f d (fit X d) = histLoss f X (cutBins d) := by
    rw [← stepLoss_ext hD, ← histLoss_step hD hf, GeneralPilot.histLoss_ext]
  rw [← e1, e2] at a2
  have l1 := histLoss_nonneg f X (cutBins (c k X))
  have l2 := histLoss_nonneg f X (cutBins d)
  have z0 := H.nonneg X
  have b1 := abs_le.mp (sq_young he z0 (by positivity) a1)
  have b2 := abs_le.mp (sq_young he z0 (by positivity) a2)
  have b3 := (hc.near k X).best d hd
  have b4 : hindsight f c X ≤ histLoss f X (cutBins (c k X)) := hindsight_le X k
  have b5 := mul_le_mul_of_nonneg_left b4 (sub_nonneg.mpr he1)
  have e3 : Z X/(4*e) = 1/4*(1/e*Z X) := by field_simp
  rw [e3] at b1 b2
  unfold gapOf at b1 b2
  linarith [b1.2, b2.1]

/-- **The least loss far above n^(-1/3).** -/
theorem wide_base (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {w τ : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hw0 : Tendsto w l (𝓝 0)) (hτ0 : Tendsto (fun i => N i * w i * τ i) l (𝓝 0))
    (hbig : Tendsto (fun i => N i * w i ^ 3) l atTop)
    {c : ∀ i, ∀ k : Numbers (w i), (Fin (N i) → ℝ) → Fin (k + 1) → ℝ}
    (hc : ∀ i, Fits (w i) (τ i) (c i)) :
    Tendsto (fun i => base f (w i)/meanHindsight f (c i)) l (𝓝 1) := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := 4*C + (2+4*C)/a
  have hB : 0 < B := by positivity
  let ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  let e := ε'/(4*B)
  have he : 0 < e := by positivity
  have heB : e*(4*C) + e*((2+4*C)/a) = ε'/4 := by
    have h1 : e*(4*C) + e*((2+4*C)/a) = e*B := by simp only [B]; ring
    rw [h1]; simp only [e]; field_simp
  have he1 : 2*e*C ≤ 1 := by
    have : 0 ≤ e*((2+4*C)/a) := by positivity
    have := min_le_right ε 1
    linarith
  have hlim : Tendsto (fun i => ((2+√C/e)*(N i*w i^3)⁻¹ + (N i*w i*τ i)*(N i*w i^3)⁻¹)/a) l (𝓝 0) := by
    have hinv := hbig.inv_tendsto_atTop
    simpa using ((hinv.const_mul (2+√C/e)).add (hτ0.mul hinv)).div_const a
  filter_upwards [hw0.eventually (gt_mem_nhds zero_lt_one), hw0.eventually (gt_mem_nhds hw₀),
    hbig.eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds (show 0 < ε'/4 by positivity))] with i h1 h2 h3 h4
  have hp := hw i
  have hN : (0:ℝ) ≤ N i := Nat.cast_nonneg _
  have h5 : (N i:ℝ)*w i^3 ≤ N i*w i := mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le h1.le three_ne_zero) hN
  have h6 : (2:ℝ) ≤ N i := by nlinarith
  have hN0 : (0:ℝ) < N i := by linarith
  have h7 : 2 ≤ N i := by exact_mod_cast h6
  obtain ⟨R, Z, H⟩ := hctl (N i) h7 (w i) hp h2.le (by linarith)
  have hprob := sampleLaw_prob h.h1 (N i)
  have hH := ShortBins.hind_int h.h1 hp h1.le (hc i)
  set x := w i
  let o : Numbers x := ⟨1, le_rfl, by simpa using h1.le⟩
  have : Nonempty (Parts x) := ⟨⟨o, evenCuts _, evenCuts_wide o.2.1 o.2.2⟩⟩
  have g1 : a*x^2 ≤ meanHindsight f (c i) := by
    have := integral_mono_ae (integrable_const (a*x^2)) hH ((H.width_le h.h1 hp hC ha (hc i)).mono fun X hX => by
      obtain ⟨o, ho⟩ := hindsight_attained (f := f) (c := c i) hp X o
      have := hX o
      rw [← ho]
      rw [le_div_iff₀ ha] at this; linarith)
    simpa [meanHindsight] using this
  have g2 : base f x ≤ meanHindsight f (c i) := by
    have := integral_mono (integrable_const _) hH (base_hind h.h1 hp h1.le (hc i))
    simpa [meanHindsight] using this
  obtain ⟨p, hp0⟩ := exists_lt_of_ciInf_lt (show base f x < base f x + e*x^2 by
    linarith [show 0 < e*x^2 by positivity])
  obtain ⟨j1, j2⟩ := fixed_mean h.h1 (n := N i) (by omega) hp p.2.2
  have hZ := H.Z_int h.h1
  have g3 := integral_mono_ae (hH.const_mul (1-2*e*C)) ((((j1.const_mul (1+2*e*C)).add (hZ.const_mul (1/e))).add
    (integrable_const (4*e*C*x^2))).add (integrable_const (τ i))) (hind_fixed H h.h1 hp hC (hc i) p he he1)
  simp only [Pi.add_apply] at g3
  have i1 := j1.const_mul (1+2*e*C)
  have i2 := hZ.const_mul (1/e)
  rw [integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
    integral_add (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul,
    integral_const_mul] at g3
  simp only [integral_const, probReal_univ, one_smul] at g3
  have g4 : ∫ Y, Z Y ∂sampleLaw f (N i) ≤ √C/(N i*x) := by
    have h2 := (mean_sqrt (μ := sampleLaw f (N i)) H.int (fun X => sq_nonneg _)
      (M := C) (a := 1/(N i*x)) (by positivity) (H.mean.trans_eq (by ring))).2
    simp only [Real.sqrt_sq (H.nonneg _)] at h2
    exact h2.trans_eq (by ring)
  change (1-2*e*C)*meanHindsight f (c i) ≤ _ at g3
  set M := meanHindsight f (c i)
  have hM : 0 < M := (show 0 < a*x^2 by positivity).trans_le g1
  set s := 1/((N i:ℝ)*x) with hs
  have hs0 : 0 < s := by positivity
  have g5 : ∫ X, histLoss f X (cutBins p.2.1) ∂sampleLaw f (N i) ≤ M + e*x^2 + s := by linarith
  have g6 := mul_le_mul_of_nonneg_left g5 (show 0 ≤ 1+2*e*C by positivity)
  have g7 := mul_le_mul_of_nonneg_left g4 (show 0 ≤ 1/e by positivity)
  have g8 : 2*e*C*(e*x^2+s) ≤ 1*(e*x^2+s) := mul_le_mul_of_nonneg_right he1 (by positivity)
  have g9 : ∫ X, histLoss f X (cutBins p.2.1) ∂sampleLaw f (N i) ≤ base f x + e*x^2 + s := by linarith
  have g10 : 2*e*C*(∫ X, histLoss f X (cutBins p.2.1) ∂sampleLaw f (N i)) ≤ 2*e*C*(M+e*x^2+s) := by gcongr
  have k1 : e*(2+4*C)*x^2 ≤ e*((2+4*C)/a)*M := by
    calc _ = e*((2+4*C)/a)*(a*x^2) := by field_simp
      _ ≤ _ := by gcongr
  have k2 : (2+√C/e)*s + τ i ≤ ε'/4*M := by
    have k3 : (2+√C/e)*s + τ i = ((2+√C/e)*(N i*x^3)⁻¹ + (N i*x*τ i)*(N i*x^3)⁻¹)/a*(a*x^2) := by
      rw [hs]; field_simp
    rw [k3]
    calc _ ≤ ε'/4*(a*x^2) := mul_le_mul_of_nonneg_right h4.le (by positivity)
      _ ≤ _ := by gcongr
  have k4 : 1/e*(√C/(N i*x)) = √C/e*s := by rw [hs]; field_simp
  have k5 : (e*(4*C) + e*((2+4*C)/a))*M = ε'/4*M := by rw [heB]
  have k6 : M - base f x ≤ ε'/2*M := by linarith
  rw [Real.dist_eq, div_sub_one hM.ne', abs_div, abs_of_pos hM, div_lt_iff₀ hM, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr g2)]
  have : ε'*M ≤ ε*M := by gcongr; exact min_le_left _ _
  have : 0 < ε'*M := by positivity
  linarith

/-- **Stability far above n^(-1/3).** -/
theorem wide_sizes (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {b : ℕ → ℕ} {w τ : ℕ → ℝ}
    {c : ∀ n, ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ}
    {a : ∀ n, ∀ k : Numbers (w n), (Fin (b n) → ℝ) → Fin (k + 1) → ℝ} (hb : Close b)
    (hw : ∀ n, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0)) (hτ : ∀ n, 0 ≤ τ n)
    (hτ0 : Tendsto (fun n : ℕ => n*w n*τ n) atTop (𝓝 0))
    (hc : ∀ n, Fits (w n) (τ n) (c n)) (ha : ∀ n, Fits (w n) (τ n) (a n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun i => (φ i:ℝ)*w (φ i)^3) atTop atTop) :
    Tendsto (fun i => meanHindsight f (a (φ i))/meanHindsight f (c (φ i))) atTop (𝓝 1) := by
  have ht := hφ.tendsto_atTop
  have e1 := wide_base h hne (fun i => hw (φ i)) (hw0.comp ht) (hτ0.comp ht) hlim (fun i => hc (φ i))
  have hr := (hb.ratio.comp ht).eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
  have e2 := wide_base h hne (N := fun i => b (φ i)) (fun i => hw (φ i)) (hw0.comp ht) ?_ ?_ (fun i => ha (φ i))
  · refine (e1.div e2 one_ne_zero |>.congr' ?_).trans (by rw [div_one])
    filter_upwards [e1.eventually_ne one_ne_zero] with i h1
    have h2 : base f (w (φ i)) ≠ 0 := fun h0 => h1 (by rw [h0, zero_div])
    simp only [Pi.div_apply]
    rw [div_div_div_eq, mul_comm (meanHindsight f (c (φ i))), mul_div_mul_left _ _ h2]
  · refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ (hτ0.comp ht)
    · have := hw (φ i); have := hτ (φ i); positivity
    · filter_upwards [ht.eventually hb.lt] with i h1
      have := hw (φ i); have := hτ (φ i)
      simp only [Function.comp]
      gcongr
  · refine tendsto_atTop_mono' atTop ?_ (hlim.atTop_div_const two_pos)
    filter_upwards [hr, ht.eventually_gt_atTop 0] with i h1 h2
    have h3 : (0:ℝ) < φ i := by exact_mod_cast h2
    simp only [Function.comp] at h1
    rw [lt_div_iff₀ h3] at h1
    have := pow_pos (hw (φ i)) 3
    nlinarith

end OracleCount.HoldOut
