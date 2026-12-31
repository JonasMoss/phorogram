import CountCurve.FewBins
import FewKnots.Menu

/-! # The largest number of bins

If 1/w is a whole number, the largest number of bins leaves only equal bins. In general the loss of
all fits with k w close to one is close to that of equal bins of width w. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {f : ℝ → ℝ} {n k : ℕ} {c : Fin (k+1) → ℝ}

/-- The loss of a fit is the loss of the averages plus the squared errors. -/
theorem loss_split (h : H1Density f) (hc : BinNumber.Cuts c) (X : Fin n → ℝ) :
    histLoss f X (cutBins c) = stepLoss f c (avg f c) +
      ∑ i : Fin k, massErr f X (c i.castSucc) (c i.succ)^2/(c i.succ - c i.castSucc) := by
  have hf := h.dens.cont
  have key : ∀ (g : ℝ) (a b : ℝ), ∫ x in a..b, (g - ext f x)^2 =
      g^2*(b-a) - 2*g*(prim (ext f) b - prim (ext f) a) + ∫ x in a..b, ext f x^2 := by
    intro r a b
    have e : (fun x => (r - ext f x)^2) = fun x => (r^2 - 2*r*ext f x) + ext f x^2 := by
      funext x; ring
    rw [e, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub intervalIntegrable_const
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, prim_sub hf, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← fit_loss h hc X, ← stepLoss_ext hc (fit X c), ← stepLoss_ext hc (avg f c), stepLoss, stepLoss,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 := (sub_pos.mpr (hc.lt i)).ne'
  rw [key, key, prim_ext (hc.mem _), prim_ext (hc.mem _)]
  unfold avg fit sampleHeight massErr
  field_simp
  ring

/-- The leading constant of the loss of the largest number of bins, times n w. -/
def packedLoss (f : ℝ → ℝ) (c : ℝ) : ℝ := 1 + c^3/12*∫ x in (0:ℝ)..1, (deriv f x)^2

/-- The squared bias of k equal bins. -/
theorem even_bias_limit (h : H1Density f) :
    Tendsto (fun k : ℕ => (k:ℝ)^2*stepLoss f (evenCuts k) (avg f (evenCuts k))) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, (deriv f x)^2)/12)) := by
  have hr : GridGeneral.Placement (fun _ => (1:ℝ)) 1 :=
    ⟨intervalIntegrable_const, ae_of_all _ fun _ => le_rfl, by simp⟩
  have hp : ∀ K : ℕ, 0 < K → FewKnots.PlacedBy (fun _ => (1:ℝ)) (fun j => (j:ℝ)/K) K := by
    intro K hK
    have hK' : (0:ℝ) < K := by exact_mod_cast hK
    refine ⟨⟨fun i j hij _ => ?_, by simp, by field_simp⟩, fun i _ => by simp [prim]⟩
    have : (i:ℝ) < j := by exact_mod_cast hij
    gcongr
  have h1 := FewKnots.menu_bias_limit h one_pos hr (p := fun K j => (j:ℝ)/K) hp
  simp only [one_pow, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  congr 1
  unfold FewKnots.cellBias stepLoss
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : evenCuts K i.castSucc = (i:ℝ)/K := by simp [evenCuts]
  have e2 : evenCuts K i.succ = ((i+1:ℕ):ℝ)/K := by simp [evenCuts]
  unfold avg SharpRisk.bias
  rw [e1, e2]
  refine intervalIntegral.integral_congr fun x _ => ?_
  dsimp only
  ring

/-- The loss of the equal bins of width 1/T, for T the largest number of bins. -/
theorem even_top (h : FactorFour.Density f) {c : ℝ} (hc : 0 < c) {v : ℕ → ℝ}
    (hv : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*v n) atTop (𝓝 c)) {T : ℕ → ℕ}
    (hT : ∀ᶠ n in atTop, T n*v n = 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ε ≤ |n*v n*histLoss f X (cutBins (evenCuts (T n))) - packedLoss f c|} ≤
        ε := by
  have H := h.h1
  obtain ⟨L, hL0, hL⟩ := exists_lip h
  obtain ⟨F', hF'⟩ := density_bound H
  let F := max F' 1
  have hF : ∀ x, ext f x ≤ F := fun x => (hF' x).trans (le_max_left _ _)
  have hF1 : 1 ≤ F := le_max_right _ _
  let t := ε/8
  have ht : 0 < t := by positivity
  -- the bias
  have wz := width_window hc one_pos hv
  have Tinf : Tendsto T atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [hT, width_window hc (show (0:ℝ) < 1/(N+1) by positivity) hv] with n h1 h2
    obtain ⟨-, h3, h4, -⟩ := h2
    rw [le_div_iff₀ (by positivity)] at h4
    have : (N:ℝ) ≤ T n := by
      have h5 : v n*((N:ℝ)+1) ≤ T n*v n := by linarith
      rw [mul_comm] at h5
      linarith [le_of_mul_le_mul_right h5 h3]
    exact_mod_cast this
  have bias := ((even_bias_limit H).comp Tinf).mul (cube_limit hv)
  have bias' : ∀ᶠ n : ℕ in atTop,
      |n*v n*stepLoss f (evenCuts (T n)) (avg f (evenCuts (T n))) - (packedLoss f c - 1)| ≤ t := by
    filter_upwards [(Metric.tendsto_nhds.mp bias t ht), hT, wz] with n h1 h2 h3
    rw [Real.dist_eq] at h1
    simp only [Function.comp] at h1
    have e1 : (T n:ℝ)^2*stepLoss f (evenCuts (T n)) (avg f (evenCuts (T n)))*((n:ℝ)*v n^3) =
        (T n*v n)^2*(n*v n*stepLoss f (evenCuts (T n)) (avg f (evenCuts (T n)))) := by ring
    rw [e1, h2, one_pow, one_mul] at h1
    unfold packedLoss
    convert h1.le using 2
    ring
  -- the linear term
  have hexp : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  let K := (c^3+1)*L^2
  have hK : 0 ≤ K := by positivity
  obtain ⟨s₀, hs₀⟩ := (hexp.eventually (gt_mem_nhds
    (show 0 < ε/2/(2*Real.exp (F*K)) by positivity))).exists_forall_of_atTop
  filter_upwards [even_likely h hc hv one_pos (half_pos hε) ht, bias', hT, wz,
    (cube_limit hv).eventually (gt_mem_nhds (lt_add_one _)),
    width_window hc (show 0 < min (min ((1/(12*(F+1)))^2) ((t/(|s₀|+1))^2)) (1/(8*(L+1))) by
      positivity) hv] with n h1 h2 h3 h4 h5 hsm
  obtain ⟨n2, hpos, -, hone, -⟩ := h4
  obtain ⟨-, -, hle, -⟩ := hsm
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  obtain ⟨w1, w1'⟩ := le_min_iff.mp w1
  change (n:ℝ)*v n^3 < c^3+1 at h5
  generalize v n = v at *
  generalize T n = T at *
  have := sampleLaw_prob H n
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h] at h3; simp at h3
    · exact h
  have hT' : (0:ℝ) < T := by exact_mod_cast hT0
  have eT : 1/(T:ℝ) = v := by rw [div_eq_iff hT'.ne', mul_comm]; exact h3.symm
  have hsq := Real.sqrt_pos.mpr hpos
  have r1 : √v ≤ 1/(12*(F+1)) := Real.sqrt_le_iff.mpr ⟨by positivity, w1⟩
  have r2 : √v ≤ t/(|s₀|+1) := Real.sqrt_le_iff.mpr ⟨by positivity, w1'⟩
  rw [le_div_iff₀ (by positivity)] at r1 r2 w2
  have hsmall : 2*√(2*(L^2*v^2)) + 6*F*√v ≤ 1 := by
    have h1 : √(2*(L^2*v^2)) ≤ 1/4 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have h2 : L*v ≤ 1/8 := by nlinarith
      have h3 : (L*v)^2 ≤ (1/8)^2 := pow_le_pow_left₀ (by positivity) h2 2
      have e : L^2*v^2 = (L*v)^2 := by ring
      rw [e]; linarith
    nlinarith
  have avgL : stepLoss f (evenCuts T) (avg f (evenCuts T)) ≤ L^2*v^2 := by
    refine (avg_loss hL0 hL H hT0).trans (le_of_eq ?_)
    rw [← eT]; field_simp
  have tail := step_tail (t := t) H hF hn0 hpos (evenCuts_wide hT0 h3.le) avgL hsmall
  have tail' : 2*Real.exp (-(t/√v) + F*(n*v*(L^2*v^2))) ≤ ε/2 := by
    have a1 : s₀ ≤ t/√v := by
      rw [le_div_iff₀ hsq]; nlinarith [le_abs_self s₀]
    have a2 := (hs₀ _ a1).le
    have a3 : F*(n*v*(L^2*v^2)) ≤ F*K := by
      have : n*v*(L^2*v^2) = n*v^3*L^2 := by ring
      rw [this]; simp only [K]; gcongr
    rw [Real.exp_add]
    rw [le_div_iff₀ (by positivity)] at a2
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a3) (Real.exp_pos (-(t/√v))).le
    linarith
  refine (measureReal_mono (s₂ := {X | t ≤ n*v*|∑ i, avg f (evenCuts T) i *
      massErr f X (evenCuts T i.castSucc) (evenCuts T i.succ) - center f X|} ∪
    {X | ∃ k : Numbers v, 1 ≤ k*v ∧
      t ≤ n*v*|gapOf f X (cutBins (evenCuts k)) - 2*center f X - 2*k/n|}) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add (tail.trans tail') h1).trans_eq (by ring)))
  intro X hX
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hno
  obtain ⟨a1, a2⟩ := hno
  have a2 := a2 ⟨T, hT0, h3.le⟩ h3.ge
  change n*v*|gapOf f X (cutBins (evenCuts T)) - 2*center f X - 2*T/n| < t at a2
  have b1 := scaled_abs (mul_pos hn' hpos) a1.le
  have b2 := scaled_abs (mul_pos hn' hpos) a2.le
  have e1 := even_gap H hT0 X
  have e2 := loss_split H (evenCuts_cuts hT0) X
  simp only [evenCuts_len hT0] at e2
  rw [← Finset.sum_div] at e2
  set S := ∑ i : Fin T, massErr f X (evenCuts T i.castSucc) (evenCuts T i.succ)^2
  set A := ∑ i, avg f (evenCuts T) i * massErr f X (evenCuts T i.castSucc) (evenCuts T i.succ)
  have e3 : S/(1/(T:ℝ)) = T*S := by field_simp
  rw [e3] at e2
  have e4 : n*v*(gapOf f X (cutBins (evenCuts T)) - 2*center f X - 2*T/n) =
      2*(n*v*(A - center f X)) + 2*(n*v*(T*S)) - 2 := by
    have : gapOf f X (cutBins (evenCuts T)) = 2*(A + T*S) := by linarith
    have h7 : n*v*(2*T/n) = 2*(T*v) := by field_simp
    rw [mul_sub, h7, h3, this]; ring
  rw [e4] at b2
  have hX' : ε ≤ |n*v*histLoss f X (cutBins (evenCuts T)) - packedLoss f c| := hX
  refine absurd hX' (not_le.mpr ?_)
  rw [e2, mul_add]
  rw [abs_le] at h2
  rw [abs_lt]
  constructor <;> simp only [t] at * <;> linarith [h2.1, h2.2, b1.1, b1.2, b2.1, b2.2]

end OracleCount.CountCurve
