module

public import LineCount.Exhaust
public import LineUpper.Greatest
import Mathlib.Tactic

/-! # The number of bins and their contents on the line and on [0,∞)

`line_count_law`: for all fits close enough to the least loss, the number m of occupied bins is
close to `countC` ∫(f|f'|)^{1/3} n^{2/3}, and the shares of the bins with k observations are
close to the Borel masses in total variation, with probability tending to one. `half_count_law` is
the same for [0,∞), where f(0) > 0 is allowed. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ} {J : Set ℝ} {u w r₀ ε : ℝ} {n : ℕ} {X : Fin n → ℝ}

/-! ### The integral of the rate -/

theorem rate_nonneg (h : H1On J f) (x : ℝ) : 0 ≤ rate f x :=
  Real.rpow_nonneg (mul_nonneg (h.density.nonneg x) (abs_nonneg _)) _

theorem rate_int (h : H1On J f) (hu : u ∈ J) (hw : 0 ≤ w) :
    IntervalIntegrable (rate f) volume u (u+w) := by
  have hle : u ≤ u+w := by linarith
  have hc := (h.ac u hu _ hle).continuousOn
  have hfd := (h.ac u hu _ hle).intervalIntegrable_deriv
  have h1 : IntervalIntegrable (fun x => 1 + f x*|deriv f x|) volume u (u+w) :=
    intervalIntegrable_const.add (hfd.abs.continuousOn_mul hc)
  refine h1.mono_fun ?_ (Eventually.of_forall fun x => ?_)
  · have h2 : AEMeasurable f volume := h.density.integrable.aestronglyMeasurable.aemeasurable
    have h3 : AEMeasurable (rate f) volume :=
      (h2.mul (continuous_abs.measurable.comp (measurable_deriv f)).aemeasurable).pow_const _
    exact h3.aestronglyMeasurable.restrict
  · have h0 : 0 ≤ f x*|deriv f x| := mul_nonneg (h.density.nonneg x) (abs_nonneg _)
    show ‖rate f x‖ ≤ ‖1 + f x*|deriv f x|‖
    rw [Real.norm_of_nonneg (rate_nonneg h x), Real.norm_of_nonneg (by positivity)]
    unfold rate
    rcases le_total (f x*|deriv f x|) 1 with h4 | h4
    · linarith [Real.rpow_le_one h0 h4 (show (0:ℝ) ≤ 1/3 by norm_num)]
    · have := Real.rpow_le_rpow_of_exponent_le h4 (show (1/3:ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at this
      linarith

/-- The rate on the window. -/
theorem Good.part (h : H1On J f) (hG : Good J f r₀ ε u w) :
    Integrable ((Icc u (u+w)).indicator (rate f)) ∧
      (∫ x, (Icc u (u+w)).indicator (rate f) x) = ∫ x in u..u+w, rate f x := by
  have hle : u ≤ u+w := by linarith [hG.pos]
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
    (rate_int h hG.mem hG.pos.le)
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mpr h1, ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hle]

theorem Good.agree (hG : Good J f r₀ ε u w) {x : ℝ} (hx : |x| ≤ r₀) :
    rate f x = (Icc u (u+w)).indicator (rate f) x := by
  by_cases h1 : x ∈ Icc u (u+w)
  · rw [indicator_of_mem h1]
  · rw [indicator_of_notMem h1, rate, hG.cover x hx h1, zero_mul, Real.zero_rpow (by norm_num)]

theorem Good.sub_int (h : H1On J f) {i : ℝ} (hi : 0 ≤ i) (hG : Good J f i ε u w) :
    IntegrableOn (rate f) (Ioc (-i) i) ∧ (∫ x in (-i)..i, rate f x) ≤ ∫ x in u..u+w, rate f x := by
  obtain ⟨p1, p2⟩ := hG.part h
  have hag : EqOn (rate f) ((Icc u (u+w)).indicator (rate f)) (Ioc (-i) i) := fun x hx =>
    hG.agree (abs_le.mpr ⟨hx.1.le, hx.2⟩)
  refine ⟨(integrableOn_congr_fun hag measurableSet_Ioc).mpr p1.integrableOn, ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_fun measurableSet_Ioc hag,
    ← p2]
  exact setIntegral_le_integral p1 (ae_of_all _ fun x => indicator_nonneg
    (fun y _ => rate_nonneg h y) x)

/-- The rate has a positive integral over a good window. -/
theorem Good.rate_pos (h : H1On J f) (hG : Good J f r₀ ε u w) : 0 < ∫ x in u..u+w, rate f x := by
  have hw := hG.pos
  have hle : u ≤ u+w := by linarith
  refine (intervalIntegral.integral_nonneg_of_forall hle (rate_nonneg h)).lt_of_ne fun h0 => ?_
  have h1 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle
    (ae_of_all _ fun x => rate_nonneg h x) (rate_int h hG.mem hw.le)).mp h0.symm
  have hac := h.ac u hG.mem (u+w) hle
  have key : ∀ x ∈ Icc u (u+w), f x = f (u+w) := by
    intro x hx
    have hac2 : AbsolutelyContinuousOnInterval (f*f) x (u+w) := (hac.mul hac).mono (by
      rw [uIcc_of_le hle, uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1)
    have hac1 : AbsolutelyContinuousOnInterval f x (u+w) := hac.mono (by
      rw [uIcc_of_le hle, uIcc_of_le hx.2]; exact Icc_subset_Icc_left hx.1)
    have h2 := hac2.integral_deriv_eq_sub
    have h3 : (∫ t in x..u+w, deriv (f*f) t) = 0 := by
      refine intervalIntegral.integral_zero_ae ?_
      have h4 := (ae_restrict_iff' measurableSet_Ioc).mp h1
      filter_upwards [h4, hac1.ae_differentiableAt] with t ht hd ht'
      rw [uIoc_of_le hx.2] at ht'
      have hd := hd (by rw [uIcc_of_le hx.2]; exact Ioc_subset_Icc_self ht')
      have h5 : rate f t = 0 := ht ⟨hx.1.trans_lt ht'.1, ht'.2⟩
      have h6 : f t*|deriv f t| = 0 := by
        rwa [rate, Real.rpow_eq_zero (mul_nonneg (h.density.nonneg t) (abs_nonneg _))
          (by norm_num)] at h5
      have h7 : f t*deriv f t = 0 := by
        rcases mul_eq_zero.mp h6 with h8 | h8
        · rw [h8, zero_mul]
        · rw [abs_eq_zero.mp h8, mul_zero]
      rw [deriv_mul hd hd]; linarith
    rw [h3] at h2
    have h5 : f (u+w)*f (u+w) = f x*f x := by
      have : (f*f) (u+w) = (f*f) x := by linarith
      exact this
    exact ((mul_self_inj (h.density.nonneg _) (h.density.nonneg _)).mp h5).symm
  obtain ⟨x, hx, hne⟩ := hG.right w hw
  rw [add_sub_cancel_right] at hx
  exact hne (key x hx)

/-! ### Near fits exist -/

theorem exists_nearIn (h : H1On J f) (hX : ∀ i, X i ∈ J) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B, NearIn J f X τ B := by
  rcases h.shape with rfl | rfl
  · exact (exists_lineNear f X hτ).imp fun B hB => nearIn_univ.mpr hB
  let M := 1 + ∑ k, |X k|
  have hk (k) : X k < M := by
    have := Finset.single_le_sum (f := fun k => |X k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)
    simp only [M]; linarith [le_abs_self (X k)]
  have hM : 0 < M := by
    have := Finset.sum_nonneg fun (k : Fin n) (_ : k ∈ Finset.univ) => abs_nonneg (X k)
    simp only [M]; linarith
  have h0 : FitIn (Ici 0) X {(0, M)} := by
    refine ⟨⟨fun e he => ?_, fun e he g hg => ?_, fun k => ?_⟩, fun e he => ?_⟩
    · rw [Finset.mem_singleton.mp he]; exact hM
    · exact .inl ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp hg).symm)
    · exact ⟨_, Finset.mem_singleton_self _, hX k, hk k⟩
    · rw [Finset.mem_singleton.mp he]; exact self_mem_Ici
  let S : Set ℝ := lineLoss f X '' {B | FitIn (Ici 0) X B}
  have hb : BddBelow S := ⟨0, by rintro _ ⟨B, _, rfl⟩; exact lineLoss_nonneg f X B⟩
  obtain ⟨_, ⟨B, hB, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (⟨_, _, h0, rfl⟩ : S.Nonempty) hτ
  exact ⟨B, hB, fun C hC => hlt.le.trans (add_le_add (csInf_le hb ⟨C, hC, rfl⟩) le_rfl)⟩

theorem H1On.obs_mem (h : H1On J f) (n : ℕ) :
    ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), ∀ i, X i ∈ J := by
  have := h.density.prob
  have hJ : MeasurableSet J := by
    rcases h.shape with rfl | rfl
    exacts [.univ, measurableSet_Ici]
  obtain ⟨m1, m2, -, -⟩ := tally_moments (n := n) (ν := tailLaw f) hJ.compl
  rw [real_eq h.density hJ.compl, setIntegral_eq_zero_of_forall_eq_zero h.zero, mul_zero,
    integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun X => Nat.cast_nonneg _) m1] at m2
  filter_upwards [m2] with X hX i
  by_contra hi
  have h5 : 0 < tally X Jᶜ := Finset.card_pos.mpr ⟨i, mem_inside.mpr hi⟩
  have h6 : (tally X Jᶜ:ℝ) = 0 := hX
  exact h5.ne' (by exact_mod_cast h6)

/-! ### One good window -/

/-- The law in the window, and few bins outside. -/
theorem Good.event (h : H1On J f) {μ δ κ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (hκ : 0 < κ) (K : ℕ)
    (hG : Good J f r₀ (μ*δ/2) u w) :
    LMostly f (2*δ) fun n X => (∀ i, X i ∈ J) ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearIn J f X τ B →
      WindowLaw f u w κ K X B ∧ (meets X B (Ico u (u+w))ᶜ : ℝ) ≤ μ*(n:ℝ)^(2/3:ℝ) := by
  have e1 := (h.window_law hG.mem hG.left hG.pos hG.right hG.mass hκ K).and
    (LWHP.of_ae h.obs_mem)
  have e2 : LMostly f δ fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearIn J f X τ B →
      (meets X B (Ico u (u+w))ᶜ : ℝ) ≤ μ*(n:ℝ)^(2/3:ℝ) := by
    refine LMostly.of_mean (c := fun n => μ*(n:ℝ)^(2/3:ℝ)) ?_
    filter_upwards [eventually_gt_atTop 0, (((tendsto_rpow_atTop (show (0:ℝ) < 2/3 by
      norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4/(μ*δ)))] with n hn hR
    have hR : 4/(μ*δ) ≤ (n:ℝ)^(2/3:ℝ) := hR
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    obtain ⟨U, u1, u2, u3⟩ := hG.few n
    refine ⟨by positivity, U, ?_, u1, u2.trans ?_, ?_⟩
    · filter_upwards [u3, h.obs_mem n] with X ⟨τ, hτ, hX⟩ hJ
      obtain ⟨B, hB⟩ := exists_nearIn h hJ hτ
      exact (Nat.cast_nonneg _).trans (hX B hB)
    · rw [div_le_iff₀ (by positivity)] at hR
      linarith
    · filter_upwards [u3] with X ⟨τ, hτ, hX⟩ hU
      exact ⟨τ, hτ, fun B hB => (hX B hB).trans hU⟩
  refine ((e1.mostly hδ).and e2 hδ.le hδ.le).transfer (by linarith)
    (Eventually.of_forall fun n X hX => ?_)
  obtain ⟨⟨⟨τ, hτ, h1⟩, hJ⟩, τ', hτ', h2⟩ := hX
  exact ⟨hJ, min τ τ', lt_min hτ hτ', fun B hB =>
    ⟨h1 B (hB.mono (min_le_left _ _)), h2 B (hB.mono (min_le_right _ _))⟩⟩

/-- A sample with a property that holds with positive probability. -/
theorem LMostly.exists_sample {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {δ : ℝ} (h : LMostly f δ P)
    (hf : SquareDensity f) (hδ : δ < 1) : ∃ n : ℕ, 0 < n ∧ ∃ X, P n X := by
  have := hf.prob
  obtain ⟨n, hn, hn0⟩ := (Filter.Eventually.and h (eventually_gt_atTop 0)).exists
  refine ⟨n, hn0, ?_⟩
  by_contra! hno
  rw [show {X | ¬ P n X} = univ from eq_univ_of_forall hno, measure_univ] at hn
  exact (ENNReal.ofReal_lt_one.mpr hδ).not_ge hn

/-- The integrals over good windows are bounded, since the windows give the same count. -/
theorem Good.compare (h : H1On J f) {r₁ u₁ w₁ : ℝ} (hG : Good J f r₀ (1/16) u w)
    (hG₁ : Good J f r₁ (1/16) u₁ w₁) :
    (∫ x in u₁..u₁+w₁, rate f x) ≤ (∫ x in u..u+w, rate f x) + 4/countC := by
  have h1 := (Good.event h (μ := 1) (δ := 1/8) one_pos (by norm_num) one_pos 0
    (by norm_num; exact hG)).and (Good.event h (μ := 1) (δ := 1/8) one_pos (by norm_num) one_pos 0
    (by norm_num; exact hG₁)) (by norm_num) (by norm_num)
  obtain ⟨n, hn0, X, hX⟩ := h1.exists_sample h.density (by norm_num)
  obtain ⟨⟨hJ, τ, hτ, h2⟩, -, τ', hτ', h3⟩ := hX
  obtain ⟨B, hB⟩ := exists_nearIn h hJ (lt_min hτ hτ')
  obtain ⟨⟨a1, -⟩, a2⟩ := h2 B (hB.mono (min_le_left _ _))
  obtain ⟨⟨b1, -⟩, b2⟩ := h3 B (hB.mono (min_le_right _ _))
  have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  set R := (n:ℝ)^(2/3:ℝ)
  have hc := countC_pos
  rw [abs_le] at a1 b1
  have h4 : countC*(∫ x in u₁..u₁+w₁, rate f x)*R ≤
      (countC*(∫ x in u..u+w, rate f x) + 4)*R := by linarith [a1.2, b1.1]
  have h5 := le_of_mul_le_mul_right h4 hR
  rw [← sub_le_iff_le_add', le_div_iff₀ hc]
  linarith

/-- The rate is integrable. -/
theorem H1On.rate_integrable (h : H1On J f) (ht : Tame f) : Integrable (rate f) := by
  choose u w hG using fun i : ℕ => h.exists_good ht (show (0:ℝ) < 1/16 by norm_num) i
  refine integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun i : ℕ => -(i:ℝ))
    (b := fun i : ℕ => (i:ℝ)) ((∫ x in u 0..u 0+w 0, rate f x) + 4/countC)
    (fun i => ((hG i).sub_int h (Nat.cast_nonneg i)).1)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun i => ?_)
  simp_rw [Real.norm_of_nonneg (rate_nonneg h _)]
  exact ((hG i).sub_int h (Nat.cast_nonneg i)).2.trans (Good.compare h (hG 0) (hG i))

/-! ### The theorems -/

/-- **The count and the contents**, on the line and on [0,∞) at once. -/
theorem count_law_on (h : H1On J f) (ht : Tame f) : Integrable (rate f) ∧ 0 < ∫ x, rate f x ∧
    ∀ ε : ℝ, 0 < ε → LWHP f fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearIn J f X τ B →
      CountLaw f ε X B := by
  have hi := h.rate_integrable ht
  set I := ∫ x, rate f x
  have hsub {r₀ ε u w : ℝ} (hG : Good J f r₀ ε u w) : (∫ x in u..u+w, rate f x) ≤ I := by
    rw [intervalIntegral.integral_of_le (by linarith [hG.pos])]
    exact setIntegral_le_integral hi (ae_of_all _ fun x => rate_nonneg h x)
  have hI : 0 < I := by
    obtain ⟨u, w, hG⟩ := h.exists_good ht one_pos 0
    exact (hG.rate_pos h).trans_le (hsub hG)
  refine ⟨hi, hI, fun ε hε => LWHP.of_mostly fun δ hδ => ?_⟩
  have hc := countC_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - ε/4 ≤ ∑ k ∈ Finset.range K, borelMass (k+1) := by
    have hps : HasSum (fun k => borelMass (k+1)) 1 := by
      have := (hasSum_nat_add_iff' (f := borelMass) 1).mpr hasSum_borelMass
      simpa [borelMass_zero] using this
    exact (Tendsto.eventually_const_le (by linarith : 1 - ε/4 < 1) hps.tendsto_sum_nat).exists
  -- the error allowed, in units of n^{2/3}
  let θ := min (min ε (countC*I/2)) (ε/(4*(K+1))*(countC*I/2))
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ countC*I/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hθ3 : θ ≤ ε/(4*(K+1))*(countC*I/2) := min_le_right _ _
  have hlim := intervalIntegral_tendsto_integral hi (l := atTop) (a := fun i : ℕ => -(i:ℝ))
    (b := fun i : ℕ => (i:ℝ)) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop
  obtain ⟨i, hi1⟩ := (hlim.eventually_const_le (show I - θ/(4*countC) < I by
    linarith [show 0 < θ/(4*countC) by positivity])).exists
  obtain ⟨u, w, hG⟩ := h.exists_good ht (show 0 < θ/4*(δ/2)/2 by positivity) i
  have hW1 := hi1.trans (hG.sub_int h (Nat.cast_nonneg i)).2
  have hW2 := hsub hG
  have hcI : countC*I - θ/4 ≤ countC*∫ x in u..u+w, rate f x := by
    have := mul_le_mul_of_nonneg_left hW1 hc.le
    rw [mul_sub, show countC*(θ/(4*countC)) = θ/4 by field_simp] at this
    exact this
  have hcI2 := mul_le_mul_of_nonneg_left hW2 hc.le
  refine (Good.event h (show 0 < θ/4 by positivity) (half_pos hδ) (show 0 < θ/4 by positivity)
    K hG).transfer (by linarith) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨_, τ, hτ, hX⟩
  refine ⟨τ, hτ, fun B hB => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := hX B hB
  have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  unfold CountLaw
  set R := (n:ℝ)^(2/3:ℝ)
  have r1 := mul_le_mul_of_nonneg_right hcI hR.le
  have r2 := mul_le_mul_of_nonneg_right hcI2 hR.le
  have r3 := mul_le_mul_of_nonneg_right hθ2 hR.le
  have r4 : |(occupied X B : ℝ) - countC*I*R| ≤ θ*R := by
    rw [abs_le] at g1 ⊢
    constructor <;> linarith [g1.1, g1.2]
  have r5 : countC*I/2*R ≤ occupied X B := by linarith [(abs_le.mp r4).1]
  have hB0 : 0 < occupied X B := by
    have : 0 < countC*I/2*R := by positivity
    exact_mod_cast this.trans_le r5
  refine ⟨?_, hB0, shares_close hn hB0 hε.le hK fun k hk => (g2 k hk).trans ?_⟩
  · have : (occupied X B : ℝ)/R - countC*I = (occupied X B - countC*I*R)/R := by field_simp
    rw [this, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    exact r4.trans (mul_le_mul_of_nonneg_right hθ1 hR.le)
  · calc θ/4*R + 2*(meets X B (Ico u (u+w))ᶜ:ℝ) ≤ θ*R := by linarith
      _ ≤ ε/(4*(K+1))*(countC*I/2)*R := mul_le_mul_of_nonneg_right hθ3 hR.le
      _ = ε/(4*(K+1))*(countC*I/2*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left r5 (by positivity)

/-- **The sharp count and the Borel law on the line.** -/
theorem line_count_law (h : LineH1 f) (ht : Tame f) : Integrable (rate f) ∧ 0 < ∫ x, rate f x ∧
    ∀ ε : ℝ, 0 < ε → LWHP f fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, LineNear f X τ B →
      CountLaw f ε X B := by
  simpa only [nearIn_univ] using count_law_on h.h1On ht

/-- All counts attained arbitrarily close to the least loss. The least and the greatest of them
are `leastCount` and `greatestCount`. -/
theorem line_counts (h : LineH1 f) (ht : Tame f) {ε : ℝ} (hε : 0 < ε) :
    LWHP f fun n X => ∀ m ∈ lineCounts f X,
      |(m:ℝ)/(n:ℝ)^(2/3:ℝ) - countC*∫ x, rate f x| ≤ ε := by
  refine ((line_count_law h ht).2.2 ε hε).transfer (Eventually.of_forall
    fun n X ⟨τ, hτ, hX⟩ m hm => ?_)
  obtain ⟨B, hB, rfl⟩ := hm τ hτ
  exact (hX B hB).1

theorem line_extreme_counts (h : LineH1 f) (ht : Tame f) {ε : ℝ} (hε : 0 < ε) :
    LWHP f fun n X =>
      |(leastCount f X:ℝ)/(n:ℝ)^(2/3:ℝ) - countC*∫ x, rate f x| ≤ ε ∧
      |(greatestCount f X:ℝ)/(n:ℝ)^(2/3:ℝ) - countC*∫ x, rate f x| ≤ ε :=
  (line_counts h ht hε).transfer (Eventually.of_forall fun _ X hX =>
    ⟨hX _ (lineCounts_range f X).1, hX _ (lineCounts_range f X).2.1⟩)

/-! ### The half-line -/

/-- A probability density on [0,∞) with f and f' square integrable, zero at negative arguments.
The value f(0) can be positive. -/
structure HalfDensity (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x
  zero : ∀ x < 0, f x = 0
  ac : ∀ b, 0 ≤ b → AbsolutelyContinuousOnInterval f 0 b
  total : ∫ x in Ici 0, f x = 1
  sq : IntegrableOn (fun x => f x ^ 2) (Ici 0)
  deriv_sq : IntegrableOn (fun x => deriv f x ^ 2) (Ici 0)

theorem HalfDensity.h1On (h : HalfDensity f) : H1On (Ici 0) f := by
  have h0 : ∀ x ∉ Ici (0:ℝ), f x = 0 := fun x hx => h.zero x (by simpa using hx)
  have hi : IntegrableOn f (Ici 0) := by
    by_contra hn
    have := h.total
    rw [integral_undef hn] at this
    exact zero_ne_one this
  refine ⟨.inr rfl, ⟨fun x => ?_, ?_, ?_, ?_⟩, h0, fun a ha b hab => ?_, h.deriv_sq⟩
  · rcases lt_or_ge x 0 with hx | hx
    · exact (h.zero x hx).ge
    · exact h.nonneg x hx
  · exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
      by_contra hx'; exact hx (h0 x hx')).mp hi
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]; exact h.total
  · exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
      by_contra hx'
      exact hx (by dsimp only; rw [h0 x hx', zero_pow two_ne_zero])).mp h.sq
  · have ha' : 0 ≤ a := ha
    refine (h.ac b (ha'.trans hab)).mono ?_
    rw [uIcc_of_le hab, uIcc_of_le (ha'.trans hab)]
    exact Icc_subset_Icc_left ha'

/-- **The sharp count and the Borel law on [0,∞)**, for fits by bins in [0,∞). -/
theorem half_count_law (h : HalfDensity f) (hR : ∃ R : ℝ, AntitoneOn f (Ici R))
    (hm : ∃ δ : ℝ, 0 < δ ∧ Integrable fun x => |x|^δ*f x) :
    Integrable (rate f) ∧ 0 < ∫ x, rate f x ∧
    ∀ ε : ℝ, 0 < ε → LWHP f fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearIn (Ici 0) f X τ B →
      CountLaw f ε X B := by
  refine count_law_on h.h1On ⟨hR, ⟨-1, fun x hx y hy _ => ?_⟩, hm⟩
  have hx' := mem_Iic.mp hx
  have hy' := mem_Iic.mp hy
  rw [h.zero x (by linarith), h.zero y (by linarith)]

/-- All counts on [0,∞) that are attained arbitrarily close to the least loss. -/
theorem half_counts (h : HalfDensity f) (hR : ∃ R : ℝ, AntitoneOn f (Ici R))
    (hm : ∃ δ : ℝ, 0 < δ ∧ Integrable fun x => |x|^δ*f x) {ε : ℝ} (hε : 0 < ε) :
    LWHP f fun n X => ∀ m : ℕ, (∀ τ : ℝ, 0 < τ → ∃ B, NearIn (Ici 0) f X τ B ∧
      occupied X B = m) → |(m:ℝ)/(n:ℝ)^(2/3:ℝ) - countC*∫ x, rate f x| ≤ ε := by
  refine ((half_count_law h hR hm).2.2 ε hε).transfer (Eventually.of_forall
    fun n X ⟨τ, hτ, hX⟩ m hm => ?_)
  obtain ⟨B, hB, rfl⟩ := hm τ hτ
  exact (hX B hB).1

end OracleCount.LineCount
