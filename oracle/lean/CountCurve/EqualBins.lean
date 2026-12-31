import CountCurve.Quad
import CountCurve.HalfNoise

/-! # The gap of equal bins

For k equal bins the gap is twice the mean of f over the sample, centred, plus 2k/n, up to
o(1/(n w)), at the same time for all k with δ ≤ k w ≤ 1. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk GeneralPilot Penalised Penalised.Local

variable {n l : ℕ} {f : ℝ → ℝ} {w : ℝ}

theorem evenCuts_len (hl : 0 < l) (i : Fin l) :
    evenCuts l i.succ - evenCuts l i.castSucc = 1/l := by
  have : (0:ℝ) < l := by exact_mod_cast hl
  unfold evenCuts
  rw [Fin.val_succ, Fin.val_castSucc]; push_cast; ring

theorem evenCuts_cuts (hl : 0 < l) : BinNumber.Cuts (evenCuts l) := by
  have h : (0:ℝ) < l := by exact_mod_cast hl
  exact (evenCuts_wide (w := 1/l) hl (by field_simp; rfl)).cuts (by positivity)

/-- The gap of equal bins, with the squared count errors apart. -/
theorem even_gap (h : H1Density f) (hl : 0 < l) (X : Fin n → ℝ) :
    gapOf f X (cutBins (evenCuts l))/2 =
      ∑ i, avg f (evenCuts l) i * massErr f X (evenCuts l i.castSucc) (evenCuts l i.succ) +
        l*∑ i : Fin l, massErr f X (evenCuts l i.castSucc) (evenCuts l i.succ)^2 := by
  have h0 : (l:ℝ) ≠ 0 := by positivity
  rw [half_gap' h (evenCuts_cuts hl), crossErr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fit avg sampleHeight
  rw [evenCuts_len hl]
  unfold massErr
  field_simp
  ring

/-- The loss of the bin averages. -/
theorem avg_loss {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x y, |ext f x - ext f y| ≤ L*|x-y|)
    (h : H1Density f) (hl : 0 < l) :
    stepLoss f (evenCuts l) (avg f (evenCuts l)) ≤ L^2/l^2 := by
  have hc := evenCuts_cuts hl
  have hf := h.dens.cont
  rw [← stepLoss_ext hc]
  rw [show avg f (evenCuts l) = avg (ext f) (evenCuts l) from funext fun i => by
    unfold avg; rw [prim_ext (hc.mem _), prim_ext (hc.mem _)]]
  exact even_bias hl hf hL0 hL

/-- The l equal bins as sets. -/
def evenSet (l : ℕ) (i : Fin l) : Set ℝ := Ico (evenCuts l i.castSucc) (evenCuts l i.succ)

theorem evenSet_disj (hl : 0 < l) : Pairwise (Function.onFun Disjoint (evenSet l)) := by
  have hc := evenCuts_cuts hl
  have key : ∀ i j : Fin l, i < j → Disjoint (evenSet l i) (evenSet l j) := fun i j hij =>
    disjoint_left.mpr fun x hx hy => absurd (hx.2.trans_le
      (hc.mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))) (not_lt.mpr hy.1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with e | e
  · exact key i j e
  · exact (key j i e).symm

theorem evenSet_law (h : H1Density f) (hl : 0 < l) (i : Fin l) : (densLaw f).real (evenSet l i) =
    prim f (evenCuts l i.succ) - prim f (evenCuts l i.castSucc) := by
  have hc := evenCuts_cuts hl
  rw [evenSet, ← h.law_ext, densLaw_Ico h.dens (hc.mem _).1 (hc.lt i).le (hc.mem _).2,
    prim_ext (hc.mem _), prim_ext (hc.mem _)]

theorem evenSet_le (h : H1Density f) {F : ℝ} (hF : ∀ x, ext f x ≤ F) (hl : 0 < l) (i : Fin l) :
    (densLaw f).real (evenSet l i) ≤ F/l := by
  have hc := evenCuts_cuts hl
  have hf := h.dens.cont
  rw [evenSet_law h hl, ← prim_ext (f := f) (hc.mem i.succ), ← prim_ext (f := f) (hc.mem i.castSucc)]
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  refine (intervalIntegral.integral_mono_on (hc.lt i).le (hf.intervalIntegrable _ _)
    (intervalIntegrable_const (c := F)) fun x _ => hF x).trans_eq ?_
  rw [intervalIntegral.integral_const, evenCuts_len hl, smul_eq_mul]; ring

theorem tickSum_even (h : H1Density f) (hl : 0 < l) (hn : 0 < n) (X : Fin n → ℝ) (i : Fin l) :
    tickSum (densLaw f) (evenSet l) X i =
      n*massErr f X (evenCuts l i.castSucc) (evenCuts l i.succ) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold tickSum tick massErr sampleMass
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    evenSet_law h hl, mul_sub (n:ℝ) (_/_), mul_div_cancel₀ _ hn']
  congr 1
  exact Finset.sum_congr rfl fun a _ => by simp [evenSet, indicator, mem_Ico]

/-- The diagonal part is n, up to a small error. -/
theorem even_diag (h : H1Density f) {F : ℝ} (hF : ∀ x, ext f x ≤ F) (hl : 0 < l) :
    ∀ᵐ X ∂sampleLaw f n,
      |∑ a, ∑ i, tick (densLaw f) (evenSet l) i (X a)^2 - n| ≤ 2*(F/l)*n := by
  have := h.prob
  have hd := evenSet_disj hl
  have hm : ∀ i, MeasurableSet (evenSet l i) := fun i => measurableSet_Ico
  have hc := evenCuts_cuts hl
  have hone : (densLaw f).real (Ico 0 1) = 1 := by
    rw [← h.law_ext, densLaw_Ico h.dens le_rfl zero_le_one le_rfl, h.dens.prim_one]
    simp [prim]
  have hae : ∀ᵐ x ∂densLaw f, x ∈ Ico (0:ℝ) 1 :=
    (prob_compl_eq_zero_iff measurableSet_Ico).mpr (by
      rw [measureReal_def] at hone
      rw [← ENNReal.ofReal_toReal (measure_ne_top (densLaw f) (Ico 0 1)), hone, ENNReal.ofReal_one])
  have hall : ∀ᵐ X ∂sampleLaw f n, ∀ a, X a ∈ Ico (0:ℝ) 1 := by
    change ∀ᵐ X ∂(Measure.pi fun _ : Fin n => densLaw f), _
    exact ae_all_iff.mpr fun a =>
      (measurePreserving_eval (fun _ : Fin n => densLaw f) a).quasiMeasurePreserving.ae hae
  have hF0 : 0 ≤ F/l := measureReal_nonneg.trans (evenSet_le h hF hl ⟨0, hl⟩)
  have pt : ∀ x ∈ Ico (0:ℝ) 1, |∑ i, tick (densLaw f) (evenSet l) i x^2 - 1| ≤ 2*(F/l) := by
    intro x hx
    have h1 : ∑ i, tick (densLaw f) (evenSet l) i x^2 =
        ∑ i, 1*(evenSet l i).indicator (fun _ => (1:ℝ)) x -
          2*∑ i, (densLaw f).real (evenSet l i)*(evenSet l i).indicator (fun _ => (1:ℝ)) x +
          ∑ i, (densLaw f).real (evenSet l i)^2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold tick
      by_cases hi : x ∈ evenSet l i <;> simp only [hi, indicator_of_mem, indicator_of_notMem,
        not_false_eq_true] <;> ring
    obtain ⟨i, hi, hi'⟩ := (hit hd x).resolve_left fun hno => by
      obtain ⟨e, he, h2, h3⟩ := hc.free.covers x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
      exact hno j ⟨h2, h3⟩
    have e : ∀ T : Fin l → ℝ, ∑ j, T j * (evenSet l j).indicator (fun _ => (1:ℝ)) x = T i :=
      fun T => by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [hi' j hj]) (by simp)]
        simp [hi]
    rw [h1, e (fun _ => 1), e]
    have q0 := fun i => measureReal_nonneg (μ := densLaw f) (s := evenSet l i)
    have q1 := fun i => evenSet_le h hF hl i
    have q2 : ∑ i, (densLaw f).real (evenSet l i)^2 ≤ F/l := by
      calc _ ≤ ∑ i, F/l*(densLaw f).real (evenSet l i) := Finset.sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (q1 i) (q0 i)
        _ ≤ F/l*1 := by rw [← Finset.mul_sum]; gcongr; exact mass_sum hm hd
        _ = _ := mul_one _
    have q3 : 0 ≤ ∑ i, (densLaw f).real (evenSet l i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [abs_le]; constructor <;> linarith [q0 i, q1 i]
  filter_upwards [hall] with X hX
  have e : ∑ a, ∑ i, tick (densLaw f) (evenSet l) i (X a)^2 - n =
      ∑ a, (∑ i, tick (densLaw f) (evenSet l) i (X a)^2 - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ =>
    pt _ (hX a)).trans_eq ?_)
  simp [mul_comm]

/-- **The gaps of all equal bins at once**, and the parts of them that do not come from the squared
count errors. -/
theorem even_both {f : ℝ → ℝ} (h : FactorFour.Density f) {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {δ ζ t : ℝ} (hδ : 0 < δ)
    (hζ : 0 < ζ) (ht : 0 < t) : ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ∃ k : Numbers (w n), δ ≤ k*w n ∧
        (t ≤ n*w n*|gapOf f X (cutBins (evenCuts k)) - 2*center f X - 2*k/n| ∨
          t ≤ n*w n*|∑ i : Fin k, avg f (evenCuts k) i * massErr f X (evenCuts k i.castSucc)
            (evenCuts k i.succ) - center f X|)} ≤ ζ := by
  have H := h.h1
  obtain ⟨L, hL0, hL⟩ := exists_lip h
  obtain ⟨F', hF'⟩ := density_bound H
  let F := max F' 1
  have hF : ∀ x, ext f x ≤ F := fun x => (hF' x).trans (le_max_left _ _)
  have hF1 : 1 ≤ F := le_max_right _ _
  let K := (c^3+1)*L^2/δ^2
  have hK : 0 ≤ K := by positivity
  let M := Real.exp 6000*(8/t)^4*F^2/δ^2
  have hM : 0 < M := by positivity
  have hexp : Tendsto (fun s : ℝ => s^2*Real.exp (-s)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hwin := fun r (hr : 0 < r) => width_window hc hr hw
  obtain ⟨s₀, hs₀⟩ := (hexp.eventually (gt_mem_nhds
    (show 0 < ζ/2*(t/8)^2/(2*Real.exp (F*K)) by positivity))).exists_forall_of_atTop
  filter_upwards [(cube_limit hw).eventually (gt_mem_nhds (lt_add_one _)),
    hwin (min (min ((1/(12*(F+1)))^2) ((t/8/(|s₀|+1))^2)) (min (min (δ/(8*(L+1))) (δ/F))
      (min (δ*t/(32*F)) (ζ/(2*M))))) (by positivity)] with n h3 hsm
  obtain ⟨n2, hpos, hle, hone, -⟩ := hsm
  obtain ⟨w1, w2⟩ := le_min_iff.mp hle
  obtain ⟨w1, w1'⟩ := le_min_iff.mp w1
  obtain ⟨w2, w3⟩ := le_min_iff.mp w2
  obtain ⟨w2, w2'⟩ := le_min_iff.mp w2
  obtain ⟨w3, w4⟩ := le_min_iff.mp w3
  change (n:ℝ)*w n^3 < c^3+1 at h3
  generalize w n = w at *
  have := sampleLaw_prob H n
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hs0 : 0 < n*w := zero_lt_one.trans_le hone
  have hsq := Real.sqrt_pos.mpr hpos
  have r1 : √w ≤ 1/(12*(F+1)) := Real.sqrt_le_iff.mpr ⟨by positivity, w1⟩
  have r2 : √w ≤ t/8/(|s₀|+1) := Real.sqrt_le_iff.mpr ⟨by positivity, w1'⟩
  rw [le_div_iff₀ (by positivity)] at r1 r2 w2 w2' w3 w4
  have hsmall : 2*√(2*(L^2*w^2/δ^2)) + 6*F*√w ≤ 1 := by
    have h1 : √(2*(L^2*w^2/δ^2)) ≤ 1/4 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have h2 : L*w/δ ≤ 1/8 := by rw [div_le_iff₀ hδ]; nlinarith
      have h3 : (L*w/δ)^2 ≤ (1/8)^2 := pow_le_pow_left₀ (by positivity) h2 2
      have e : L^2*w^2/δ^2 = (L*w/δ)^2 := by ring
      rw [e]; linarith
    nlinarith
  have hexp' : 1/w*(2*Real.exp (-(t/8/√w) + F*K)) ≤ ζ/2 := by
    have h1 : s₀ ≤ t/8/√w := by
      rw [le_div_iff₀ hsq]
      nlinarith [le_abs_self s₀]
    have h2 := (hs₀ _ h1).le
    rw [div_pow (t/8), Real.sq_sqrt hpos.le, le_div_iff₀ (by positivity)] at h2
    rw [Real.exp_add]
    have h3 : 1/w*(2*(Real.exp (-(t/8/√w))*Real.exp (F*K))) =
        (t/8)^2/w*Real.exp (-(t/8/√w))*(2*Real.exp (F*K))/(t/8)^2 := by field_simp
    rw [h3, div_le_iff₀ (by positivity)]
    exact h2
  have := numbers_finite hpos
  have := Fintype.ofFinite (Numbers w)
  -- the two bad events for one number of bins
  let S₁ := fun k : Numbers w => {X : Fin n → ℝ | t/8 ≤ n*w*|∑ i : Fin k, avg f (evenCuts k) i *
    massErr f X (evenCuts k i.castSucc) (evenCuts k i.succ) - center f X|}
  let S₂ := fun k : Numbers w => {X : Fin n → ℝ | (n*(t/8))^4 ≤ offDiag (densLaw f) (evenSet k) X^4}
  let N := fun k : Numbers w => {X : Fin n → ℝ |
    ¬|∑ a, ∑ i, tick (densLaw f) (evenSet k) i (X a)^2 - n| ≤ 2*(F/(k:ℕ))*n}
  have facts : ∀ k : Numbers w, δ ≤ k*w → (0:ℝ) < (k:ℕ) ∧ F/(k:ℕ) ≤ F*w/δ ∧ F/(k:ℕ) ≤ 1 := by
    intro k hk
    have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
    have h1 : F/(k:ℕ) ≤ F*w/δ := by
      rw [div_le_div_iff₀ hk0 hδ]
      have := mul_le_mul_of_nonneg_left hk (zero_le_one.trans hF1)
      linarith
    refine ⟨hk0, h1, h1.trans ?_⟩
    rw [div_le_one hδ]; linarith
  have b1 : ∀ k : Numbers w, δ ≤ k*w → (sampleLaw f n).real (S₁ k) ≤
      2*Real.exp (-(t/8/√w) + F*K) := fun k hk => by
    obtain ⟨hk0, -, -⟩ := facts k hk
    have h1 : stepLoss f (evenCuts k) (avg f (evenCuts k)) ≤ L^2*w^2/δ^2 := by
      refine (avg_loss hL0 hL H k.2.1).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ hδ.le hk 2
      calc L^2*δ^2 ≤ L^2*(k*w)^2 := by gcongr
        _ = _ := by ring
    refine (step_tail H hF hn0 hpos (evenCuts_wide k.2.1 k.2.2) h1 hsmall).trans ?_
    have h2 : n*w*(L^2*w^2/δ^2) ≤ K := by
      calc _ = n*w^3*L^2/δ^2 := by ring
        _ ≤ (c^3+1)*L^2/δ^2 := by gcongr
    gcongr
  have b2 : ∀ k : Numbers w, δ ≤ k*w → (sampleLaw f n).real (S₂ k) ≤ M*w^2 := fun k hk => by
    obtain ⟨hk0, h1, h2⟩ := facts k hk
    have := H.prob
    have hp0 : 0 ≤ F/((k:ℕ):ℝ) := by positivity
    have hA : ∀ i, MeasurableSet (evenSet k i) := fun i => measurableSet_Ico
    have h4 : 1 ≤ n*(F/((k:ℕ):ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hk0, one_mul]
      have a1 : ((k:ℕ):ℝ)*w ≤ n*w := k.2.2.trans hone
      have a2 := le_of_mul_le_mul_right a1 hpos
      nlinarith
    have h5 := offDiag_fourth (P := densLaw f) hA (evenSet_disj k.2.1) (fun i => evenSet_le H hF k.2.1 i)
      hp0 h2 hn0 h4
    have h6 := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : Fin n => densLaw f)
      (f := fun X => offDiag (densLaw f) (evenSet k) X^4) (ae_of_all _ fun X => by positivity)
      (Integrable.of_bound ((offDiag_meas hA).pow_const 4).aestronglyMeasurable
        (((k:ℕ)*n^2 + (k:ℕ)*n)^4) (ae_of_all _ fun Y => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (offDiag_bound Y) 4)) ((n*(t/8))^4)
    have h7 := h6.trans h5
    rw [← le_div_iff₀' (by positivity)] at h7
    refine (show (sampleLaw f n).real (S₂ k) ≤ _ from h7).trans ?_
    calc _ = Real.exp 6000*(8/t)^4*(F/((k:ℕ):ℝ))^2 := by field_simp
      _ ≤ Real.exp 6000*(8/t)^4*(F*w/δ)^2 := by gcongr
      _ = _ := by simp only [M]; ring
  have hsub : {X : Fin n → ℝ | ∃ k : Numbers w, δ ≤ k*w ∧
      (t ≤ n*w*|gapOf f X (cutBins (evenCuts k)) - 2*center f X - 2*k/n| ∨
        t ≤ n*w*|∑ i : Fin k, avg f (evenCuts k) i * massErr f X (evenCuts k i.castSucc)
          (evenCuts k i.succ) - center f X|)} ⊆
      (⋃ k : Numbers w, N k) ∪ ⋃ k : Numbers w, {X | δ ≤ k*w ∧ X ∈ S₁ k ∪ S₂ k} := by
    rintro X ⟨k, hk, hX⟩
    by_contra hno
    obtain ⟨x1, x2⟩ := not_or.mp hno
    have x3 : |∑ a, ∑ i, tick (densLaw f) (evenSet k) i (X a)^2 - n| ≤ 2*(F/(k:ℕ))*n := by
      by_contra hlt; exact x1 (mem_iUnion.mpr ⟨k, hlt⟩)
    have x4 : X ∉ S₁ k ∪ S₂ k := fun hx => x2 (mem_iUnion.mpr ⟨k, hk, hx⟩)
    obtain ⟨x4, x5⟩ := not_or.mp x4
    obtain ⟨hk0, h1, -⟩ := facts k hk
    replace x4 : n*w*|∑ i : Fin k, avg f (evenCuts k) i * massErr f X (evenCuts k i.castSucc)
        (evenCuts k i.succ) - center f X| < t/8 := lt_of_not_ge x4
    rcases hX with hX | hX
    swap
    · linarith
    have x5 : |offDiag (densLaw f) (evenSet k) X| < n*(t/8) := by
      refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
      rw [← abs_pow, abs_of_nonneg (by positivity)]; exact lt_of_not_ge x5
    have e1 := even_gap H k.2.1 X
    set A := ∑ i : Fin k, avg f (evenCuts k) i *
      massErr f X (evenCuts k i.castSucc) (evenCuts k i.succ)
    set Q := ∑ i : Fin k, massErr f X (evenCuts k i.castSucc) (evenCuts k i.succ)^2
    have e2 : ∑ i, tickSum (densLaw f) (evenSet k) X i^2 = n^2*Q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [tickSum_even H k.2.1 hn0]; ring
    have e3 : |n^2*Q - n| ≤ n*(t/8) + 2*(F/(k:ℕ))*n := by
      have e4 : (n:ℝ)^2*Q - n = offDiag (densLaw f) (evenSet k) X +
          (∑ a, ∑ i, tick (densLaw f) (evenSet k) i (X a)^2 - n) := by
        rw [← e2]; unfold offDiag; ring
      rw [e4]; exact (abs_add_le _ _).trans (add_le_add x5.le x3)
    have e5 : n*w*(gapOf f X (cutBins (evenCuts k)) - 2*center f X - 2*k/n) =
        2*(n*w*(A - center f X)) + 2*(k*w)*((n^2*Q - n)/n) := by
      rw [show gapOf f X (cutBins (evenCuts k)) = 2*(A + (k:ℕ)*Q) by linarith]
      field_simp; ring
    have e6 : F/((k:ℕ):ℝ) ≤ t/32 := by
      refine h1.trans ?_
      rw [div_le_iff₀ hδ]; linarith
    have e7 : |(n^2*Q - n)/n| ≤ t/8 + 2*(t/32) := by
      rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
      refine e3.trans ?_
      have := mul_le_mul_of_nonneg_right e6 hn'.le
      linarith
    have e8 : n*w*|gapOf f X (cutBins (evenCuts k)) - 2*center f X - 2*k/n| ≤
        2*(n*w*|A - center f X|) + 2*(t/8 + 2*(t/32)) := by
      rw [← abs_of_pos hs0, ← abs_mul, abs_of_pos hs0, e5]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos hs0, abs_two]
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        have : 2*(k*w) ≤ 2 := by linarith [k.2.2]
        exact mul_le_mul this e7 (abs_nonneg _) zero_le_two
    linarith
  have hN : (sampleLaw f n).real (⋃ k : Numbers w, N k) = 0 := by
    have h0 : (sampleLaw f n) (⋃ k : Numbers w, N k) = 0 :=
      measure_iUnion_null fun k => even_diag (n := n) H hF k.2.1
    rw [measureReal_def, h0]; rfl
  have hU : (sampleLaw f n).real (⋃ k : Numbers w, {X | δ ≤ k*w ∧ X ∈ S₁ k ∪ S₂ k}) ≤ ζ := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (g := fun _ =>
      2*Real.exp (-(t/8/√w) + F*K) + M*w^2) fun k _ => ?_).trans ?_)
    · by_cases hk : δ ≤ k*w
      · refine (measureReal_mono (show {X | δ ≤ k*w ∧ X ∈ S₁ k ∪ S₂ k} ⊆ S₁ k ∪ S₂ k from
          fun X hX => hX.2)).trans ((measureReal_union_le _ _).trans
          (add_le_add (b1 k hk) (b2 k hk)))
      · have e : {X : Fin n → ℝ | δ ≤ k*w ∧ X ∈ S₁ k ∪ S₂ k} = ∅ := by
          ext X; simp [hk]
        rw [e, measureReal_empty]; positivity
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (numbers_card hpos) (by positivity)).trans ?_
      have e : 1/w*(2*Real.exp (-(t/8/√w) + F*K) + M*w^2) =
          1/w*(2*Real.exp (-(t/8/√w) + F*K)) + M*w := by field_simp
      rw [e]; linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hN, zero_add]; exact hU

/-- The gaps of all equal bins at once. -/
theorem even_likely {f : ℝ → ℝ} (h : FactorFour.Density f) {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {δ ζ t : ℝ} (hδ : 0 < δ)
    (hζ : 0 < ζ) (ht : 0 < t) : ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ∃ k : Numbers (w n), δ ≤ k*w n ∧
        t ≤ n*w n*|gapOf f X (cutBins (evenCuts k)) - 2*center f X - 2*k/n|} ≤ ζ := by
  filter_upwards [even_both h hc hw hδ hζ ht] with n hn
  have := sampleLaw_prob h.h1 n
  refine (measureReal_mono ?_).trans hn
  rintro X ⟨k, hk, hX⟩
  exact ⟨k, hk, .inl hX⟩

end OracleCount.CountCurve
