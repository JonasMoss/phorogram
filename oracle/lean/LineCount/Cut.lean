module

public import LineCount.Events
import Mathlib.Tactic

/-! # The cost of one more knot at a fixed point

`cut_cheap`: at a fixed point v inside J, with probability tending to one, one more knot at v adds
at most κ n^{-2/3} to the loss of any fit. The proof covers the lengths of the two new bins by
twelve scales and one global bound. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ} {J : Set ℝ} {u w q v : ℝ} {n : ℕ}

theorem LWHP.and {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : LWHP f P) (hQ : LWHP f Q) :
    LWHP f fun n X => P n X ∧ Q n X := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hP.add hQ) (fun _ => bot_le) fun n => ?_
  refine (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact hX h

theorem LWHP.transfer {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : LWHP f P)
    (h : ∀ᶠ n : ℕ in atTop, ∀ X, P n X → Q n X) : LWHP f Q :=
  LWHP.of_mostly fun _ hδ => (hP.mostly hδ).transfer le_rfl h

theorem LWHP.ball {ι : Type*} (s : Finset ι) {P : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ i ∈ s, LWHP f (P i)) : LWHP f fun n X => ∀ i ∈ s, P i n X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LWHP]
  | insert i s hi ih =>
    refine ((h i (by simp)).and (ih fun j hj => h j (by simp [hj]))).transfer
      (Eventually.of_forall fun n X hX j hj => ?_)
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hX.1
    · exact hX.2 j hj

theorem LWHP.of_ae {P : ∀ n : ℕ, (Fin n → ℝ) → Prop}
    (h : ∀ n, ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), P n X) : LWHP f P := by
  unfold LWHP
  simp_rw [fun n => ae_iff.mp (h n)]
  exact tendsto_const_nhds

/-! ### Densities on J -/

theorem H1On.upper (h : H1On J f) : IsUpperSet J := by
  rcases h.shape with rfl | rfl
  · exact isUpperSet_univ
  · exact IsUpperSet.Ici _

theorem H1On.sq_int (h : H1On J f) (hu : u ∈ J) (hw : 0 ≤ w) :
    IntervalIntegrable (fun x => deriv f x ^ 2) volume u (u+w) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  exact h.deriv_sq.mono_set fun x hx => h.upper hx.1.le hu

theorem H1On.win (h : H1On J f) (hu : u ∈ J) (hw : 0 < w)
    (hq : 0 < ∫ x in u..u+w, f x) : Win f u w (∫ x in u..u+w, f x) :=
  ⟨hw, hq, fun _ _ => h.density.nonneg _, h.ac u hu _ (by linarith), h.sq_int hu hw.le, rfl⟩

theorem real_eq (hf : SquareDensity f) {S : Set ℝ} (hS : MeasurableSet S) :
    (tailLaw f).real S = ∫ x in S, f x := by
  rw [measureReal_def, tailLaw, withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
    hf.integrable.integrableOn (ae_of_all _ fun x => hf.nonneg x), ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => hf.nonneg x

theorem real_Ico (hf : SquareDensity f) {a b : ℝ} (hab : a ≤ b) :
    (tailLaw f).real (Ico a b) = ∫ x in a..b, f x := by
  rw [real_eq hf measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

theorem massErr_eq (hf : SquareDensity f) (X : Fin n → ℝ) {a b : ℝ} (hab : a ≤ b) :
    massErr f X a b = sampleMass X a b - (tailLaw f).real (Ico a b) := by
  rw [real_Ico hf hab, massErr, prim, prim, intervalIntegral.integral_interval_sub_left
    hf.integrable.intervalIntegrable hf.integrable.intervalIntegrable]

/-- `window_sup` for windows of any mass. -/
theorem H1On.sup : ∃ A : ℝ, 0 < A ∧ ∀ {J : Set ℝ} {f : ℝ → ℝ}, H1On J f → ∀ u ∈ J, ∀ w > 0,
    ∀ n : ℕ, 0 < n → ∃ Z : (Fin n → ℝ) → ℝ, (∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), 0 ≤ Z X) ∧
      Integrable Z (OracleCount.sampleLaw n (tailLaw f)) ∧
      (∫ X, Z X ∂OracleCount.sampleLaw n (tailLaw f)) ≤ A*(∫ x in u..u+w, f x)/n ∧
      ∀ᵐ X ∂OracleCount.sampleLaw n (tailLaw f), ∀ l r, u ≤ l → l ≤ r → r ≤ u+w →
        massErr f X l r ^ 2 ≤ Z X := by
  obtain ⟨A, hA, h⟩ := window_sup
  refine ⟨A, hA, fun {J f} hf u hu w hw n hn => ?_⟩
  have := hf.density.prob
  have h0 : 0 ≤ ∫ x in u..u+w, f x := intervalIntegral.integral_nonneg_of_forall (by linarith)
    fun x => hf.density.nonneg x
  rcases h0.eq_or_lt with h0 | h0
  · obtain ⟨m1, m2, -, -⟩ := tally_moments (n := n) (ν := tailLaw f)
      (measurableSet_Ico (a := u) (b := u+w))
    have hreal := real_Ico hf.density (show u ≤ u+w by linarith)
    rw [← h0] at hreal
    rw [hreal, mul_zero, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun X => Nat.cast_nonneg _)
      m1] at m2
    refine ⟨fun _ => 0, ae_of_all _ fun _ => le_rfl, integrable_zero _ _ _, by simp [← h0], ?_⟩
    filter_upwards [m2] with X hX l r hl hlr hr
    have h2 : sampleMass X l r = 0 := by
      have h3 : ¬ 0 < sampleMass X l r := fun h4 => by
        obtain ⟨i, hi⟩ := sampleMass_pos.mp h4
        have h5 : 0 < tally X (Ico u (u+w)) := Finset.card_pos.mpr
          ⟨i, mem_inside.mpr ⟨hl.trans hi.1, hi.2.trans_le hr⟩⟩
        have h6 : (tally X (Ico u (u+w)):ℝ) = 0 := hX
        exact h5.ne' (by exact_mod_cast h6)
      exact le_antisymm (not_lt.mp h3) (by rw [sampleMass_card]; positivity)
    have h7 : (tailLaw f).real (Ico l r) = 0 :=
      le_antisymm ((measureReal_mono (Ico_subset_Ico hl hr)).trans hreal.le) measureReal_nonneg
    rw [massErr_eq hf.density X hlr, h2, h7]; simp
  · exact h f u w _ hf.density (hf.win hu hw h0) n hn

/-- A window that starts in J and has almost all of the mass. -/
theorem H1On.exists_window (h : H1On J f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ J, ∃ w > 0, (tailLaw f).real (Ico a (a+w))ᶜ ≤ ε := by
  have := h.density.prob
  have key : ∃ a ∈ J, ∀ᶠ b : ℝ in atTop, (tailLaw f).real (Ico a b)ᶜ ≤ ε := by
    have hb (a : ℝ) : Tendsto (fun b => (tailLaw f).real (Ico a b)) atTop
        (𝓝 ((tailLaw f).real (Ici a))) := by
      have h1 := tendsto_measure_iUnion_atTop (μ := tailLaw f)
        (s := fun b => Ico a b) fun b b' hb => Ico_subset_Ico_right hb
      rw [show (⋃ b, Ico a b) = Ici a from iUnion_Ico_right a] at h1
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
    have hc (a b : ℝ) : (tailLaw f).real (Ico a b)ᶜ = 1 - (tailLaw f).real (Ico a b) :=
      probReal_compl_eq_one_sub measurableSet_Ico
    have ha : ∃ a ∈ J, 1 - ε < (tailLaw f).real (Ici a) := by
      rcases h.shape with hJ | hJ
      · have h1 : Tendsto (fun a : ℝ => tailLaw f (Ici a)) atBot (𝓝 (tailLaw f univ)) := by
          have := tendsto_measure_iUnion_atBot (μ := tailLaw f) (s := fun a : ℝ => Ici a)
            fun a a' haa => Ici_subset_Ici.mpr haa
          rwa [show (⋃ a : ℝ, Ici a) = univ from iUnion_Ici] at this
        have h2 := (ENNReal.tendsto_toReal (measure_ne_top (tailLaw f) univ)).comp h1
        rw [measure_univ, ENNReal.toReal_one] at h2
        obtain ⟨a, ha⟩ := (h2.eventually_const_lt (show 1-ε < 1 by linarith)).exists
        exact ⟨a, hJ ▸ mem_univ a, ha⟩
      · refine ⟨0, hJ ▸ self_mem_Ici, ?_⟩
        rw [real_eq h.density measurableSet_Ici, setIntegral_eq_integral_of_forall_compl_eq_zero
          fun x hx => h.zero x (hJ ▸ hx), h.density.total]
        linarith
    obtain ⟨a, haJ, ha⟩ := ha
    refine ⟨a, haJ, ?_⟩
    filter_upwards [(hb a).eventually_const_lt ha] with b h1
    rw [hc]; linarith
  obtain ⟨a, haJ, ha⟩ := key
  obtain ⟨b, h1, h2⟩ := (ha.and (eventually_gt_atTop a)).exists
  exact ⟨a, haJ, b-a, sub_pos.mpr h2, by rwa [add_sub_cancel]⟩

/-- **All count errors on the line** are o(n^{-1/3}). -/
theorem H1On.global_err (h : H1On J f) {η : ℝ} (hη : 0 < η) :
    LWHP f fun n X => ∀ l r, l ≤ r → massErr f X l r ^ 2 ≤ η/cube n^2 := by
  obtain ⟨A, hA, hsup⟩ := H1On.sup
  have := h.density.prob
  choose a ha w hw ho using fun n : ℕ => h.exists_window (ε := 1/((n:ℝ)+1)^2) (by positivity)
  have e1 : LWHP f fun n X => ∀ i, X i ∉ (Ico (a n) (a n+w n))ᶜ := by
    refine LWHP.of_mostly fun δ hδ => LMostly.empty h.density ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/δ)] with n hn
    refine ⟨measurableSet_Ico.compl, ?_⟩
    rw [div_le_iff₀ hδ] at hn
    have h1 : (n:ℝ)*(1/((n:ℝ)+1)^2) ≤ δ/2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact (mul_le_mul_of_nonneg_left (ho n) (Nat.cast_nonneg n)).trans h1
  have e2 : LWHP f fun n X => ∀ l r, a n ≤ l → l ≤ r → r ≤ a n+w n →
      massErr f X l r ^ 2 ≤ η/4/cube n^2 := by
    refine LWHP.of_mostly fun δ hδ => LMostly.of_mean (c := fun n => η/4/cube n^2) ?_
    filter_upwards [cube_atTop.eventually_ge_atTop (4*A/(δ*η)), eventually_gt_atTop 0,
      cube_atTop.eventually_gt_atTop 0] with n hn hn0 hT
    obtain ⟨Z, z0, zi, ze, hz⟩ := hsup h _ (ha n) _ (hw n) n hn0
    refine ⟨by positivity, Z, z0, zi, ze.trans ?_, hz.mono fun X hX hc l r hl hlr hr =>
      (hX l r hl hlr hr).trans hc⟩
    have h1 : (∫ x in a n..a n+w n, f x) ≤ 1 := by
      rw [← real_Ico h.density (by linarith [hw n])]; exact measureReal_le_one
    rw [div_le_iff₀ (by positivity)] at hn
    rw [← cube_pow n]
    calc A*(∫ x in a n..a n+w n, f x)/cube n^3 ≤ A*1/cube n^3 := by gcongr
      _ ≤ cube n*(δ*η)/4/cube n^3 := by gcongr; linarith
      _ = _ := by field_simp
  refine (e1.and e2).transfer ?_
  filter_upwards [cube_atTop.eventually_ge_atTop (4/η+1), eventually_gt_atTop 0] with n hn hn0 X
    ⟨h1, h2⟩ l r hlr
  have hT : 1 ≤ cube n := le_trans (by linarith [show 0 < 4/η by positivity]) hn
  simp only [mem_compl_iff, not_not] at h1
  set c := fun x => max (a n) (min (a n + w n) x)
  have hc : Monotone c := fun x y hxy => max_le_max le_rfl (min_le_min le_rfl hxy)
  have hI : Ico (c l) (c r) = Ico l r ∩ Ico (a n) (a n+w n) := by
    ext x
    have := hw n
    simp only [c, mem_Ico, mem_inter_iff, max_le_iff, lt_max_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5 | ⟨h5, h6⟩⟩
      · linarith
      · refine ⟨⟨?_, h6⟩, h3, h5⟩
        rcases min_le_iff.mp h4 with h7 | h7
        · linarith
        · exact h7
    · rintro ⟨⟨h3, h4⟩, h5, h6⟩
      exact ⟨⟨h5, min_le_of_right_le h3⟩, .inr ⟨h6, h4⟩⟩
  have hs : sampleMass X l r = sampleMass X (c l) (c r) := by
    rw [sampleMass_card, sampleMass_card]
    congr 3
    ext i
    have h3 := congrArg (X i ∈ ·) hI
    simp only [mem_inter_iff, h1 i, and_true, eq_iff_iff] at h3
    simpa using h3.symm
  have hd : |(tailLaw f).real (Ico l r) - (tailLaw f).real (Ico (c l) (c r))| ≤
      1/((n:ℝ)+1)^2 := by
    rw [hI, ← measureReal_inter_add_sdiff (s := Ico l r)
      (measurableSet_Ico (a := a n) (b := a n+w n)), add_sub_cancel_left,
      abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (show Ico l r \ Ico (a n) (a n+w n) ⊆ _ from
      fun x hx => hx.2)).trans (ho n)
  have h3 := h2 (c l) (c r) (le_max_left _ _) (hc hlr)
    (max_le (by linarith [hw n]) (min_le_left _ _))
  rw [massErr_eq h.density X (hc hlr)] at h3
  rw [massErr_eq h.density X hlr, hs]
  have h4 : (1/((n:ℝ)+1)^2)^2 ≤ η/4/cube n^2 := by
    have h5 : cube n^3 ≤ n+1 := by rw [cube_pow]; linarith
    have h6 : 1/((n:ℝ)+1)^2 ≤ 1/cube n^2 := by
      have : cube n^2 ≤ ((n:ℝ)+1)^2 := by
        refine (pow_le_pow_right₀ hT (show 2 ≤ 6 by norm_num)).trans ?_
        calc cube n^6 = (cube n^3)^2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) h5 2
      gcongr
    have h7 : 1/cube n^2 ≤ η/4 := by
      have h8 : 4/η ≤ cube n := by linarith
      rw [div_le_iff₀ hη] at h8
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ cube n*η)]
    calc (1/((n:ℝ)+1)^2)^2 ≤ (1/cube n^2)^2 := pow_le_pow_left₀ (by positivity) h6 2
      _ = 1/cube n^2*(1/cube n^2) := by ring
      _ ≤ η/4*(1/cube n^2) := by gcongr
      _ = _ := by ring
  have h5 := sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
  set x := (tailLaw f).real (Ico l r)
  set y := (tailLaw f).real (Ico (c l) (c r))
  have e : η/cube n^2 = 2*(η/4/cube n^2) + 2*(η/4/cube n^2) := by ring
  rw [e]
  nlinarith [sq_nonneg ((sampleMass X (c l) (c r) - y) + (x - y))]

/-! ### The bins next to a fixed point -/

/-- Intervals lo s, hi s of length s that grow with s from a fixed point. The scaled squared count
errors are small at all lengths at once. -/
theorem H1On.side (h : H1On J f) {lo hi : ℝ → ℝ} (hlo : Antitone lo) (hhi : Monotone hi)
    (hlen : ∀ s, hi s - lo s = s) {ρ : ℝ} (hρ : 0 < ρ) (hJ : lo ρ ∈ J) {κ : ℝ} (hκ : 0 < κ) :
    LWHP f fun n X => ∀ s, 0 < s → massErr f X (lo s) (hi s)^2/s ≤ κ/cube n^2 := by
  obtain ⟨A, hA, hsup⟩ := H1On.sup
  have := h.density.prob
  have hle (s : ℝ) (hs : 0 ≤ s) : lo s ≤ hi s := by linarith [hlen s]
  have hi' (s : ℝ) : hi s = lo s + s := by linarith [hlen s]
  -- f is bounded near the point
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc (lo ρ) (hi ρ), f x ≤ M := by
    have hc := (h.ac _ hJ (hi ρ) (hle ρ hρ.le)).continuousOn
    rw [uIcc_of_le (hle ρ hρ.le)] at hc
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max M 1, by positivity, fun x hx => (le_abs_self _).trans ((hM x hx).trans
      (le_max_left _ _))⟩
  have hmass {s : ℝ} (hs : 0 ≤ s) (hsρ : s ≤ ρ) : (∫ x in lo s..hi s, f x) ≤ M*s := by
    have h1 := intervalIntegral.integral_mono_on (hle s hs)
      h.density.integrable.intervalIntegrable (intervalIntegrable_const (c := M))
      fun x hx => hM x ⟨(hlo hsρ).trans hx.1, hx.2.trans (hhi hsρ)⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h1
    linarith
  have hJ' {s : ℝ} (hsρ : s ≤ ρ) : lo s ∈ J := h.upper (hlo hsρ) hJ
  let t (n : ℕ) := √(cube n)
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp cube_atTop
  have ht2 (n : ℕ) : t n^2 = cube n := Real.sq_sqrt (cube_nonneg n)
  have ht6 (n : ℕ) : t n^6 = n := by rw [← cube_pow n, ← ht2]; ring
  -- long intervals, short intervals, twelve scales
  have e1 := h.global_err (η := κ*ρ) (by positivity)
  have e2 : LWHP f fun n X => ∀ i, X i ∉ Ico (lo (ρ/t n^12)) (hi (ρ/t n^12)) := by
    refine LWHP.of_mostly fun δ hδ => LMostly.empty h.density ?_
    filter_upwards [ht.eventually_ge_atTop (2*M*ρ/δ), ht.eventually_ge_atTop 1] with n h1 h2
    refine ⟨measurableSet_Ico, ?_⟩
    have h3 : ρ/t n^12 ≤ ρ := div_le_self hρ.le (one_le_pow₀ h2)
    have h0 : 0 < t n := by linarith
    rw [real_Ico h.density (hle _ (by positivity)), ← ht6 n]
    rw [div_le_iff₀ hδ] at h1
    have h4 : t n ≤ t n^6 := le_self_pow₀ h2 (by norm_num)
    calc t n^6*(∫ x in lo (ρ/t n^12)..hi (ρ/t n^12), f x) ≤ t n^6*(M*(ρ/t n^12)) := by
          gcongr; exact hmass (by positivity) h3
      _ = M*ρ/t n^6 := by field_simp
      _ ≤ δ/2 := by
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right h4 hδ.le
          linarith
  have e3 := LWHP.ball (f := f) (Finset.range 12) (P := fun j n X => ∀ s, ρ*t n^j/t n^12 ≤ s →
      s ≤ ρ*t n^(j+1)/t n^12 → massErr f X (lo s) (hi s)^2 ≤ κ*(ρ*t n^j/t n^12)/cube n^2)
      fun j hj => by
    refine LWHP.of_mostly fun δ hδ =>
      LMostly.of_mean (c := fun n => κ*(ρ*t n^j/t n^12)/cube n^2) ?_
    filter_upwards [ht.eventually_ge_atTop (A*M/(δ*κ)), ht.eventually_ge_atTop 1,
      eventually_gt_atTop 0] with n h1 h2 hn
    have h0 : 0 < t n := by linarith
    have hT : 0 < cube n := by rw [← ht2]; positivity
    have h3 : ρ*t n^(j+1)/t n^12 ≤ ρ := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 (by
        have := Finset.mem_range.mp hj; omega)) hρ.le
    obtain ⟨Z, z0, zi, ze, hz⟩ := hsup h _ (hJ' h3) (ρ*t n^(j+1)/t n^12) (by positivity) n hn
    refine ⟨by positivity, Z, z0, zi, ze.trans ?_, hz.mono fun X hX hc s h4 h5 =>
      (hX _ _ (hlo h5) (hle s (le_trans (by positivity) h4)) ((hhi h5).trans (hi' _).le)).trans hc⟩
    rw [← hi']
    have h5 := hmass (s := ρ*t n^(j+1)/t n^12) (by positivity) h3
    rw [div_le_iff₀ (by positivity)] at h1
    calc A*(∫ x in lo (ρ*t n^(j+1)/t n^12)..hi (ρ*t n^(j+1)/t n^12), f x)/n
        ≤ A*(M*(ρ*t n^(j+1)/t n^12))/n := by gcongr
      _ = A*M*(ρ*t n^(j+1)/t n^12)/t n^6 := by rw [ht6]; ring
      _ ≤ t n*(δ*κ)*(ρ*t n^(j+1)/t n^12)/t n^6 := by gcongr
      _ = δ*(κ*(ρ*t n^j/t n^12)/t n^4) := by field_simp; ring
      _ = _ := by rw [← ht2]; ring
  refine (e1.and (e2.and e3)).transfer ?_
  filter_upwards [ht.eventually_ge_atTop (M^2*ρ/κ), ht.eventually_ge_atTop 1] with n h1 h2 X
    ⟨g1, g2, g3⟩ s hs
  have h0 : 0 < t n := by linarith
  have hT : 0 < cube n := by rw [← ht2]; positivity
  rw [div_le_iff₀ hs]
  rcases le_or_gt ρ s with h3 | h3
  · refine (g1 _ _ (hle s hs.le)).trans ?_
    calc κ*ρ/cube n^2 = κ/cube n^2*ρ := by ring
      _ ≤ _ := by gcongr
  rcases le_or_gt s (ρ/t n^12) with h4 | h4
  · have h5 : sampleMass X (lo s) (hi s) = 0 := by
      have h6 : ¬ 0 < sampleMass X (lo s) (hi s) := fun h7 => by
        obtain ⟨i, hi⟩ := sampleMass_pos.mp h7
        exact g2 i ⟨(hlo h4).trans hi.1, hi.2.trans_le (hhi h4)⟩
      exact le_antisymm (not_lt.mp h6) (by rw [sampleMass_card]; positivity)
    rw [massErr_eq h.density X (hle s hs.le), h5, zero_sub, neg_sq]
    have h6 : (tailLaw f).real (Ico (lo s) (hi s)) ≤ M*s := by
      rw [real_Ico h.density (hle s hs.le)]; exact hmass hs.le h3.le
    have h7 : M^2*s ≤ κ/cube n^2 := by
      rw [div_le_iff₀ hκ] at h1
      have h8 : t n ≤ t n^8 := le_self_pow₀ h2 (by norm_num)
      calc M^2*s ≤ M^2*(ρ/t n^12) := by gcongr
        _ = M^2*ρ/t n^12 := by ring
        _ ≤ t n^8*κ/t n^12 := by
          gcongr ?_/_; exact h1.trans (by gcongr)
        _ = κ/t n^4 := by field_simp
        _ = _ := by rw [← ht2]; ring
    calc (tailLaw f).real (Ico (lo s) (hi s))^2 ≤ (M*s)^2 :=
          pow_le_pow_left₀ measureReal_nonneg h6 2
      _ = M^2*s*s := by ring
      _ ≤ _ := by gcongr
  · have h5 : ∃ j, s ≤ ρ*t n^(j+1)/t n^12 ∧ j < 12 := ⟨11, by
      rw [mul_div_assoc, div_self (by positivity), mul_one]; exact h3.le, by norm_num⟩
    classical
    obtain ⟨h6, h7⟩ := Nat.find_spec h5
    have h8 : ρ*t n^(Nat.find h5)/t n^12 ≤ s := by
      rcases Nat.eq_zero_or_pos (Nat.find h5) with h9 | h9
      · rw [h9, pow_zero, mul_one]; exact h4.le
      · have h10 := Nat.find_min h5 (m := Nat.find h5 - 1) (by omega)
        rw [Nat.sub_add_cancel h9] at h10
        by_contra! h11
        exact h10 ⟨h11.le, by omega⟩
    refine (g3 _ (Finset.mem_range.mpr h7) s h8 h6).trans ?_
    calc κ*(ρ*t n^(Nat.find h5)/t n^12)/cube n^2 ≤ κ*s/cube n^2 := by gcongr
      _ = _ := by ring

/-- **A knot at v costs little.** -/
theorem H1On.cut_cheap (h : H1On J f) {ρ : ℝ} (hρ : 0 < ρ) (hv : v - ρ ∈ J) {κ : ℝ}
    (hκ : 0 < κ) : LWHP f fun n X => CutOK J f X v (κ/cube n^2) := by
  have h1 := h.side (lo := fun s => v-s) (hi := fun _ => v) (fun a b hab => by
    dsimp only; linarith) monotone_const (fun s => by ring) hρ hv (half_pos hκ)
  have h2 := h.side (lo := fun _ => v) (hi := fun s => v+s) antitone_const (fun a b hab => by
    dsimp only; linarith) (fun s => by ring) hρ (h.upper (by linarith) hv) (half_pos hκ)
  refine (h1.and h2).transfer (Eventually.of_forall fun n X ⟨g1, g2⟩ l r _ hlv hvr => ?_)
  have g3 := g1 (v-l) (sub_pos.mpr hlv)
  have g4 := g2 (r-v) (sub_pos.mpr hvr)
  rw [sub_sub_cancel] at g3
  rw [add_sub_cancel] at g4
  have : κ/cube n^2 = κ/2/cube n^2 + κ/2/cube n^2 := by ring
  linarith

end OracleCount.LineCount
