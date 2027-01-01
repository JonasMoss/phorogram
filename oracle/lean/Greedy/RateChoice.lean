import Greedy.RuleWalk
import Greedy.RateTheorem

/-!
# A greedy rule whose loss is measurable

For a continuous f the best cut of a bin can be chosen as a measurable function of the sample and the ends of
the bin (`exists_stepF`). This is `GreedyRule.exists_step`, where f was a line. The rule that makes these cuts is greedy for f, and its
loss is a measurable function of the sample (`exists_selection`). So the theorems on all greedy rules with a
measurable loss are not empty.
-/

open MeasureTheory Set GreedyRule
noncomputable section
namespace GreedyStuck

variable {n : ℕ} {f : ℝ → ℝ}

/-- The change of the noise at the cut (x,k), before it is squared. -/
def bumpF (f : ℝ → ℝ) (σ : State n) (k : ℕ) (x : ℝ) : ℝ :=
  ((k:ℝ) - σ.2.2.1.2)/n - (∫ y in σ.2.2.1.1..x, f y) -
    (x-σ.2.2.1.1)/(σ.2.2.2.1-σ.2.2.1.1)*(((σ.2.2.2.2:ℝ) - σ.2.2.1.2)/n - ∫ y in σ.2.2.1.1..σ.2.2.2.1, f y)

/-- The gain of the cut (x,k), or zero if it is negative. -/
def gainF (f : ℝ → ℝ) (σ : State n) (k : ℕ) (x : ℝ) : ℝ :=
  max 0 (fac σ.2.2.1.1 σ.2.2.2.1 x * tilt f σ.2.2.1.1 σ.2.2.2.1 x^2 -
    fac σ.2.2.1.1 σ.2.2.2.1 x * bumpF f σ k x^2)

theorem gainF_eq (hf : Continuous f) {X : Fin n → ℝ} {L : ℝ × ℝ} {l r c : Cut (List.ofFn X)} (h1 : l.x < c.x)
    (h2 : c.x < r.x) : gainF f (X, L, pe l, pe r) c.k c.x = max 0 (loss f l [] r - loss f l [c] r) := by
  rw [gainAt_eq hf h1 h2, gainF, gainAt, mul_sub]
  simp only [bumpF, pe, err, List.length_ofFn]

theorem prim_cont (hf : Continuous f) (a : ℝ) : Continuous fun x => ∫ y in a..x, f y :=
  intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) _

theorem gainF_cont (hf : Continuous f) (σ : State n) (k : ℕ) (h : σ.2.2.1.1 < σ.2.2.2.1) :
    ContinuousOn (gainF f σ k) (Icc σ.2.2.1.1 σ.2.2.2.1) := by
  have hB : Continuous (bumpF f σ k) := by
    have := prim_cont hf σ.2.2.1.1
    unfold bumpF; fun_prop
  have hT : Continuous (tilt f σ.2.2.1.1 σ.2.2.2.1) := by
    have := prim_cont hf σ.2.2.1.1
    change Continuous fun x => (∫ y in σ.2.2.1.1..x, f y) - (x-σ.2.2.1.1)/(σ.2.2.2.1-σ.2.2.1.1) * ∫ y in σ.2.2.1.1..σ.2.2.2.1, f y
    fun_prop
  unfold gainF
  revert hB hT h
  generalize bumpF f σ k = B
  generalize σ.2.2.1.1 = l
  generalize σ.2.2.2.1 = r
  intro h hB hT
  have hfac : ∀ x ∈ Icc l r, 0 ≤ fac l r x := fun x hx =>
    div_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
  obtain ⟨A, hA⟩ : ∃ A, ∀ x ∈ Icc l r, |avg f l r - f x| ≤ A := by
    obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.le)
      ((continuous_const.sub hf).abs.continuousOn (s := Icc l r) (f := fun x => |avg f l r - f x|))
    exact ⟨_, fun x hx => hy hx⟩
  -- the gain is small near the ends
  have hup : ∀ x ∈ Icc l r, fac l r x * tilt f l r x^2 ≤ 2*A^2*min (x-l) (r-x) := by
    intro x hx
    rcases hx.1.eq_or_lt with h1 | h1
    · simp [← h1, fac, h.le]
    rcases hx.2.eq_or_lt with h2 | h2
    · simp [h2, fac, h.le]
    have hs0 : 0 < min (x-l) (r-x) := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
    have ht := tilt_le hf h1 h2 hA
    have ht' : |tilt f l r x| ≤ A*min (x-l) (r-x) := by
      rcases min_choice (x-l) (r-x) with h' | h' <;> rw [h']
      exacts [ht.1, ht.2]
    have h6 : tilt f l r x ^ 2 ≤ (A*min (x-l) (r-x))^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
    calc _ ≤ 2/min (x-l) (r-x) * (A*min (x-l) (r-x))^2 :=
          mul_le_mul (fac_le h1 h2 hs0 (min_le_left _ _) (min_le_right _ _)) h6 (sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hend : ∀ y, min (y-l) (r-y) = 0 → fac l r y = 0 →
      ContinuousWithinAt (fun x => max 0 (fac l r x * tilt f l r x^2 - fac l r x * B x^2)) (Icc l r) y := by
    intro y h1 h2
    have h3 : Filter.Tendsto (fun x => 2*A^2*min (x-l) (r-x)) (nhdsWithin y (Icc l r)) (nhds 0) := by
      have : Filter.Tendsto (fun x => 2*A^2*min (x-l) (r-x)) (nhds y) (nhds (2*A^2*min (y-l) (r-y))) :=
        (by fun_prop : Continuous fun x => 2*A^2*min (x-l) (r-x)).tendsto y
      rw [h1, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, h2, zero_mul, zero_mul, sub_zero, max_self]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Filter.Eventually.of_forall fun x => le_max_left _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine max_le (mul_nonneg (by positivity) (le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))) ?_
    exact (sub_le_self _ (mul_nonneg (hfac x hx) (sq_nonneg _))).trans (hup x hx)
  intro y hy
  rcases hy.1.eq_or_lt with h1 | h1
  · exact hend y (by simp [← h1, h.le]) (by simp [fac, ← h1])
  rcases hy.2.eq_or_lt with h2 | h2
  · exact hend y (by simp [h2, h.le]) (by simp [fac, h2])
  refine ContinuousAt.continuousWithinAt ?_
  have h3 : (y-l)*(r-y) ≠ 0 := (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)).ne'
  have h4 : ContinuousAt (fun x => fac l r x) y := by
    have k1 : ContinuousAt (fun x => (x-l)*(r-x)) y := by fun_prop
    have k2 : ContinuousAt (fun _ : ℝ => r-l) y := continuousAt_const
    exact k2.div k1 h3
  have h8 : ContinuousAt (fun _ : ℝ => (0:ℝ)) y := continuousAt_const
  exact h8.max ((h4.mul (hT.pow 2).continuousAt).sub (h4.mul (hB.pow 2).continuousAt))

theorem gainF_ends (f : ℝ → ℝ) (σ : State n) (k : ℕ) :
    gainF f σ k σ.2.2.1.1 = 0 ∧ gainF f σ k σ.2.2.2.1 = 0 := by
  constructor <;> simp [gainF, fac]

theorem int_meas (hf : Continuous f) {u v : State n → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun σ => ∫ y in u σ..v σ, f y := by
  have h := (prim_cont hf 0).measurable
  have e σ : ∫ y in u σ..v σ, f y = (∫ y in (0:ℝ)..v σ, f y) - ∫ y in (0:ℝ)..u σ, f y :=
    (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  simp only [e]
  exact (h.comp hv).sub (h.comp hu)

theorem gainF_meas (hf : Continuous f) (k : ℕ) {u : State n → ℝ} (hu : Measurable u) :
    Measurable fun σ : State n => gainF f σ k (u σ) := by
  have h1 := int_meas hf (u := fun σ : State n => σ.2.2.1.1) (by fun_prop) hu
  have h2 := int_meas hf (u := fun σ : State n => σ.2.2.1.1) (v := fun σ => σ.2.2.2.1) (by fun_prop) (by fun_prop)
  unfold gainF fac bumpF tilt
  fun_prop

/-- **The best cut of a bin is a measurable function** of the sample and the ends of the bin. The value is
the left end if no cut lowers the loss. The state has room for a line, which is not used here. -/
theorem exists_stepF (hf : Continuous f) (n : ℕ) : ∃ step : State n → Pt, Measurable step ∧
    (∀ σ, σ.2.2.2.1 ≤ σ.2.2.1.1 → step σ = σ.2.2.1) ∧
    ∀ (X : Fin n → ℝ) (l r : Cut (List.ofFn X)), l.x < r.x →
      (step (X, 0, pe l, pe r) = pe l ∧
        ∀ c : Cut (List.ofFn X), l.x < c.x → c.x < r.x → loss f l [] r ≤ loss f l [c] r) ∨
      ∃ c : Cut (List.ofFn X), step (X, 0, pe l, pe r) = pe c ∧ (l.x < c.x ∧ c.x < r.x) ∧
        loss f l [c] r < loss f l [] r ∧
        ∀ d : Cut (List.ofFn X), l.x < d.x → d.x < r.x → loss f l [c] r ≤ loss f l [d] r := by
  classical
  let I := Option (Fin n) × Option (Fin n) × Fin (n+1)
  let at' (e : I) (σ : State n) (s : ℝ) : ℝ := spot σ e.1 σ.2.2.1.1 + s*(spot σ e.2.1 σ.2.2.2.1 - spot σ e.1 σ.2.2.1.1)
  have m1 : Measurable fun σ : State n => σ.2.2.1.1 := by fun_prop
  have m2 : Measurable fun σ : State n => σ.2.2.2.1 := by fun_prop
  have hat (e : I) {s : State n → ℝ} (hs : Measurable s) : Measurable fun σ => at' e σ (s σ) :=
    (spot_meas e.1 m1).add (hs.mul ((spot_meas e.2.1 m2).sub (spot_meas e.1 m1)))
  let F (e : I) (σ : State n) (s : ℝ) : ℝ := if Fits σ e then gainF f σ e.2.2 (at' e σ s) else 0
  have hin (e : I) (σ : State n) (hσ : Fits σ e) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
      spot σ e.1 σ.2.2.1.1 ≤ at' e σ s ∧ at' e σ s ≤ spot σ e.2.1 σ.2.2.2.1 := by
    have h := sub_nonneg.mpr hσ.2.2.1
    have h1 := mul_nonneg hs.1 h
    have h2 := mul_le_mul_of_nonneg_right hs.2 h
    exact ⟨by simp only [at']; linarith, by simp only [at']; linarith⟩
  have hFm (e : I) {s : State n → ℝ} (hs : Measurable s) : Measurable fun σ => F e σ (s σ) :=
    Measurable.ite (fits_meas e) (gainF_meas hf _ (hat e hs)) measurable_const
  have hs := fun e => argmax_meas (F := F e) (fun x => hFm e measurable_const) fun σ => by
    by_cases hσ : Fits σ e
    · simp only [F, hσ, ite_true]
      refine (gainF_cont hf σ e.2.2 hσ.1).comp (by simp only [at']; fun_prop) fun s hs => ?_
      have := hin e σ hσ hs
      exact ⟨hσ.2.1.trans this.1, this.2.trans hσ.2.2.2.1⟩
    · simp only [F, hσ, ite_false]; exact continuousOn_const
  choose s hsm hs using hs
  obtain ⟨b, hbm, hb⟩ := OracleCount.GeneralPilot.exists_argmin (S := fun e σ => -F e σ (s e σ)) fun e => (hFm e (hsm e)).neg
  have hF0 : ∀ e σ t, 0 ≤ F e σ t := fun e σ t => by simp only [F]; split; exacts [le_max_left _ _, le_rfl]
  let step (σ : State n) : Pt := if 0 < F (b σ) σ (s (b σ) σ) then (at' (b σ) σ (s (b σ) σ), ((b σ).2.2 : ℕ)) else σ.2.2.1
  refine ⟨step, ?_, ?_, ?_⟩
  · have key : ∀ e, Measurable fun σ : State n =>
        if 0 < F e σ (s e σ) then (at' e σ (s e σ), (e.2.2 : ℕ)) else σ.2.2.1 := fun e =>
      Measurable.ite (measurableSet_lt measurable_const (hFm e (hsm e))) ((hat e (hsm e)).prodMk measurable_const) (by fun_prop)
    intro t ht
    have e : step ⁻¹' t = ⋃ e, {σ | b σ = e} ∩
        (fun σ : State n => if 0 < F e σ (s e σ) then (at' e σ (s e σ), (e.2.2 : ℕ)) else σ.2.2.1) ⁻¹' t := by
      ext σ
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨b σ, rfl, h⟩, fun ⟨j, hj, h⟩ => by subst hj; exact h⟩
    rw [e]
    exact MeasurableSet.iUnion fun e => (hbm e).inter (key e ht)
  · intro σ hσ
    have : ¬ Fits σ (b σ) := fun h => hσ.not_gt h.1
    simp [step, F, this]
  · intro X l r hlr
    set σ : State n := (X, 0, pe l, pe r) with hσ
    -- the gain of every cut is at most the largest gain
    have hall : ∀ d : Cut (List.ofFn X), l.x < d.x → d.x < r.x →
        loss f l [] r - loss f l [d] r ≤ F (b σ) σ (s (b σ) σ) := by
      intro d h1 h2
      obtain ⟨e, e1, e2, e3, e4⟩ := fits_cover 0 h1 h2
      obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Icc (0:ℝ) 1, at' e σ t = d.x := by
        have h3 : spot σ e.1 l.x ≤ spot σ e.2.1 r.x := e3.trans e4
        rcases h3.eq_or_lt with h | h
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
            change spot σ e.1 l.x + 0*_ = _
            rw [zero_mul, add_zero]; exact le_antisymm e3 (e4.trans_eq h.symm)⟩
        · have h4 := sub_pos.mpr h
          refine ⟨(d.x - spot σ e.1 l.x)/(spot σ e.2.1 r.x - spot σ e.1 l.x), ⟨div_nonneg (sub_nonneg.mpr e3) h4.le, ?_⟩, ?_⟩
          · rw [div_le_one h4]; linarith
          · change spot σ e.1 l.x + _*(spot σ e.2.1 r.x - spot σ e.1 l.x) = _
            field_simp; ring
      have h5 := (hs e σ).2 t ht
      have h6 := neg_le_neg_iff.mp (hb σ e)
      refine le_trans ?_ (h5.trans h6)
      simp only [F]
      rw [ite_eq_left e1, ht', e2, gainF_eq hf h1 h2]
      exact le_max_right _ _
    by_cases hp : 0 < F (b σ) σ (s (b σ) σ)
    · right
      have hfit : Fits σ (b σ) := by
        by_contra h; simp only [F, h, ite_false, lt_irrefl] at hp
      obtain ⟨i1, i2⟩ := hin (b σ) σ hfit (hs (b σ) σ).1
      have hval : F (b σ) σ (s (b σ) σ) = gainF f σ (b σ).2.2 (at' (b σ) σ (s (b σ) σ)) := ite_eq_left hfit
      set x := at' (b σ) σ (s (b σ) σ) with hx
      let c : Cut (List.ofFn X) := ⟨x, (b σ).2.2,
        (List.countP_mono_left fun y _ hy => by
          simp only [decide_eq_true_eq] at hy ⊢; exact hy.trans_le i2).trans hfit.2.2.2.2.1,
        hfit.2.2.2.2.2.trans (List.countP_mono_left fun y _ hy => by
          simp only [decide_eq_true_eq] at hy ⊢; exact hy.trans i1)⟩
      have hl : l.x ≤ x := hfit.2.1.trans i1
      have hr : x ≤ r.x := i2.trans hfit.2.2.2.1
      have h1 : l.x < c.x := by
        refine lt_of_le_of_ne hl fun h => ?_
        have e : x = σ.2.2.1.1 := h.symm
        rw [hval, e, (gainF_ends f σ _).1] at hp; exact lt_irrefl _ hp
      have h2 : c.x < r.x := by
        refine lt_of_le_of_ne hr fun h => ?_
        have e : x = σ.2.2.2.1 := h
        rw [hval, e, (gainF_ends f σ _).2] at hp; exact lt_irrefl _ hp
      have h3 : gainF f σ c.k c.x = _ := gainF_eq hf h1 h2
      have h4 : F (b σ) σ (s (b σ) σ) = max 0 (loss f l [] r - loss f l [c] r) := hval.trans h3
      have h5 : F (b σ) σ (s (b σ) σ) = loss f l [] r - loss f l [c] r := by
        rw [h4]; refine max_eq_right ?_
        by_contra h; rw [h4, max_eq_left (not_le.mp h).le] at hp; exact lt_irrefl _ hp
      refine ⟨c, ite_eq_left hp, ⟨h1, h2⟩, by linarith, fun d d1 d2 => ?_⟩
      have := hall d d1 d2
      linarith
    · left
      refine ⟨ite_eq_right hp, fun c h1 h2 => ?_⟩
      have := hall c h1 h2
      linarith [not_lt.mp hp]


/-! ### The loss of the rule -/

/-- The loss of the bin without a cut. -/
def baseLoss (f : ℝ → ℝ) (σ : State n) : ℝ :=
  (∫ x in σ.2.2.1.1..σ.2.2.2.1, f x^2) - (∫ x in σ.2.2.1.1..σ.2.2.2.1, f x)^2/(σ.2.2.2.1-σ.2.2.1.1) +
    (((σ.2.2.2.2:ℝ) - σ.2.2.1.2)/n - ∫ x in σ.2.2.1.1..σ.2.2.2.1, f x)^2/(σ.2.2.2.1-σ.2.2.1.1)

theorem baseLoss_eq (hf : Continuous f) {X : Fin n → ℝ} {l r : Cut (List.ofFn X)} (h : l.x < r.x) :
    loss f l [] r = baseLoss f (X, 0, pe l, pe r) := by
  rw [loss_nil hf h, bias_eq hf h, err, baseLoss, List.length_ofFn]; rfl

theorem baseLoss_meas (hf : Continuous f) : Measurable (baseLoss f : State n → ℝ) := by
  have h1 := int_meas (n := n) hf (u := fun σ : State n => σ.2.2.1.1) (v := fun σ => σ.2.2.2.1) (by fun_prop) (by fun_prop)
  have h2 := int_meas (n := n) (hf.pow 2) (u := fun σ : State n => σ.2.2.1.1) (v := fun σ => σ.2.2.2.1) (by fun_prop) (by fun_prop)
  unfold baseLoss
  fun_prop

/-- The loss of the bin after d generations of cuts. -/
def stepLoss (f : ℝ → ℝ) (step : State n → Pt) : ℕ → State n → ℝ
  | 0, σ => baseLoss f σ
  | d+1, σ => if σ.2.2.1.1 < (step σ).1 then
      stepLoss f step d (σ.1, σ.2.1, σ.2.2.1, step σ) + stepLoss f step d (σ.1, σ.2.1, step σ, σ.2.2.2)
    else baseLoss f σ

theorem stepLoss_meas (hf : Continuous f) {step : State n → Pt} (hs : Measurable step) :
    ∀ d, Measurable (stepLoss f step d)
  | 0 => baseLoss_meas hf
  | d+1 => Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (((stepLoss_meas hf hs d).comp (by fun_prop)).add ((stepLoss_meas hf hs d).comp (by fun_prop))) (baseLoss_meas hf)

/-- **A measurable greedy rule.** For a continuous f there is a greedy rule for every sample whose loss is a
measurable function of the sample. -/
theorem exists_measurable_rule (hf : Continuous f) (n : ℕ) : ∃ pick : ∀ X : Fin n → ℝ, Rule (List.ofFn X),
    (∀ X, Greedy f (pick X)) ∧ Measurable fun X => treeLoss f (pick X) := by
  obtain ⟨step, hm, -, hb⟩ := exists_stepF hf n
  have hg (X : Fin n → ℝ) : Greedy f (stepRule step X 0) := by
    refine ⟨fun l r _ hlr _ hn => ?_, fun l r c _ hlr _ hc => ?_⟩
    · rcases hb X l r hlr with h | ⟨c, hc, h1, -⟩
      · exact h.2
      · rw [stepRule, dite_eq_left ⟨c, hc, h1⟩] at hn; cases hn
    · obtain ⟨h1, h2, h3⟩ := stepRule_some hc
      rcases hb X l r hlr with h | ⟨d, hd, -, h4⟩
      · exact absurd (congrArg Prod.fst (h1.symm.trans h.1)) h2.ne'
      · obtain rfl := pe_inj (h1.symm.trans hd)
        exact ⟨⟨h2, h3⟩, h4⟩
  have hl (X : Fin n → ℝ) (d : ℕ) : ∀ l r : Cut (List.ofFn X), 0 ≤ l.x → l.x < r.x → r.x ≤ 1 →
      loss f l (cuts (stepRule step X 0) d l r) r = stepLoss f step d (X, 0, pe l, pe r) := by
    induction d with
    | zero => exact fun l r _ h _ => baseLoss_eq hf h
    | succ d ih =>
      intro l r h0 hlr h1
      cases hc : stepRule step X 0 l r with
      | none =>
        have h2 : step (X, 0, pe l, pe r) = pe l := by
          rcases hb X l r hlr with h | ⟨c, hc', h1, -⟩
          · exact h.1
          · rw [stepRule, dite_eq_left ⟨c, hc', h1⟩] at hc; cases hc
        rw [stepLoss, ite_eq_right (by rw [h2]; exact lt_irrefl _)]
        simp only [cuts, hc]
        exact baseLoss_eq hf hlr
      | some c =>
        obtain ⟨h2, h3, h4⟩ := stepRule_some hc
        rw [(hg X).loss_succ hf d h0 hlr h1 hc, ih l c h0 h3 (h4.le.trans h1), ih c r (h0.trans h3.le) h4 h1,
          stepLoss, ite_eq_left (by rw [h2]; exact h3), h2]
  refine ⟨fun X => stepRule step X 0, hg, ?_⟩
  refine Measurable.iInf fun d => ?_
  have e : (fun X : Fin n → ℝ => depthLoss f (stepRule step X 0) d) =
      fun X => stepLoss f step d (X, 0, pe (left (List.ofFn X)), pe (right (List.ofFn X))) :=
    funext fun X => hl X d _ _ le_rfl zero_lt_one le_rfl
  rw [e]
  have c0 : Measurable fun X : Fin n → ℝ => pe (left (List.ofFn X)) := cutAt_meas 0
  have c1 : Measurable fun X : Fin n → ℝ => pe (right (List.ofFn X)) :=
    measurable_const.prodMk (count_le_meas.comp (measurable_id.prodMk measurable_const))
  exact (stepLoss_meas hf hm d).comp (measurable_id.prodMk (measurable_const.prodMk (c0.prodMk c1)))

/-- For a tame density there is a selection of greedy rules, for every sample size. -/
theorem Tame.exists_selection (h : Tame f) (n : ℕ) : ∃ pick : ∀ X : Fin n → ℝ, Rule (List.ofFn X),
    (∀ X, Greedy f (pick X)) ∧ Measurable fun X => treeLoss f (pick X) := by
  obtain ⟨L, _, _, _, _, _, _, _, hd, _⟩ := h.lipschitz
  obtain ⟨pick, h1, h2⟩ := exists_measurable_rule hd.h1.dens.cont n
  have e : ∀ x ∈ Icc (0:ℝ) 1, OracleCount.ext f x = f x := fun x hx => OracleCount.ext_eq hx
  refine ⟨pick, fun X => (h1 X).congr e, ?_⟩
  simpa only [treeLoss_congr e] using h2

end GreedyStuck
