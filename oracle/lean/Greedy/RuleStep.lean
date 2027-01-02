import Greedy.RuleArgmax
import Greedy.RateExists
import Greedy.BlockCut
import GeneralPilot.Selection

/-!
# The greedy cut of a bin as a measurable function

A bin is given by its two ends, each a place and a count. The target is a line a + βx. The best cut of the bin,
if a cut lowers the loss, is chosen by a function of the sample, the line and the two ends that is
measurable (`exists_step`).
-/

open MeasureTheory Set GreedyStuck GreedyBlock
noncomputable section
namespace GreedyRule

/-- A place and the number of observations on its left. -/
abbrev Pt := ℝ × ℕ

/-- The sample, the line, and the two ends of the bin. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × (ℝ × ℝ) × Pt × Pt

/-- A cut as a point. -/
def pe {X : List ℝ} (c : Cut X) : Pt := (c.x, c.k)

theorem pe_inj {X : List ℝ} {c d : Cut X} (h : pe c = pe d) : c = d := by
  cases c; cases d; simp only [pe, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

variable {n : ℕ}

theorem count_lt_meas : Measurable fun p : (Fin n → ℝ) × ℝ => (List.ofFn p.1).countP (fun y => y < p.2) := by
  simp only [List.countP_ofFn, Finset.card_filter, decide_eq_true_eq]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_snd) measurable_const measurable_const

theorem count_le_meas : Measurable fun p : (Fin n → ℝ) × ℝ => (List.ofFn p.1).countP (fun y => y ≤ p.2) := by
  simp only [List.countP_ofFn, Finset.card_filter, decide_eq_true_eq]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite
    (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd) measurable_const measurable_const

/-- The integral of the line a + βx from u to v. -/
def lin (L : ℝ × ℝ) (u v : ℝ) : ℝ := L.1*(v-u) + L.2*(v^2-u^2)/2

theorem lin_eq (a β u v : ℝ) : ∫ x in u..v, lineAt a β x = lin (a,β) u v := by
  unfold lineAt lin
  rw [intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous fun x : ℝ => β*x).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- The change of the noise at the cut (x,k), before it is squared. -/
def bump (σ : State n) (k : ℕ) (x : ℝ) : ℝ :=
  ((k:ℝ) - σ.2.2.1.2)/n - lin σ.2.1 σ.2.2.1.1 x -
    (x-σ.2.2.1.1)/(σ.2.2.2.1-σ.2.2.1.1)*(((σ.2.2.2.2:ℝ) - σ.2.2.1.2)/n - lin σ.2.1 σ.2.2.1.1 σ.2.2.2.1)

/-- What the cut takes from the bias. -/
def bend (σ : State n) (x : ℝ) : ℝ :=
  (σ.2.2.2.1-σ.2.2.1.1)*((x-σ.2.2.1.1)*(σ.2.2.2.1-x))*σ.2.1.2^2/4

/-- The gain of the cut (x,k), or zero if it is negative. -/
def gainE (σ : State n) (k : ℕ) (x : ℝ) : ℝ :=
  max 0 (bend σ x - fac σ.2.2.1.1 σ.2.2.2.1 x * bump σ k x^2)

/-- The gain is the drop of the loss. -/
theorem gainE_eq {X : Fin n → ℝ} {a β : ℝ} {l r c : Cut (List.ofFn X)} (h1 : l.x < c.x) (h2 : c.x < r.x) :
    gainE (X, (a,β), pe l, pe r) c.k c.x = max 0 (loss (lineAt a β) l [] r - loss (lineAt a β) l [c] r) := by
  rw [gainAt_eq (lineAt_cont a β) h1 h2, gainE, gainAt]
  have e1 : 0 < c.x - l.x := sub_pos.mpr h1
  have e2 : 0 < r.x - c.x := sub_pos.mpr h2
  have e3 : 0 < r.x - l.x := sub_pos.mpr (h1.trans h2)
  have t : bend (X, (a,β), pe l, pe r) c.x = fac l.x r.x c.x * tilt (lineAt a β) l.x r.x c.x^2 := by
    unfold bend fac tilt pe
    simp only [lin_eq, lin]
    field_simp
    ring
  rw [mul_sub, ← t]
  simp only [bump, pe, err, lin_eq, List.length_ofFn]

theorem gain_cont {l r β : ℝ} (h : l < r) {B : ℝ → ℝ} (hB : Continuous B) :
    ContinuousOn (fun x => max 0 ((r-l)*((x-l)*(r-x))*β^2/4 - fac l r x * B x^2)) (Icc l r) := by
  have c1 : Continuous fun x => (r-l)*((x-l)*(r-x))*β^2/4 := by fun_prop
  have hf : ∀ x ∈ Icc l r, 0 ≤ fac l r x := fun x hx =>
    div_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
  -- an end of the bin
  have hend : ∀ y, (r-l)*((y-l)*(r-y))*β^2/4 = 0 → fac l r y = 0 →
      ContinuousWithinAt (fun x => max 0 ((r-l)*((x-l)*(r-x))*β^2/4 - fac l r x * B x^2)) (Icc l r) y := by
    intro y h1 h2
    have h3 : Filter.Tendsto (fun x => max 0 ((r-l)*((x-l)*(r-x))*β^2/4)) (nhdsWithin y (Icc l r)) (nhds 0) := by
      have := ((continuous_const (y := (0:ℝ))).max c1).tendsto y
      rw [h1, max_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, h1, h2, zero_mul, sub_zero, max_self]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (Filter.Eventually.of_forall fun x => le_max_left _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact max_le_max_left _ (sub_le_self _ (mul_nonneg (hf x hx) (sq_nonneg _)))
  intro y hy
  rcases hy.1.eq_or_lt with h1 | h1
  · exact hend y (by simp [← h1]) (by simp [fac, ← h1])
  rcases hy.2.eq_or_lt with h2 | h2
  · exact hend y (by simp [h2]) (by simp [fac, h2])
  refine ContinuousAt.continuousWithinAt ?_
  have h3 : (y-l)*(r-y) ≠ 0 := (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)).ne'
  have h4 : ContinuousAt (fun x => fac l r x) y := by
    have k1 : ContinuousAt (fun x => (x-l)*(r-x)) y := by fun_prop
    have k2 : ContinuousAt (fun _ : ℝ => r-l) y := continuousAt_const
    exact k2.div k1 h3
  have h5 : ContinuousAt (fun x => B x^2) y := (hB.pow 2).continuousAt
  have h6 : ContinuousAt (fun x => fac l r x * B x^2) y := h4.mul h5
  have h7 : ContinuousAt (fun x => (r-l)*((x-l)*(r-x))*β^2/4 - fac l r x * B x^2) y := c1.continuousAt.sub h6
  have h8 : ContinuousAt (fun _ : ℝ => (0:ℝ)) y := continuousAt_const
  exact h8.max h7

theorem gainE_cont (σ : State n) (k : ℕ) (h : σ.2.2.1.1 < σ.2.2.2.1) :
    ContinuousOn (gainE σ k) (Icc σ.2.2.1.1 σ.2.2.2.1) :=
  gain_cont h (B := bump σ k) (by unfold bump lin; fun_prop)

theorem gainE_ends (σ : State n) (k : ℕ) : gainE σ k σ.2.2.1.1 = 0 ∧ gainE σ k σ.2.2.2.1 = 0 := by
  constructor <;> simp [gainE, bend, fac]

theorem gainE_meas (k : ℕ) {u : State n → ℝ} (hu : Measurable u) : Measurable fun σ : State n => gainE σ k (u σ) := by
  unfold gainE bend fac bump lin
  fun_prop

/-- An end of an interval without observations inside: an observation, or the end z of the bin. -/
def spot (σ : State n) (i : Option (Fin n)) (z : ℝ) : ℝ := i.elim z σ.1

/-- The interval from spot i to spot j lies in the bin, and k may be the count at each of its places. -/
def Fits (σ : State n) (e : Option (Fin n) × Option (Fin n) × Fin (n+1)) : Prop :=
  σ.2.2.1.1 < σ.2.2.2.1 ∧ σ.2.2.1.1 ≤ spot σ e.1 σ.2.2.1.1 ∧ spot σ e.1 σ.2.2.1.1 ≤ spot σ e.2.1 σ.2.2.2.1 ∧
    spot σ e.2.1 σ.2.2.2.1 ≤ σ.2.2.2.1 ∧
    (List.ofFn σ.1).countP (fun y => y < spot σ e.2.1 σ.2.2.2.1) ≤ e.2.2 ∧
    e.2.2 ≤ (List.ofFn σ.1).countP (fun y => y ≤ spot σ e.1 σ.2.2.1.1)

theorem spot_meas (i : Option (Fin n)) {z : State n → ℝ} (hz : Measurable z) : Measurable fun σ : State n => spot σ i (z σ) := by
  cases i with
  | none => exact hz
  | some i => exact (measurable_pi_apply i).comp measurable_fst

theorem fits_meas (e : Option (Fin n) × Option (Fin n) × Fin (n+1)) : MeasurableSet {σ : State n | Fits σ e} := by
  have m1 : Measurable fun σ : State n => σ.2.2.1.1 := by fun_prop
  have m2 : Measurable fun σ : State n => σ.2.2.2.1 := by fun_prop
  have s1 := spot_meas e.1 m1
  have s2 := spot_meas e.2.1 m2
  exact (measurableSet_lt m1 m2).inter <| (measurableSet_le m1 s1).inter <| (measurableSet_le s1 s2).inter <|
    (measurableSet_le s2 m2).inter <|
    (measurableSet_le (count_lt_meas.comp (measurable_fst.prodMk s2)) measurable_const).inter
      (measurableSet_le measurable_const (count_le_meas.comp (measurable_fst.prodMk s1)))

/-- Every cut inside the bin lies in such an interval. -/
theorem fits_cover {X : Fin n → ℝ} (L : ℝ × ℝ) {l r c : Cut (List.ofFn X)} (h1 : l.x < c.x) (h2 : c.x < r.x) :
    ∃ e, Fits (X, L, pe l, pe r) e ∧ (e.2.2:ℕ) = c.k ∧ spot (X, L, pe l, pe r) e.1 l.x ≤ c.x ∧
      c.x ≤ spot (X, L, pe l, pe r) e.2.1 r.x := by
  classical
  have hk : c.k < n+1 := Nat.lt_succ_of_le (c.above.trans (List.countP_le_length.trans_eq List.length_ofFn))
  obtain ⟨i, i1, i2, i3⟩ : ∃ i : Option (Fin n), l.x ≤ spot (X, L, pe l, pe r) i l.x ∧ spot (X, L, pe l, pe r) i l.x ≤ c.x ∧
      ∀ t, X t ≤ c.x → X t ≤ spot (X, L, pe l, pe r) i l.x := by
    let S := Finset.univ.filter fun t => l.x ≤ X t ∧ X t ≤ c.x
    by_cases hS : S.Nonempty
    · obtain ⟨t, ht, hm⟩ := S.exists_max_image X hS
      have ht' := (Finset.mem_filter.mp ht).2
      refine ⟨some t, ht'.1, ht'.2, fun t' h => ?_⟩
      rcases le_total l.x (X t') with h' | h'
      · exact hm t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h', h⟩)
      · exact h'.trans ht'.1
    · refine ⟨none, le_rfl, h1.le, fun t h => ?_⟩
      by_contra h'
      exact hS ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp h').le, h⟩⟩
  obtain ⟨j, j1, j2, j3⟩ : ∃ j : Option (Fin n), spot (X, L, pe l, pe r) j r.x ≤ r.x ∧ c.x ≤ spot (X, L, pe l, pe r) j r.x ∧
      ∀ t, c.x ≤ X t → spot (X, L, pe l, pe r) j r.x ≤ X t := by
    let S := Finset.univ.filter fun t => c.x ≤ X t ∧ X t ≤ r.x
    by_cases hS : S.Nonempty
    · obtain ⟨t, ht, hm⟩ := S.exists_min_image X hS
      have ht' := (Finset.mem_filter.mp ht).2
      refine ⟨some t, ht'.2, ht'.1, fun t' h => ?_⟩
      rcases le_total (X t') r.x with h' | h'
      · exact hm t' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, h'⟩)
      · exact ht'.2.trans h'
    · refine ⟨none, le_rfl, h2.le, fun t h => ?_⟩
      by_contra h'
      exact hS ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, (not_le.mp h').le⟩⟩
  refine ⟨(i, j, ⟨c.k, hk⟩), ⟨h1.trans h2, i1, i2.trans j2, j1, ?_, ?_⟩, rfl, i2, j2⟩
  · refine le_trans (List.countP_mono_left fun y hy hy' => ?_) c.below
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hy
    simp only [decide_eq_true_eq] at hy' ⊢
    by_contra h
    exact (j3 t (not_lt.mp h)).not_gt hy'
  · refine c.above.trans (List.countP_mono_left fun y hy hy' => ?_)
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hy
    simp only [decide_eq_true_eq] at hy' ⊢
    exact i3 t hy'

/-- **The best cut of a bin is a measurable function** of the sample, the line and the ends of the bin. The value is the left
end if no cut lowers the loss. -/
theorem exists_step (n : ℕ) : ∃ step : State n → Pt, Measurable step ∧
    (∀ σ, σ.2.2.2.1 ≤ σ.2.2.1.1 → step σ = σ.2.2.1) ∧
    ∀ (X : Fin n → ℝ) (a β : ℝ) (l r : Cut (List.ofFn X)), l.x < r.x →
      (step (X, (a,β), pe l, pe r) = pe l ∧
        ∀ c : Cut (List.ofFn X), l.x < c.x → c.x < r.x → loss (lineAt a β) l [] r ≤ loss (lineAt a β) l [c] r) ∨
      ∃ c : Cut (List.ofFn X), step (X, (a,β), pe l, pe r) = pe c ∧ (l.x < c.x ∧ c.x < r.x) ∧
        loss (lineAt a β) l [c] r < loss (lineAt a β) l [] r ∧
        ∀ d : Cut (List.ofFn X), l.x < d.x → d.x < r.x → loss (lineAt a β) l [c] r ≤ loss (lineAt a β) l [d] r := by
  classical
  let I := Option (Fin n) × Option (Fin n) × Fin (n+1)
  let at' (e : I) (σ : State n) (s : ℝ) : ℝ := spot σ e.1 σ.2.2.1.1 + s*(spot σ e.2.1 σ.2.2.2.1 - spot σ e.1 σ.2.2.1.1)
  have m1 : Measurable fun σ : State n => σ.2.2.1.1 := by fun_prop
  have m2 : Measurable fun σ : State n => σ.2.2.2.1 := by fun_prop
  have hat (e : I) {s : State n → ℝ} (hs : Measurable s) : Measurable fun σ => at' e σ (s σ) :=
    (spot_meas e.1 m1).add (hs.mul ((spot_meas e.2.1 m2).sub (spot_meas e.1 m1)))
  let F (e : I) (σ : State n) (s : ℝ) : ℝ := if Fits σ e then gainE σ e.2.2 (at' e σ s) else 0
  have hin (e : I) (σ : State n) (hσ : Fits σ e) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
      spot σ e.1 σ.2.2.1.1 ≤ at' e σ s ∧ at' e σ s ≤ spot σ e.2.1 σ.2.2.2.1 := by
    have h := sub_nonneg.mpr hσ.2.2.1
    have h1 := mul_nonneg hs.1 h
    have h2 := mul_le_mul_of_nonneg_right hs.2 h
    exact ⟨by simp only [at']; linarith, by simp only [at']; linarith⟩
  have hFm (e : I) {s : State n → ℝ} (hs : Measurable s) : Measurable fun σ => F e σ (s σ) :=
    Measurable.ite (fits_meas e) (gainE_meas _ (hat e hs)) measurable_const
  have hs := fun e => argmax_meas (F := F e) (fun x => hFm e measurable_const) fun σ => by
    by_cases hσ : Fits σ e
    · simp only [F, hσ, ite_true]
      refine (gainE_cont σ e.2.2 hσ.1).comp (by simp only [at']; fun_prop) fun s hs => ?_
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
  · intro X a β l r hlr
    set σ : State n := (X, (a,β), pe l, pe r) with hσ
    -- the gain of every cut is at most the largest gain
    have hall : ∀ d : Cut (List.ofFn X), l.x < d.x → d.x < r.x →
        loss (lineAt a β) l [] r - loss (lineAt a β) l [d] r ≤ F (b σ) σ (s (b σ) σ) := by
      intro d h1 h2
      obtain ⟨e, e1, e2, e3, e4⟩ := fits_cover (a,β) h1 h2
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
      rw [ite_eq_left e1, ht', e2, gainE_eq h1 h2]
      exact le_max_right _ _
    by_cases hp : 0 < F (b σ) σ (s (b σ) σ)
    · right
      have hfit : Fits σ (b σ) := by
        by_contra h; simp only [F, h, ite_false, lt_irrefl] at hp
      obtain ⟨i1, i2⟩ := hin (b σ) σ hfit (hs (b σ) σ).1
      have hval : F (b σ) σ (s (b σ) σ) = gainE σ (b σ).2.2 (at' (b σ) σ (s (b σ) σ)) := ite_eq_left hfit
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
        rw [hval, e, (gainE_ends σ _).1] at hp; exact lt_irrefl _ hp
      have h2 : c.x < r.x := by
        refine lt_of_le_of_ne hr fun h => ?_
        have e : x = σ.2.2.2.1 := h
        rw [hval, e, (gainE_ends σ _).2] at hp; exact lt_irrefl _ hp
      have h3 : gainE σ c.k c.x = _ := gainE_eq (a := a) (β := β) h1 h2
      have h4 : F (b σ) σ (s (b σ) σ) = max 0 (loss (lineAt a β) l [] r - loss (lineAt a β) l [c] r) := hval.trans h3
      have h5 : F (b σ) σ (s (b σ) σ) = loss (lineAt a β) l [] r - loss (lineAt a β) l [c] r := by
        rw [h4]; refine max_eq_right ?_
        by_contra h; rw [h4, max_eq_left (not_le.mp h).le] at hp; exact lt_irrefl _ hp
      refine ⟨c, ite_eq_left hp, ⟨h1, h2⟩, by linarith, fun d d1 d2 => ?_⟩
      have := hall d d1 d2
      linarith
    · left
      refine ⟨ite_eq_right hp, fun c h1 h2 => ?_⟩
      have := hall c h1 h2
      linarith [not_lt.mp hp]

end GreedyRule
