module

public import CantorBins.SlowDensity
public import TameBins.ExampleSteps
public import Rigid.Main
import Mathlib.Tactic

/-!
# Slopes with finitely many pieces

`Germs h`: at both sides of each point `h` is equal to an analytic function near this point. Sums,
products and squares of positive parts keep this property. If the slope `h` has it and is
continuously differentiable, then `dens h` has finitely many pieces (`shape_dens`). The slope is
zero on each flat interval (`flat_zero`). If `h > 0`, the best histogram is unique with high
probability.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace CantorBins
open TameBins

variable {h h' v : ℝ → ℝ} {x : ℝ}

/-- `h` is analytic up to the point `x`, seen along the filter `l`. -/
def Germ (h : ℝ → ℝ) (x : ℝ) (l : Filter ℝ) : Prop := ∃ φ : ℝ → ℝ, AnalyticAt ℝ φ x ∧ h =ᶠ[l] φ

/-- `h` is analytic up to each point, from both sides. -/
def Germs (h : ℝ → ℝ) : Prop := ∀ x, Germ h x (𝓝[>] x) ∧ Germ h x (𝓝[<] x)

theorem Germs.add (a : Germs h) (b : Germs h') : Germs fun x => h x + h' x := fun x => by
  obtain ⟨⟨φ, a1, a2⟩, ψ, a3, a4⟩ := a x
  obtain ⟨⟨φ', b1, b2⟩, ψ', b3, b4⟩ := b x
  exact ⟨⟨_, a1.add b1, a2.add b2⟩, _, a3.add b3, a4.add b4⟩

theorem Germs.mul (a : Germs h) (b : Germs h') : Germs fun x => h x * h' x := fun x => by
  obtain ⟨⟨φ, a1, a2⟩, ψ, a3, a4⟩ := a x
  obtain ⟨⟨φ', b1, b2⟩, ψ', b3, b4⟩ := b x
  exact ⟨⟨_, a1.mul b1, a2.mul b2⟩, _, a3.mul b3, a4.mul b4⟩

theorem germs_of_analytic (h : ∀ x, AnalyticAt ℝ v x) : Germs v := fun x =>
  ⟨⟨v, h x, .rfl⟩, v, h x, .rfl⟩

theorem germs_const (c : ℝ) : Germs fun _ => c := germs_of_analytic fun _ => analyticAt_const

/-- A continuous function without zero on an interval has a sign there. -/
theorem sign_on {a b : ℝ} (hv : Continuous v) (h : ∀ y ∈ Ioo a b, v y ≠ 0) :
    (∀ y ∈ Ioo a b, 0 < v y) ∨ ∀ y ∈ Ioo a b, v y < 0 :=
  IsPreconnected.subset_or_subset (u := {x | 0 < v x}) (v := {x | v x < 0})
    (isOpen_lt continuous_const hv) (isOpen_lt hv continuous_const)
    (disjoint_left.2 fun x (h1 : 0 < v x) h2 => lt_asymm h1 h2)
    (fun x hx => (lt_or_gt_of_ne (h x hx)).symm) isPreconnected_Ioo

/-- The square of the positive part. -/
def pos2 (x : ℝ) : ℝ := max 0 x ^ 2

theorem pos2_of_nonpos {x : ℝ} (h : x ≤ 0) : pos2 x = 0 := by simp [pos2, max_eq_left h]

theorem pos2_of_nonneg {x : ℝ} (h : 0 ≤ x) : pos2 x = x ^ 2 := by simp [pos2, max_eq_right h]

/-- A nonnegative or nonpositive value on one side is enough. -/
theorem germ_pos2 {l : Filter ℝ} {φ : ℝ → ℝ} (h1 : AnalyticAt ℝ φ x) (h2 : h =ᶠ[l] φ)
    (h3 : (∀ᶠ y in l, 0 ≤ φ y) ∨ ∀ᶠ y in l, φ y ≤ 0) : Germ (fun x => pos2 (h x)) x l := by
  rcases h3 with h3 | h3
  · refine ⟨_, h1.pow 2, ?_⟩
    filter_upwards [h2, h3] with y a b
    rw [a, pos2_of_nonneg b, Pi.pow_apply]
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [h2, h3] with y a b
    rw [a, pos2_of_nonpos b]

/-- An analytic function has a sign on each side of a point. -/
theorem germ_sign {φ : ℝ → ℝ} (h1 : AnalyticAt ℝ φ x) :
    ((∀ᶠ y in 𝓝[>] x, 0 ≤ φ y) ∨ ∀ᶠ y in 𝓝[>] x, φ y ≤ 0) ∧
      ((∀ᶠ y in 𝓝[<] x, 0 ≤ φ y) ∨ ∀ᶠ y in 𝓝[<] x, φ y ≤ 0) := by
  rcases h1.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact ⟨.inl ((h2.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.ge),
      .inl ((h2.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.ge)⟩
  have h3 := h1.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h2.and h3)
  have sg {a b : ℝ} (hs : ∀ y ∈ Ioo a b, φ y ≠ 0 ∧ AnalyticAt ℝ φ y) :
      (∀ y ∈ Ioo a b, 0 < φ y) ∨ ∀ y ∈ Ioo a b, φ y < 0 := by
    by_contra! h5
    obtain ⟨⟨y, hy, h6⟩, z, hz, h7⟩ := h5
    have hc : ContinuousOn φ (Ioo a b) := fun y hy => (hs y hy).2.continuousAt.continuousWithinAt
    obtain ⟨w, hw, h8⟩ := isPreconnected_Ioo.intermediate_value hy hz hc ⟨h6, h7⟩
    exact (hs w hw).1 h8
  constructor
  · refine (sg (a := x) (b := x + ε) fun y hy => h4 ⟨?_, hy.1.ne'⟩).imp ?_ ?_
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    all_goals
      intro h5
      filter_upwards [Ioo_mem_nhdsGT (show x < x + ε by linarith)] with y hy using (h5 y hy).le
  · refine (sg (a := x - ε) (b := x) fun y hy => h4 ⟨?_, hy.2.ne⟩).imp ?_ ?_
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    all_goals
      intro h5
      filter_upwards [Ioo_mem_nhdsLT (show x - ε < x by linarith)] with y hy using (h5 y hy).le

/-- **The square of the positive part** keeps the property. -/
theorem Germs.pos2 (h1 : Germs h) : Germs fun x => pos2 (h x) := fun x => by
  obtain ⟨⟨φ, a1, a2⟩, ψ, a3, a4⟩ := h1 x
  exact ⟨germ_pos2 a1 a2 (germ_sign a1).1, germ_pos2 a3 a4 (germ_sign a3).2⟩

theorem eventually_right {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝[>] x, P y) :
    ∀ᶠ y in 𝓝[>] x, ∀ᶠ z in 𝓝 y, P z := by
  obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hb] with y hy
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using h hz

theorem eventually_left {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝[<] x, P y) :
    ∀ᶠ y in 𝓝[<] x, ∀ᶠ z in 𝓝 y, P z := by
  obtain ⟨b, hb, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsLT hb] with y hy
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using h hz

/-- The derivative has the same property. -/
theorem Germs.deriv (h1 : Germs h) : Germs (deriv h) := fun x => by
  obtain ⟨⟨φ, a1, a2⟩, ψ, a3, a4⟩ := h1 x
  exact ⟨⟨_, a1.deriv, (eventually_right a2).mono fun y (hy : h =ᶠ[𝓝 y] φ) => hy.deriv_eq⟩,
    _, a3.deriv, (eventually_left a4).mono fun y (hy : h =ᶠ[𝓝 y] ψ) => hy.deriv_eq⟩

/-- Near `x` the function is zero, or it is not zero in `x`. -/
def Fine (h : ℝ → ℝ) (x : ℝ) : Prop := (∀ᶠ y in 𝓝 x, h y = 0) ∨ h x ≠ 0

theorem Germs.fine (h1 : Germs h) (x : ℝ) : ∀ᶠ y in 𝓝[≠] x, Fine h y := by
  obtain ⟨⟨φ, a1, a2⟩, ψ, a3, a4⟩ := h1 x
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · rcases a3.eventually_eq_zero_or_eventually_ne_zero with b | b
    · exact (eventually_left (a4.and (b.filter_mono nhdsWithin_le_nhds))).mono fun y hy =>
        .inl (hy.mono fun z hz => hz.1.trans hz.2)
    · filter_upwards [a4, b.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy)] with y c d
      exact .inr (by rwa [c])
  · rcases a1.eventually_eq_zero_or_eventually_ne_zero with b | b
    · exact (eventually_right (a2.and (b.filter_mono nhdsWithin_le_nhds))).mono fun y hy =>
        .inl (hy.mono fun z hz => hz.1.trans hz.2)
    · filter_upwards [a2, b.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_gt hy)] with y c d
      exact .inr (by rwa [c])

/-- **Finitely many exceptions.** -/
theorem finite_bad {P : ℝ → Prop} (h : ∀ x, ∀ᶠ y in 𝓝[≠] x, P y) :
    {x ∈ Icc (0 : ℝ) 1 | ¬ P x}.Finite := by
  by_contra hi
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi isCompact_Icc
    fun x hx => hx.1
  obtain ⟨y, h1, h2⟩ := ((accPt_iff_frequently_nhdsNE.1 hx).and_eventually (h x)).exists
  exact h1.2 h2

/-- On an interval without exceptions the function is zero, or it has no zero. -/
theorem zero_or_ne {a b : ℝ} (hc : Continuous h) (hf : ∀ x ∈ Ioo a b, Fine h x) :
    (∀ x ∈ Ioo a b, h x = 0) ∨ ∀ x ∈ Ioo a b, h x ≠ 0 := by
  have h1 := IsPreconnected.subset_or_subset (u := {x | ∀ᶠ y in 𝓝 x, h y = 0})
    (v := {x | h x ≠ 0}) isOpen_setOfPred_eventually_nhds (isOpen_ne_fun hc continuous_const)
    (disjoint_left.2 fun x h1 h2 => h2 h1.self_of_nhds) (fun x hx => hf x hx)
    (isPreconnected_Ioo (a := a) (b := b))
  exact h1.imp (fun h x hx => (h hx).self_of_nhds) fun h x hx => h hx

/-- An interval that does not contain 0 and 1 lies in (0,1), or outside. -/
theorem place_or {a b : ℝ} (h0 : (0 : ℝ) ∉ Ioo a b) (h1 : (1 : ℝ) ∉ Ioo a b) :
    (0 ≤ a ∧ b ≤ 1) ∨ ∀ x ∈ Ioo a b, x ∉ Icc (0 : ℝ) 1 := by
  by_cases h2 : 0 ≤ a ∧ b ≤ 1
  · exact .inl h2
  · refine .inr fun x hx hx' => h2 ⟨?_, ?_⟩
    · by_contra! h3
      exact h0 ⟨h3, (hx'.1).lt_of_ne (fun e => h0 (e ▸ hx)) |>.trans hx.2⟩
    · by_contra! h3
      exact h1 ⟨hx.1.trans ((hx'.2).lt_of_ne fun e => h1 (e ▸ hx)), h3⟩

theorem order_eq (f t : ℝ → ℝ) (x : ℝ) : order f t x = t x * |deriv f x| / f x := rfl

theorem deriv_base (hs : Slope h) : deriv (base h) = h := funext fun x => (hs.hasDerivAt x).deriv

/-- **Finitely many pieces.** -/
theorem shape_dens (hs : Slope h) (hd : ContDiff ℝ 1 h) (hg : Germs h) : Shape (dens h) := by
  classical
  have hq : Continuous (deriv h) := hd.continuous_deriv le_rfl
  have fin := (finite_bad hg.fine).union (finite_bad hg.deriv.fine)
  refine ⟨hs.density, ⟨insert 0 (insert 1 fin.toFinset), fun a b hab hZ => ?_⟩, ?_⟩
  · simp only [Finset.mem_insert, forall_eq_or_imp] at hZ
    obtain ⟨h0, h1, hZ⟩ := hZ
    rcases place_or h0 h1 with ⟨ha, hb⟩ | h2
    swap
    · exact .inl fun x hx => dens_out (h2 x hx)
    have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb
    have hsub' : Ioo a b ⊆ Icc (0 : ℝ) 1 := hsub.trans Ioo_subset_Icc_self
    have f1 : ∀ x ∈ Ioo a b, Fine h x := fun x hx => by
      by_contra h3
      exact hZ x (fin.mem_toFinset.2 (.inl ⟨hsub' hx, h3⟩)) hx
    have f2 : ∀ x ∈ Ioo a b, Fine (deriv h) x := fun x hx => by
      by_contra h3
      exact hZ x (fin.mem_toFinset.2 (.inr ⟨hsub' hx, h3⟩)) hx
    have heq : EqOn (dens h) (base h) (Ioo a b) := fun x hx => dens_eq (hsub' hx)
    have hpos : ∀ x ∈ Ioo a b, 0 < dens h x := fun x hx => by linarith [(hs.bounds (hsub' hx)).1]
    right
    rcases zero_or_ne hs.cont f1 with h3 | h3
    · left
      obtain ⟨m, hm⟩ := nonempty_Ioo.2 hab
      refine ⟨dens h m, hpos m hm, fun x hx => ?_⟩
      rw [heq hx, heq hm]
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun x _ => (hs.hasDerivAt x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [deriv_base hs, h3 x hx]; rfl) hx hm
    · right
      have hC : ContDiff ℝ 2 (base h) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, deriv_base hs]
        exact ⟨fun x => (hs.hasDerivAt x).differentiableAt, by simp, hd⟩
      refine ⟨hpos, hC.contDiffOn.congr heq,
        fun x hx => by rw [hs.deriv (hsub hx)]; exact h3 x hx, ?_⟩
      have hdiff : DifferentiableOn ℝ (base h) (interior (Ioo a b)) := fun x _ =>
        (hs.hasDerivAt x).differentiableAt.differentiableWithinAt
      have hdiff' : DifferentiableOn ℝ h (interior (Ioo a b)) := fun x _ =>
        (hd.differentiable one_ne_zero x).differentiableWithinAt
      have key : (∀ x ∈ Ioo a b, 0 ≤ deriv h x) ∨ ∀ x ∈ Ioo a b, deriv h x ≤ 0 := by
        rcases zero_or_ne hq f2 with h4 | h4
        · exact .inl fun x hx => (h4 x hx).ge
        · exact (sign_on hq h4).imp (fun h x hx => (h x hx).le) fun h x hx => (h x hx).le
      rcases key with h4 | h4
      · left
        refine ConvexOn.congr (MonotoneOn.convexOn_of_deriv (convex_Ioo a b)
          hs.cont_base.continuousOn hdiff ?_) heq.symm
        rw [deriv_base hs]
        exact monotoneOn_of_deriv_nonneg (by rw [interior_Ioo]; exact convex_Ioo a b)
          hs.cont.continuousOn (by rwa [interior_interior]) fun x hx => h4 x (by simpa using hx)
      · right
        refine ConcaveOn.congr (AntitoneOn.concaveOn_of_deriv (convex_Ioo a b)
          hs.cont_base.continuousOn hdiff ?_) heq.symm
        rw [deriv_base hs]
        exact antitoneOn_of_deriv_nonpos (by rw [interior_Ioo]; exact convex_Ioo a b)
          hs.cont.continuousOn (by rwa [interior_interior]) fun x hx => h4 x (by simpa using hx)
  · -- the order tends to 0 at each end
    have b1 {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) {t : ℝ → ℝ} (ht : 0 ≤ t x) :
        0 ≤ order (dens h) t x ∧ order (dens h) t x ≤ t x := by
      rw [order_eq]
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · have h2 := (hs.bounds hx).1
        rw [hs.deriv ⟨lt_of_le_of_ne hx.1 h0.symm, lt_of_le_of_ne hx.2 h1⟩,
          abs_of_nonneg (hs.nonneg x)]
        have h3 := hs.nonneg x
        refine ⟨by positivity, (div_le_iff₀ (by linarith)).2 (mul_le_mul_of_nonneg_left ?_ ht)⟩
        linarith [hs.le x]
      · rw [dens_out hx, div_zero]; exact ⟨le_rfl, ht⟩
    have far {l : Filter ℝ} (hl : ∀ᶠ x in l, x ∉ Icc (0 : ℝ) 1) (t : ℝ → ℝ) :
        Tendsto (fun x => (order (dens h) t x : EReal)) l (𝓝 ((0 : ℝ) : EReal)) :=
      tendsto_const_nhds.congr' (hl.mono fun x hx => by
        simp only [order_eq, dens_out hx, div_zero])
    rintro l t (⟨hl | hl, rfl⟩ | ⟨z, hl, rfl⟩)
    · exact ⟨_, far (by rw [hl]; exact (eventually_gt_atTop 1).mono fun x h h' => h.not_ge h'.2) _⟩
    · exact ⟨_, far (by rw [hl]; exact (eventually_lt_atBot 0).mono fun x h h' => h.not_ge h'.1) _⟩
    · refine ⟨((0 : ℝ) : EReal), (continuous_coe_real_ereal.tendsto 0).comp ?_⟩
      have hl' : l ≤ 𝓝[≠] z := by
        rcases hl with rfl | rfl
        exacts [nhdsWithin_mono _ fun y hy => ne_of_gt hy,
          nhdsWithin_mono _ fun y hy => ne_of_lt hy]
      have h0 : ∀ c : ℝ, ∀ᶠ x in l, x ≠ c := fun c => by
        refine hl' ?_
        rcases eq_or_ne z c with rfl | hc
        · exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hc)
      have ht : Tendsto (fun x => |x - z|) l (𝓝 0) := by
        have : Tendsto (fun x => |x - z|) (𝓝 z) (𝓝 |z - z|) :=
          Continuous.tendsto (by fun_prop) z
        rw [sub_self, abs_zero] at this
        exact this.mono_left (hl'.trans nhdsWithin_le_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
      · filter_upwards [h0 0, h0 1] with x a b using
          (b1 (t := fun x => |x - z|) a b (abs_nonneg _)).1
      · filter_upwards [h0 0, h0 1] with x a b using
          (b1 (t := fun x => |x - z|) a b (abs_nonneg _)).2

/-- A flat interval lies in [0,1], and the slope is zero on it. -/
theorem flat_zero (hs : Slope h) {S : Set ℝ} (hS : IsFlat (dens h) S) :
    ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 ∧ h x = 0 := by
  obtain ⟨c, hc, hf⟩ := hS.const
  -- a point of an open set of exceptions
  have key : ∀ U : Set ℝ, IsOpen U → (U ∩ S).Nonempty →
      ∃ x ∈ U ∩ S, x ≠ 0 ∧ x ≠ 1 ∧ dens h =ᶠ[𝓝 x] fun _ => c := by
    rintro U hU ⟨x, hx⟩
    have hinf := infinite_of_mem_nhds x ((hU.inter hS.isOpen).mem_nhds hx)
    obtain ⟨y, hy, hy'⟩ := (hinf.sdiff ((finite_singleton (1 : ℝ)).insert 0 |>.union hf)).nonempty
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hy'
    refine ⟨y, hy, hy'.1.1, hy'.1.2, ?_⟩
    filter_upwards [hS.isOpen.mem_nhds hy.2, hf.isClosed.isOpen_compl.mem_nhds hy'.2] with z a b
    exact by_contra fun h1 => b ⟨a, h1⟩
  intro x hx
  constructor
  · by_contra h1
    obtain ⟨y, hy, -, -, h2⟩ := key _ isClosed_Icc.isOpen_compl ⟨x, h1, hx⟩
    exact hc.ne' (h2.self_of_nhds.symm.trans (dens_out hy.1))
  · by_contra h1
    obtain ⟨y, hy, y0, y1, h2⟩ := key _ (isOpen_ne_fun hs.cont continuous_const) ⟨x, h1, hx⟩
    by_cases h3 : y ∈ Icc (0 : ℝ) 1
    · refine hy.1 ?_
      rw [← hs.deriv ⟨lt_of_le_of_ne h3.1 y0.symm, lt_of_le_of_ne h3.2 y1⟩, h2.deriv_eq]
      simp
    · exact hc.ne' (h2.self_of_nhds.symm.trans (dens_out h3))

/-- **Uniqueness** for a positive slope. -/
theorem unique_dens (hs : Slope h) (hd : ContDiff ℝ 1 h) (hp : ∀ x, 0 < h x) :
    ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ, (samples (dens h) n).real {X | ¬ ∃! s,
      FreeCuts.IsOptimal (dens h) X s} ≤ C * Real.exp (-(c * (n : ℝ) ^ (1 / 6 : ℝ))) :=
  Rigid.unique_best (dens h) h (deriv h)
    ⟨hs.isDensity, fun x hx => by linarith [(hs.bounds hx).1], fun x hx => hs.hasDerivWithinAt hx,
      fun x _ => (hd.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt,
      (hd.continuous_deriv le_rfl).continuousOn⟩
    (.inl (hs.strictMono fun a b _ hab _ => ⟨a, left_mem_Icc.2 hab.le, hp a⟩))

end CantorBins
