module

public import TameBins.RestInterface
public import TameBins.ExhaustMain
public import TameBins.NormalWindow

/-!
# The gaps between special points

A finite set `Z` cuts the line into open intervals, the gaps (`gaps Z`), with ends in `Z ∪ {±∞}`. An
interval that has no point of `Z` inside lies in the closure of a gap (`exists_gap`), and the
closures of two gaps have at most one common point (`gaps_apart`). For a density in the class each
gap of the set in `Shape`, or of a larger set, is empty, flat or curved (`gap_kind`). A curved gap
has a curved end on both sides, and short arms at the ends have a small probability
(`arm_small`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Rest
open Exhaust (seg seg_wide seg_nonempty ordConnected_seg)

variable {f : ℝ → ℝ} {Z : Finset ℝ} {a b : EReal} {g g' : EReal × EReal} {x y η : ℝ}

/-! ## Gaps -/

/-- The points of `Z` and the two ends of the line. -/
def points (Z : Finset ℝ) : Finset EReal := insert ⊥ (insert ⊤ (Z.image Real.toEReal))

theorem mem_points {e : EReal} : e ∈ points Z ↔ e = ⊥ ∨ e = ⊤ ∨ ∃ z ∈ Z, (z : EReal) = e := by
  simp [points]

/-- The gaps between neighbouring points. -/
def gaps (Z : Finset ℝ) : Finset (EReal × EReal) := by
  classical
  exact (points Z ×ˢ points Z).filter fun g => g.1 < g.2 ∧ ∀ z ∈ Z, z ∉ seg g.1 g.2

theorem mem_gaps : g ∈ gaps Z ↔
    (g.1 ∈ points Z ∧ g.2 ∈ points Z) ∧ g.1 < g.2 ∧ ∀ z ∈ Z, z ∉ seg g.1 g.2 := by
  simp [gaps]

/-- An interval without a point of `Z` inside lies in the closure of a gap. -/
theorem exists_gap (hxy : x < y) (h : ∀ z ∈ Z, z ∉ Ioo x y) :
    ∃ g ∈ gaps Z, g.1 ≤ x ∧ (y : EReal) ≤ g.2 := by
  classical
  have h1 : ((points Z).filter fun e => e ≤ (x : EReal)).Nonempty :=
    ⟨⊥, by simp [points]⟩
  have h2 : ((points Z).filter fun e => (y : EReal) ≤ e).Nonempty :=
    ⟨⊤, by simp [points]⟩
  obtain ⟨a, ha, m1⟩ := Finset.exists_max_image _ id h1
  obtain ⟨b, hb, m2⟩ := Finset.exists_min_image _ id h2
  have k1 := Finset.mem_filter.1 ha
  have k2 := Finset.mem_filter.1 hb
  refine ⟨(a, b), mem_gaps.2 ⟨⟨k1.1, k2.1⟩, k1.2.trans_lt
    ((EReal.coe_lt_coe_iff.2 hxy).trans_le k2.2), fun z hz hz' => ?_⟩, k1.2, k2.2⟩
  have hp : (z : EReal) ∈ points Z := mem_points.2 (.inr (.inr ⟨z, hz, rfl⟩))
  rcases le_or_gt z x with h3 | h3
  · exact (hz'.1.trans_le (m1 _ (Finset.mem_filter.2
      ⟨hp, EReal.coe_le_coe_iff.2 h3⟩))).false
  · have h4 : y ≤ z := not_lt.1 fun h4 => h z hz ⟨h3, h4⟩
    exact (hz'.2.trans_le (m2 _ (Finset.mem_filter.2
      ⟨hp, EReal.coe_le_coe_iff.2 h4⟩))).false

theorem not_between {e : EReal} (hg : g ∈ gaps Z) (he : e ∈ points Z) : e ≤ g.1 ∨ g.2 ≤ e := by
  by_contra hc
  push Not at hc
  rcases mem_points.1 he with rfl | rfl | ⟨z, hz, rfl⟩
  · simp at hc
  · simp at hc
  · exact (mem_gaps.1 hg).2.2 z hz hc

/-- Different gaps are on different sides of a point. -/
theorem gaps_apart (hg : g ∈ gaps Z) (hg' : g' ∈ gaps Z) (h : g ≠ g') :
    g.2 ≤ g'.1 ∨ g'.2 ≤ g.1 := by
  by_contra hc
  push Not at hc
  have h1 := mem_gaps.1 hg
  have h2 := mem_gaps.1 hg'
  refine h (Prod.ext (le_antisymm ?_ ?_) (le_antisymm ?_ ?_))
  · exact (not_between hg' h1.1.1).resolve_right (not_le.2 hc.2)
  · exact (not_between hg h2.1.1).resolve_right (not_le.2 hc.1)
  · exact (not_between hg h2.1.2).resolve_left (not_le.2 hc.2)
  · exact (not_between hg' h1.1.2).resolve_left (not_le.2 hc.1)

/-! ## The kinds of gaps -/

/-- `f` is curved on the open interval. -/
def CurvedOn (f : ℝ → ℝ) (a b : EReal) : Prop :=
  ∀ p ∈ seg a b, ∀ q ∈ seg a b, p < q → Curved f p q

/-- On an interval without a special point `f` is zero, constant or curved. -/
theorem gap_kind (hZ : ∀ a b, a < b → (∀ z ∈ Z, z ∉ Ioo a b) →
      (∀ x ∈ Ioo a b, f x = 0) ∨ (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, f x = c) ∨ Curved f a b)
    (h : ∀ z ∈ Z, z ∉ seg a b) : (∀ x ∈ seg a b, f x = 0) ∨
      (∃ c, 0 < c ∧ ∀ x ∈ seg a b, f x = c) ∨ CurvedOn f a b := by
  have hs {p q : ℝ} (hp : p ∈ seg a b) (hq : q ∈ seg a b) : Ioo p q ⊆ seg a b := fun x hx =>
    (ordConnected_seg a b).out hp hq ⟨hx.1.le, hx.2.le⟩
  by_cases hc : ∃ p ∈ seg a b, ∃ q ∈ seg a b, p < q ∧ Curved f p q
  · obtain ⟨p, hp, q, hq, hpq, hc⟩ := hc
    have hy : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
    refine .inr (.inr fun p₁ hp₁ q₁ hq₁ hpq₁ => ?_)
    obtain ⟨p', hp', q', hq', hpq', h1, h2⟩ := seg_wide hp₁ hq₁
    obtain ⟨p'', hp'', q'', hq'', hpq'', h1', h2'⟩ := seg_wide hp hq
    have hm : (p + q) / 2 ∈ Ioo (min p₁ p'') (max q₁ q'') :=
      ⟨(min_le_right _ _).trans_lt (h1'.1.trans hy.1), (hy.2.trans h2'.2).trans_le (le_max_right _ _)⟩
    have a1 : min p₁ p'' ∈ seg a b := by rcases min_choice p₁ p'' with e | e <;> rw [e] <;> assumption
    have a2 : max q₁ q'' ∈ seg a b := by rcases max_choice q₁ q'' with e | e <;> rw [e] <;> assumption
    have a3 : min p₁ p'' < max q₁ q'' := hm.1.trans hm.2
    rcases hZ _ _ a3 fun z hz hz' => h z hz (hs a1 a2 hz') with h3 | ⟨c, -, h3⟩ | h3
    · exact absurd (h3 _ hm) (hc.pos _ hy).ne'
    · exact absurd (deriv_eq_zero_of_flat (f := f) hm.2
        fun x hx => h3 x ⟨hm.1.trans hx.1, hx.2⟩) (hc.slope _ hy)
    · have hsub : Ioo p₁ q₁ ⊆ Ioo (min p₁ p'') (max q₁ q'') :=
        Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _)
      exact ⟨fun x hx => h3.pos x (hsub hx), h3.smooth.mono hsub, fun x hx => h3.slope x (hsub hx),
        h3.convex.imp (fun k => k.subset hsub (convex_Ioo _ _)) fun k =>
          k.subset hsub (convex_Ioo _ _)⟩
  by_cases h0 : ∀ x ∈ seg a b, f x = 0
  · exact .inl h0
  push Not at h0
  obtain ⟨y, hy, h0⟩ := h0
  have key : ∀ x ∈ seg a b, 0 < f y ∧ f x = f y := by
    intro x hx
    obtain ⟨p', hp', q', hq', hpq', h1, h2⟩ := seg_wide hx hy
    rcases hZ p' q' hpq' fun z hz hz' => h z hz (hs hp' hq' hz') with h3 | ⟨c, hc0, h3⟩ | h3
    · exact absurd (h3 y h2) h0
    · rw [h3 x h1, h3 y h2]; exact ⟨hc0, rfl⟩
    · exact (hc ⟨p', hp', q', hq', hpq', h3⟩).elim
  exact .inr (.inl ⟨f y, (key y hy).1, fun x hx => (key x hx).2⟩)

/-- A compact part of a curved gap is a window. -/
theorem CurvedOn.window (h : CurvedOn f a b) {u w : ℝ} (hu : u ∈ seg a b) (hw : w ∈ seg a b)
    (huw : u < w) : IsWindow f u w := by
  obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := seg_wide hu hw
  have hc := h p hp q hq hpq
  have hs : Ioo (u - min (u - p) (q - w)) (w + min (u - p) (q - w)) ⊆ Ioo p q := fun x hx =>
    ⟨by linarith [hx.1, min_le_left (u - p) (q - w)],
      by linarith [hx.2, min_le_right (u - p) (q - w)]⟩
  exact ⟨huw, _, lt_min (sub_pos.2 h1.1) (sub_pos.2 h2.2), (hc.smooth.mono hs).of_le (by norm_num),
    fun x hx => ⟨hc.pos x (hs hx), hc.slope x (hs hx)⟩⟩

theorem CurvedOn.around (h : CurvedOn f a b) {u w : ℝ} (hu : u ∈ seg a b) (hw : w ∈ seg a b) :
    ∃ p q, p < u ∧ w < q ∧ Curved f p q := by
  obtain ⟨p, hp, q, hq, hpq, h1, h2⟩ := seg_wide hu hw
  exact ⟨p, q, h1.1, h2.2, h p hp q hq hpq⟩

/-! ## Ends and arms -/

/-- The lower end of a gap. -/
def loEnd (a : EReal) : End := open Classical in if a = ⊥ then .bot else .right a.toReal

/-- The upper end of a gap. -/
def hiEnd (b : EReal) : End := open Classical in if b = ⊤ then .top else .left b.toReal

theorem loEnd_bot : loEnd ⊥ = .bot := by simp [loEnd]

theorem loEnd_coe (a : ℝ) : loEnd a = .right a := by simp [loEnd]

theorem hiEnd_top : hiEnd ⊤ = .top := by simp [hiEnd]

theorem hiEnd_coe (b : ℝ) : hiEnd b = .left b := by simp [hiEnd]

theorem lo_near {d : ℝ} (h : a < d) : ∀ᶠ c : ℝ in (loEnd a).filter, a < (c : EReal) ∧ c < d := by
  induction a with
  | bot =>
    rw [loEnd_bot]
    filter_upwards [eventually_lt_atBot d] with c hc using ⟨EReal.bot_lt_coe _, hc⟩
  | coe a =>
    rw [loEnd_coe]
    filter_upwards [Ioo_mem_nhdsGT (EReal.coe_lt_coe_iff.1 h)] with c hc using
      ⟨EReal.coe_lt_coe_iff.2 hc.1, hc.2⟩
  | top => simp at h

theorem hi_near {d : ℝ} (h : (d : EReal) < b) :
    ∀ᶠ c : ℝ in (hiEnd b).filter, d < c ∧ (c : EReal) < b := by
  induction b with
  | top =>
    rw [hiEnd_top]
    filter_upwards [eventually_gt_atTop d] with c hc using ⟨hc, EReal.coe_lt_top _⟩
  | coe a =>
    rw [hiEnd_coe]
    filter_upwards [Ioo_mem_nhdsLT (EReal.coe_lt_coe_iff.1 h)] with c hc using
      ⟨hc.1, EReal.coe_lt_coe_iff.2 hc.2⟩
  | bot => simp at h

theorem mem_loArm {c : ℝ} (h : a < ⊤) : x ∈ (loEnd a).arm c ↔ a ≤ x ∧ x ≤ c := by
  induction a with
  | bot => simp [loEnd_bot, End.arm]
  | coe a => simp [loEnd_coe, End.arm]
  | top => simp at h

theorem mem_hiArm {c : ℝ} (h : ⊥ < b) : x ∈ (hiEnd b).arm c ↔ c ≤ x ∧ (x : EReal) ≤ b := by
  induction b with
  | bot => simp at h
  | coe a => simp [hiEnd_coe, End.arm]
  | top => simp [hiEnd_top, End.arm]

theorem CurvedOn.lo (h : CurvedOn f a b) (hab : a < b) : CurvedEnd f (loEnd a) := by
  obtain ⟨d, hd⟩ := seg_nonempty hab
  refine ⟨{c : ℝ | a < c ∧ c < d}, lo_near hd.1, ⟨fun x hx y hy z hz => ⟨hx.1.trans_le
    (EReal.coe_le_coe_iff.2 hz.1), hz.2.trans_lt hy.2⟩⟩, fun p hp q hq hpq => h p ?_ q ?_ hpq⟩
  · exact ⟨hp.1, (EReal.coe_lt_coe_iff.2 hp.2).trans hd.2⟩
  · exact ⟨hq.1, (EReal.coe_lt_coe_iff.2 hq.2).trans hd.2⟩

theorem CurvedOn.hi (h : CurvedOn f a b) (hab : a < b) : CurvedEnd f (hiEnd b) := by
  obtain ⟨d, hd⟩ := seg_nonempty hab
  refine ⟨{c : ℝ | d < c ∧ (c : EReal) < b}, hi_near hd.2, ⟨fun x hx y hy z hz => ⟨hx.1.trans_le hz.1,
    (EReal.coe_le_coe_iff.2 hz.2).trans_lt hy.2⟩⟩, fun p hp q hq hpq => h p ?_ q ?_ hpq⟩
  · exact ⟨hd.1.trans (EReal.coe_lt_coe_iff.2 hp.1), hp.2⟩
  · exact ⟨hd.1.trans (EReal.coe_lt_coe_iff.2 hq.1), hq.2⟩

theorem law_noAtoms (f : ℝ → ℝ) : NullSingletonClass (law f) :=
  ⟨fun x => withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- Short arms have a small probability. -/
theorem arm_small (hf : Density f) (e : End) (hη : 0 < η) :
    ∀ᶠ c in e.filter, (law f).real (e.arm c) ≤ η := by
  have := hf.prob
  have := law_noAtoms f
  have pt (z : ℝ) : ∀ᶠ δ in 𝓝 (0 : ℝ), (law f).real (Icc (z - δ) (z + δ)) ≤ η := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_Icc (μ := law f) z)
    filter_upwards [h1.eventually (gt_mem_nhds hη)] with δ h using h.le
  cases e with
  | top =>
    have h1 := ((tendsto_cdf_atTop (law f)).comp
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).eventually
      (lt_mem_nhds (show 1 - η < 1 by linarith))
    filter_upwards [h1] with c hc
    simp only [Function.comp_apply, id, cdf_eq_real] at hc
    have h2 : (law f).real (Ici c) ≤ (law f).real (Iic (c + -1))ᶜ :=
      measureReal_mono fun x (hx : c ≤ x) => not_le.2 (by linarith)
    rw [probReal_compl_eq_one_sub measurableSet_Iic] at h2
    exact h2.trans (by linarith)
  | bot =>
    filter_upwards [(tendsto_cdf_atBot (law f)).eventually (gt_mem_nhds hη)] with c hc
    rw [cdf_eq_real] at hc
    exact hc.le
  | right z =>
    have h1 : Tendsto (fun c : ℝ => c - z) (𝓝[>] z) (𝓝 0) := by
      have : Tendsto (fun c : ℝ => c - z) (𝓝 z) (𝓝 (z - z)) := tendsto_id.sub_const z
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (pt z), self_mem_nhdsWithin] with c hc (hz : z < c)
    exact (measureReal_mono (Icc_subset_Icc (by linarith) (by linarith))).trans hc
  | left z =>
    have h1 : Tendsto (fun c : ℝ => z - c) (𝓝[<] z) (𝓝 0) := by
      have : Tendsto (fun c : ℝ => z - c) (𝓝 z) (𝓝 (z - z)) := tendsto_id.const_sub z
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually (pt z), self_mem_nhdsWithin] with c hc (hz : c < z)
    exact (measureReal_mono (Icc_subset_Icc (by linarith) (by linarith))).trans hc

end TameBins.Rest
