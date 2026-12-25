module

public import TameBins.ExhaustEnds
public import TameBins.ExampleSlope
import Mathlib.Tactic

/-!
# Windows, flat intervals and short pieces exhaust the density

On a curved piece one window and the neighbourhoods of the two ends suffice. The pieces are put
together by induction over the points of the finite set in `Shape`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Exhaust

variable {f : ℝ → ℝ} {T T' : Set ℝ} {η η' : ℝ} {a b : EReal} {W F W' F' : Finset (ℝ × ℝ)}

/-- An open interval, bounded or not. -/
def seg (a b : EReal) : Set ℝ := {x | a < x ∧ (x : EReal) < b}

theorem isOpen_seg (a b : EReal) : IsOpen (seg a b) :=
  (isOpen_Ioo (a := a) (b := b)).preimage continuous_coe_real_ereal

theorem measurableSet_seg (a b : EReal) : MeasurableSet (seg a b) := (isOpen_seg a b).measurableSet

theorem ordConnected_seg (a b : EReal) : (seg a b).OrdConnected := ⟨fun _ hx _ hy _ hz =>
  ⟨hx.1.trans_le (EReal.coe_le_coe_iff.2 hz.1), (EReal.coe_le_coe_iff.2 hz.2).trans_lt hy.2⟩⟩

theorem seg_nonempty (h : a < b) : ∃ x, x ∈ seg a b := by
  obtain ⟨x, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨x, h1, h2⟩

/-- Two points of the interval lie strictly between two others. -/
theorem seg_wide {x y : ℝ} (hx : x ∈ seg a b) (hy : y ∈ seg a b) :
    ∃ p ∈ seg a b, ∃ q ∈ seg a b, p < q ∧ x ∈ Ioo p q ∧ y ∈ Ioo p q := by
  wlog hxy : x ≤ y generalizing x y
  · obtain ⟨p, hp, q, hq, h1, h2, h3⟩ := this hy hx (le_of_not_ge hxy)
    exact ⟨p, hp, q, hq, h1, h3, h2⟩
  obtain ⟨p, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hx.1
  obtain ⟨q, h3, h4⟩ := EReal.lt_iff_exists_real_btwn.1 hy.2
  have h2' := EReal.coe_lt_coe_iff.1 h2
  have h3' := EReal.coe_lt_coe_iff.1 h3
  exact ⟨p, ⟨h1, h2.trans hx.2⟩, q, ⟨hy.1.trans h3, h4⟩, by linarith, ⟨h2', by linarith⟩,
    ⟨by linarith, h3'⟩⟩

/-! ## Exhausting a part -/

/-- Windows and flat intervals exhaust `T` up to short pieces. -/
structure Part (f : ℝ → ℝ) (η : ℝ) (W F : Finset (ℝ × ℝ)) (T : Set ℝ) : Prop where
  window : ∀ p ∈ W, 0 < p.2 ∧ ∃ ρ : ℝ, 0 < ρ ∧
    ContDiffOn ℝ 1 f (Ioo (p.1 - ρ) (p.1 + p.2 + ρ)) ∧
      ∀ x ∈ Ioo (p.1 - ρ) (p.1 + p.2 + ρ), 0 < f x ∧ deriv f x ≠ 0
  inside : ∀ p ∈ W, p.1 ∈ T ∧ p.1 + p.2 ∈ T
  disjoint : ∀ p ∈ W, ∀ q ∈ W, p = q ∨ p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1
  flat : ∀ p ∈ F, p.1 < p.2 ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ioo p.1 p.2, f x = c
  cover : ∃ R, Small f η R ∧ ∀ᵐ x, x ∈ T → f x ≠ 0 →
    (∃ p ∈ W, x ∈ Ico p.1 (p.1 + p.2)) ∨ (∃ p ∈ F, x ∈ Ioo p.1 p.2) ∨ x ∈ R
  rate : ∫ x in T, TameBins.rate f x ≤ (∑ p ∈ W, ∫ x in p.1..p.1 + p.2, TameBins.rate f x) + η

theorem Part.union (hi : Integrable (TameBins.rate f)) (h : Part f η W F T)
    (h' : Part f η' W' F' T') (hT : ∀ x ∈ T, ∀ y ∈ T', x < y) (hm : MeasurableSet T') :
    Part f (η + η') (W ∪ W') (F ∪ F') (T ∪ T') := by
  have hd : Disjoint W W' := Finset.disjoint_left.2 fun p hp hp' =>
    (hT _ (h.inside p hp).1 _ (h'.inside p hp').1).false
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq => ?_, fun p hp => ?_, ?_, ?_⟩
  · exact (Finset.mem_union.1 hp).elim (h.window p) (h'.window p)
  · exact (Finset.mem_union.1 hp).elim (fun hp => (h.inside p hp).imp .inl .inl)
      fun hp => (h'.inside p hp).imp .inr .inr
  · rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
    · exact h.disjoint p hp q hq
    · exact .inr (.inl (hT _ (h.inside p hp).2 _ (h'.inside q hq).1).le)
    · exact .inr (.inr (hT _ (h.inside q hq).2 _ (h'.inside p hp).1).le)
    · exact h'.disjoint p hp q hq
  · exact (Finset.mem_union.1 hp).elim (h.flat p) (h'.flat p)
  · obtain ⟨R, h1, h2⟩ := h.cover
    obtain ⟨R', h1', h2'⟩ := h'.cover
    refine ⟨_, h1.union h1', ?_⟩
    filter_upwards [h2, h2'] with x hx hx' hT h0
    rcases hT with hT | hT
    · rcases hx hT h0 with ⟨p, hp, h⟩ | ⟨p, hp, h⟩ | h
      · exact .inl ⟨p, Finset.mem_union_left _ hp, h⟩
      · exact .inr (.inl ⟨p, Finset.mem_union_left _ hp, h⟩)
      · exact .inr (.inr (.inl h))
    · rcases hx' hT h0 with ⟨p, hp, h⟩ | ⟨p, hp, h⟩ | h
      · exact .inl ⟨p, Finset.mem_union_right _ hp, h⟩
      · exact .inr (.inl ⟨p, Finset.mem_union_right _ hp, h⟩)
      · exact .inr (.inr (.inr h))
  · rw [setIntegral_union (disjoint_left.2 fun x hx hy => (hT x hx x hy).false) hm
      hi.integrableOn hi.integrableOn, Finset.sum_union hd]
    linarith [h.rate, h'.rate]

/-- One more point does not matter. -/
theorem Part.insert (h : Part f η W F T) (z : ℝ) : Part f η W F (insert z T) := by
  refine ⟨h.window, fun p hp => (h.inside p hp).imp .inr .inr, h.disjoint, h.flat, ?_, ?_⟩
  · obtain ⟨R, h1, h2⟩ := h.cover
    refine ⟨R, h1, ?_⟩
    filter_upwards [h2, compl_mem_ae_iff.2 (measure_singleton z)] with x hx hz hT
    exact hx (hT.resolve_left hz)
  · rw [setIntegral_congr_set (insert_ae_eq_self z T)]; exact h.rate

/-! ## One curved piece -/

theorem left_end (hf : Shape f) (hi : Integrable (TameBins.rate f)) (hab : a < b)
    (h : Nice f (seg a b)) (hη : 0 < η) : ∃ c ∈ seg a b, EndOK f η (seg a c) := by
  obtain ⟨d, hd⟩ := seg_nonempty hab
  induction a with
  | top => simp at hab
  | bot =>
    obtain ⟨c, hc, h1⟩ := near_infty (R := max 0 (-d)) (σ := -1) hf hi h (by simp)
      (le_max_left _ _) (fun t ht => ⟨EReal.bot_lt_coe _, lt_trans (EReal.coe_lt_coe_iff.2
        (by linarith [(le_max_right 0 (-d)).trans_lt (mem_Ioi.1 ht)])) hd.2⟩) hη
    have hc' := (le_max_right _ _).trans_lt (mem_Ioi.1 hc)
    refine ⟨-c, ⟨EReal.bot_lt_coe _, lt_trans (EReal.coe_lt_coe_iff.2 (by linarith)) hd.2⟩, ?_⟩
    convert h1 using 1
    ext x
    simp only [seg, mem_ofPred_eq, EReal.bot_lt_coe, true_and, EReal.coe_lt_coe_iff, mem_Ioi]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  | coe a =>
    have ha := EReal.coe_lt_coe_iff.1 hd.1
    obtain ⟨c, hc, h1⟩ := near_point (b := d - a) (σ := 1) hf hi h a (by simp) (by linarith)
      (fun t ht => ⟨EReal.coe_lt_coe_iff.2 (by linarith [ht.1]),
        lt_trans (EReal.coe_lt_coe_iff.2 (by linarith [ht.2])) hd.2⟩) hη
    refine ⟨a + c, ⟨EReal.coe_lt_coe_iff.2 (by linarith [hc.1]),
      lt_trans (EReal.coe_lt_coe_iff.2 (by linarith [hc.2])) hd.2⟩, ?_⟩
    convert h1 using 1
    ext x
    simp only [seg, mem_ofPred_eq, EReal.coe_lt_coe_iff, mem_Ioo]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem right_end (hf : Shape f) (hi : Integrable (TameBins.rate f)) (hab : a < b)
    (h : Nice f (seg a b)) (hη : 0 < η) : ∃ c ∈ seg a b, EndOK f η (seg c b) := by
  obtain ⟨d, hd⟩ := seg_nonempty hab
  induction b with
  | bot => simp at hab
  | top =>
    obtain ⟨c, hc, h1⟩ := near_infty (R := max 0 d) (σ := 1) hf hi h (by simp)
      (le_max_left _ _) (fun t ht => ⟨hd.1.trans (EReal.coe_lt_coe_iff.2
        (by linarith [(le_max_right 0 d).trans_lt (mem_Ioi.1 ht)])), EReal.coe_lt_top _⟩) hη
    have hc' := (le_max_right _ _).trans_lt (mem_Ioi.1 hc)
    refine ⟨c, ⟨hd.1.trans (EReal.coe_lt_coe_iff.2 (by linarith)), EReal.coe_lt_top _⟩, ?_⟩
    convert h1 using 1
    ext x
    simp only [seg, mem_ofPred_eq, EReal.coe_lt_top, and_true, EReal.coe_lt_coe_iff, mem_Ioi]
    constructor <;> intro h <;> linarith
  | coe b =>
    have hb := EReal.coe_lt_coe_iff.1 hd.2
    obtain ⟨c, hc, h1⟩ := near_point (b := b - d) (σ := -1) hf hi h b (by simp) (by linarith)
      (fun t ht => ⟨hd.1.trans (EReal.coe_lt_coe_iff.2 (by linarith [ht.2])),
        EReal.coe_lt_coe_iff.2 (by linarith [ht.1])⟩) hη
    refine ⟨b - c, ⟨hd.1.trans (EReal.coe_lt_coe_iff.2 (by linarith [hc.2])),
      EReal.coe_lt_coe_iff.2 (by linarith [hc.1])⟩, ?_⟩
    convert h1 using 1
    ext x
    simp only [seg, mem_ofPred_eq, EReal.coe_lt_coe_iff, mem_Ioo]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem curved_part (hf : Shape f) (hi : Integrable (TameBins.rate f)) (hab : a < b)
    (h : Nice f (seg a b)) (hη : 0 < η) : ∃ W, Part f η W ∅ (seg a b) := by
  obtain ⟨u, hu, h1⟩ := left_end hf hi hab h (half_pos hη)
  obtain ⟨v, hv, h2⟩ := right_end hf hi hu.2
    (h.mono fun x hx => ⟨hu.1.trans hx.1, hx.2⟩) (half_pos hη)
  have huv := EReal.coe_lt_coe_iff.1 hv.1
  have hvT : v ∈ seg a b := ⟨hu.1.trans hv.1, hv.2⟩
  have e1 : u + (v - u) = v := by ring
  refine ⟨{(u, v - u)}, ?_, ?_, ?_, by simp, ⟨seg a u ∪ seg v b, ?_, ?_⟩, ?_⟩
  · intro p hp
    rw [Finset.mem_singleton.1 hp]
    simp only [e1]
    refine ⟨by linarith, ?_⟩
    obtain ⟨p, hp, q, hq, -, h3, h4⟩ := seg_wide hu hvT
    refine ⟨min (u - p) (q - v), lt_min (by linarith [h3.1]) (by linarith [h4.2]), ?_⟩
    have hs : Ioo (u - min (u - p) (q - v)) (v + min (u - p) (q - v)) ⊆ seg a b := fun x hx =>
      (ordConnected_seg a b).out hp hq ⟨by linarith [hx.1, min_le_left (u - p) (q - v)],
        by linarith [hx.2, min_le_right (u - p) (q - v)]⟩
    exact ⟨h.smooth.mono hs, fun x hx => ⟨h.pos x (hs hx), h.slope x (hs hx)⟩⟩
  · intro p hp
    rw [Finset.mem_singleton.1 hp]
    simp only [e1]
    exact ⟨hu, hvT⟩
  · intro p hp q hq
    exact .inl ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm)
  · exact (h1.1.union h2.1).mono (subset_refl _) (by linarith)
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton v)] with x hx hT _
    rcases lt_or_ge x u with h3 | h3
    · exact .inr (.inr (.inl ⟨hT.1, EReal.coe_lt_coe_iff.2 h3⟩))
    rcases lt_or_ge x v with h4 | h4
    · exact .inl ⟨_, Finset.mem_singleton_self _, h3, by simpa using h4⟩
    · exact .inr (.inr (.inr ⟨EReal.coe_lt_coe_iff.2 (lt_of_le_of_ne h4 (Ne.symm hx)), hT.2⟩))
  · rw [Finset.sum_singleton]
    simp only [e1]
    have e2 : seg a b = (seg a u ∪ Icc u v) ∪ seg v b := by
      ext x
      constructor
      · intro hx
        rcases lt_or_ge x u with h3 | h3
        · exact .inl (.inl ⟨hx.1, EReal.coe_lt_coe_iff.2 h3⟩)
        rcases le_or_gt x v with h4 | h4
        · exact .inl (.inr ⟨h3, h4⟩)
        · exact .inr ⟨EReal.coe_lt_coe_iff.2 h4, hx.2⟩
      · rintro ((hx | hx) | hx)
        · exact ⟨hx.1, hx.2.trans hu.2⟩
        · exact (ordConnected_seg a b).out hu hvT hx
        · exact ⟨hvT.1.trans hx.1, hx.2⟩
    rw [e2, setIntegral_union ?_ (measurableSet_seg _ _) hi.integrableOn hi.integrableOn,
      setIntegral_union ?_ measurableSet_Icc hi.integrableOn hi.integrableOn,
      intervalIntegral.integral_of_le huv.le, integral_Icc_eq_integral_Ioc]
    · linarith [h1.2, h2.2]
    · exact disjoint_left.2 fun x hx hy => (EReal.coe_lt_coe_iff.1 hx.2).not_ge hy.1
    · refine disjoint_left.2 fun x hx hy => ?_
      have h3 := EReal.coe_lt_coe_iff.1 hy.1
      rcases hx with hx | hx
      · linarith [EReal.coe_lt_coe_iff.1 hx.2]
      · linarith [hx.2]

/-! ## One piece of any kind -/

theorem rate_eq_zero {x : ℝ} (h : f x = 0 ∨ deriv f x = 0) : TameBins.rate f x = 0 := by
  rcases h with h | h <;> simp [TameBins.rate, h]

theorem const_part (hf : Shape f) (hab : a < b) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ seg a b, f x = c) (hη : 0 < η) : ∃ F, Part f η ∅ F (seg a b) := by
  have hr : ∫ x in seg a b, TameBins.rate f x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => rate_eq_zero <| .inr <| by
      have : f =ᶠ[𝓝 x] fun _ => c := by
        filter_upwards [(isOpen_seg a b).mem_nhds hx] with y hy using h y hy
      rw [this.deriv_eq, deriv_const]
  have hint : IntegrableOn (fun _ => c) (seg a b) :=
    (integrableOn_congr_fun h (measurableSet_seg a b)).1 hf.density.integrable.integrableOn
  have hv : volume (seg a b) < ⊤ := by
    rw [integrableOn_const_iff] at hint
    exact hint.resolve_left (by simpa using hc.ne')
  obtain ⟨d, hd⟩ := seg_nonempty hab
  have ha : a ≠ ⊥ := by
    rintro rfl
    have : volume (Iio d) ≤ volume (seg ⊥ b) := measure_mono fun x hx =>
      ⟨EReal.bot_lt_coe _, lt_trans (EReal.coe_lt_coe_iff.2 hx) hd.2⟩
    rw [Real.volume_Iio] at this
    exact (this.trans_lt hv).false
  have hb : b ≠ ⊤ := by
    rintro rfl
    have : volume (Ioi d) ≤ volume (seg a ⊤) := measure_mono fun x hx =>
      ⟨hd.1.trans (EReal.coe_lt_coe_iff.2 hx), EReal.coe_lt_top _⟩
    rw [Real.volume_Ioi] at this
    exact (this.trans_lt hv).false
  lift a to ℝ using ⟨hab.ne_top, ha⟩
  lift b to ℝ using ⟨hb, hab.ne_bot⟩
  have e : seg a b = Ioo a b := by ext x; simp [seg]
  refine ⟨{(a, b)}, by simp, by simp, by simp, fun p hp => ?_, ⟨∅, ?_, ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 hp]
    exact ⟨EReal.coe_lt_coe_iff.1 hab, c, hc, e ▸ h⟩
  · exact (small_empty f).mono (subset_refl _) hη.le
  · exact .of_forall fun x hx _ => .inr (.inl ⟨_, Finset.mem_singleton_self _, by rwa [e] at hx⟩)
  · rw [hr]; simpa using hη.le

theorem one_part (hf : Shape f) (hi : Integrable (TameBins.rate f)) {Z : Finset ℝ}
    (hZ : ∀ a b, a < b → (∀ z ∈ Z, z ∉ Ioo a b) →
      (∀ x ∈ Ioo a b, f x = 0) ∨ (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, f x = c) ∨ Curved f a b)
    (hab : a < b) (h : ∀ z ∈ Z, z ∉ seg a b) (hη : 0 < η) : ∃ W F, Part f η W F (seg a b) := by
  have hs {p q : ℝ} (hp : p ∈ seg a b) (hq : q ∈ seg a b) : Ioo p q ⊆ seg a b := fun x hx =>
    (ordConnected_seg a b).out hp hq ⟨hx.1.le, hx.2.le⟩
  by_cases hc : ∃ p ∈ seg a b, ∃ q ∈ seg a b, p < q ∧ Curved f p q
  · obtain ⟨p, hp, q, hq, hpq, hc⟩ := hc
    set y := (p + q) / 2
    have hy : y ∈ Ioo p q := ⟨by simp only [y]; linarith, by simp only [y]; linarith⟩
    have key : ∀ x ∈ seg a b, 0 < f x ∧ ContDiffAt ℝ 1 f x ∧ deriv f x ≠ 0 := by
      intro x hx
      obtain ⟨p', hp', q', hq', hpq', h1, h2⟩ := seg_wide hx (hs hp hq hy)
      rcases hZ p' q' hpq' fun z hz hz' => h z hz (hs hp' hq' hz') with h3 | ⟨c, -, h3⟩ | h3
      · exact absurd (h3 y h2) (hc.pos y hy).ne'
      · exact absurd (deriv_eq_zero_of_flat (f := f) h2.2
          fun x hx => h3 x ⟨h2.1.trans hx.1, hx.2⟩) (hc.slope y hy)
      · exact ⟨h3.pos x h1, (h3.smooth.contDiffAt (isOpen_Ioo.mem_nhds h1)).of_le
          (by norm_num), h3.slope x h1⟩
    obtain ⟨W, hW⟩ := curved_part hf hi hab ⟨fun x hx => (key x hx).1,
      fun x hx => (key x hx).2.1.contDiffWithinAt, fun x hx => (key x hx).2.2⟩ hη
    exact ⟨W, ∅, hW⟩
  by_cases h0 : ∀ x ∈ seg a b, f x = 0
  · refine ⟨∅, ∅, by simp, by simp, by simp, by simp,
      ⟨∅, (small_empty f).mono (subset_refl _) hη.le, .of_forall fun x hx h1 =>
        (h1 (h0 x hx)).elim⟩, ?_⟩
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx => rate_eq_zero (.inl (h0 x hx))]
    simpa using hη.le
  push Not at h0
  obtain ⟨y, hy, h0⟩ := h0
  have key : ∀ x ∈ seg a b, 0 < f y ∧ f x = f y := by
    intro x hx
    obtain ⟨p', hp', q', hq', hpq', h1, h2⟩ := seg_wide hx hy
    rcases hZ p' q' hpq' fun z hz hz' => h z hz (hs hp' hq' hz') with h3 | ⟨c, hc0, h3⟩ | h3
    · exact absurd (h3 y h2) h0
    · rw [h3 x h1, h3 y h2]; exact ⟨hc0, rfl⟩
    · exact (hc ⟨p', hp', q', hq', hpq', h3⟩).elim
  obtain ⟨F, hF⟩ := const_part hf hab (key y hy).1 (fun x hx => (key x hx).2) hη
  exact ⟨∅, F, hF⟩

/-! ## All pieces -/

theorem all_parts (hf : Shape f) (hi : Integrable (TameBins.rate f)) {Z : Finset ℝ}
    (hZ : ∀ a b, a < b → (∀ z ∈ Z, z ∉ Ioo a b) →
      (∀ x ∈ Ioo a b, f x = 0) ∨ (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, f x = c) ∨ Curved f a b) (m : ℕ) :
    ∀ (a b : EReal) (η : ℝ) (Y : Finset ℝ), a < b → 0 < η → Y.card ≤ m →
      (∀ z ∈ Z, z ∈ seg a b → z ∈ Y) → ∃ W F, Part f η W F (seg a b) := by
  induction m with
  | zero =>
    intro a b η Y hab hη hm hY
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hm)
    exact one_part hf hi hZ hab (fun z hz h => by simpa using hY z hz h) hη
  | succ m ih =>
    intro a b η Y hab hη hm hY
    by_cases h : ∃ z ∈ Z, z ∈ seg a b
    · obtain ⟨z, hz, hzT⟩ := h
      have hc : (Y.erase z).card ≤ m := by
        rw [Finset.card_erase_of_mem (hY z hz hzT)]; omega
      obtain ⟨W, F, h1⟩ := ih a z (η / 2) (Y.erase z) hzT.1 (half_pos hη) hc fun y hy hyT =>
        Finset.mem_erase.2 ⟨fun e => (e ▸ hyT.2).false, hY y hy ⟨hyT.1, hyT.2.trans hzT.2⟩⟩
      obtain ⟨W', F', h2⟩ := ih z b (η / 2) (Y.erase z) hzT.2 (half_pos hη) hc fun y hy hyT =>
        Finset.mem_erase.2 ⟨fun e => (e ▸ hyT.1).false, hY y hy ⟨hzT.1.trans hyT.1, hyT.2⟩⟩
      have h3 := (h1.union hi h2 (fun x hx y hy => EReal.coe_lt_coe_iff.1 (hx.2.trans hy.1))
        (measurableSet_seg _ _)).insert z
      have e : insert z (seg a z ∪ seg z b) = seg a b := by
        ext x
        constructor
        · rintro (rfl | hx | hx)
          exacts [hzT, ⟨hx.1, hx.2.trans hzT.2⟩, ⟨hzT.1.trans hx.1, hx.2⟩]
        · intro hx
          rcases lt_trichotomy x z with h | h | h
          · exact .inr (.inl ⟨hx.1, EReal.coe_lt_coe_iff.2 h⟩)
          · exact .inl h
          · exact .inr (.inr ⟨EReal.coe_lt_coe_iff.2 h, hx.2⟩)
      rw [e, add_halves] at h3
      exact ⟨_, _, h3⟩
    · push Not at h
      exact one_part hf hi hZ hab h hη

end Exhaust

/-- **Part D.** If the integral of the rate is finite, windows and flat intervals exhaust `f`. -/
theorem exhaust_goal : ExhaustGoal := by
  intro f hf hi η hη
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨W, F, h⟩ := Exhaust.all_parts hf hi hZ Z.card ⊥ ⊤ η Z bot_lt_top hη le_rfl
    fun z hz _ => hz
  have e : Exhaust.seg ⊥ ⊤ = univ := by ext x; simp [Exhaust.seg]
  rw [e] at h
  obtain ⟨R, ⟨S, M, h1, h2, h3⟩, h4⟩ := h.cover
  have h0 : 0 ≤ fun k => (((S k).2 - (S k).1) * M k) ^ (2 / 3 : ℝ) := fun k => (h1 k).cost_nonneg
  have hs := summable_of_sum_le h0 h2
  refine ⟨W, F, S, M, h.window, h.disjoint, h.flat, fun k => ⟨(h1 k).1, (h1 k).2.1, (h1 k).2.2.1⟩,
    fun k => (h1 k).2.2.2, hs, hs.tsum_le_of_sum_le h2, ?_, by simpa using h.rate⟩
  filter_upwards [h3, h4] with x hx hx' hf0
  exact (hx' (mem_univ x) hf0).imp_right (.imp_right hx)

end TameBins
