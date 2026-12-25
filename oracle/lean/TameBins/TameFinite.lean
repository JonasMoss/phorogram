module

public import TameBins.TameCalculus
public import Mathlib.Analysis.Calculus.Monotone

/-!
# Definable functions are differentiable off a finite set

* `Def.finset`: off a finite set of points a definable predicate is constant on each interval.
* `Def.side`: near an end of the line, or on one side of a point, it holds or it fails.
* `DFun.finite_not_differentiableAt`: a definable function is differentiable off a finite set. Each
  interval contains a smaller one on which the function is monotone, and there Lebesgue's theorem
  gives a point where it is differentiable.
-/

open Set FirstOrder Filter MeasureTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins

universe u v
variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {P : ℝ → Prop} {f : ℝ → ℝ} {a b c d : ℝ}

/-! ## Definable sets of real numbers -/

/-- On a connected set without frontier points a predicate holds everywhere or nowhere. -/
theorem all_or_none {U : Set ℝ} (hU : IsPreconnected U) (h : Disjoint U (frontier {x | P x})) :
    (∀ x ∈ U, P x) ∨ ∀ x ∈ U, ¬P x := by
  have h1 : U ⊆ interior {x | P x} ∪ interior {x | P x}ᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact h.subset_compl_right
  rcases hU.subset_or_subset isOpen_interior isOpen_interior
    (disjoint_compl_right.mono interior_subset interior_subset) h1 with h2 | h2
  · exact Or.inl fun x hx => interior_subset (h2 hx)
  · exact Or.inr fun x hx => interior_subset (h2 hx)

protected theorem Def.frontier (hL : OMinimal L) (hP : Def L P) : (frontier {x | P x}).Finite :=
  hL.finite _ hP.definable₁

/-- Off finitely many points a definable predicate holds everywhere or nowhere on an interval. -/
protected theorem Def.finset (hL : OMinimal L) (hP : Def L P) : ∃ Z : Finset ℝ, ∀ a b,
    (∀ z ∈ Z, z ∉ Ioo a b) → (∀ x ∈ Ioo a b, P x) ∨ ∀ x ∈ Ioo a b, ¬P x := by
  refine ⟨(hP.frontier hL).toFinset, fun a b h => all_or_none isPreconnected_Ioo ?_⟩
  rw [Set.disjoint_right]
  exact fun z hz => h z ((hP.frontier hL).mem_toFinset.2 hz)

/-- Each interval contains a smaller one on which the predicate holds everywhere or nowhere. -/
protected theorem Def.shrink (hL : OMinimal L) (hP : Def L P) (hab : a < b) : ∃ c d, c < d ∧
    Ioo c d ⊆ Ioo a b ∧ ((∀ x ∈ Ioo c d, P x) ∨ ∀ x ∈ Ioo c d, ¬P x) := by
  obtain ⟨x, hx, hx'⟩ := ((Ioo_infinite hab).sdiff (hP.frontier hL)).nonempty
  have h1 : Ioo a b \ _root_.frontier {x | P x} ∈ 𝓝 x :=
    (isOpen_Ioo.sdiff isClosed_frontier).mem_nhds ⟨hx, hx'⟩
  obtain ⟨c, d, h2, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  exact ⟨c, d, h2.1.trans h2.2, h3.trans sdiff_subset,
    all_or_none isPreconnected_Ioo (disjoint_sdiff_left.mono_left h3)⟩

/-- A definable predicate that holds somewhere on each interval fails at finitely many points. -/
protected theorem Def.finite_not (hL : OMinimal L) (hP : Def L P)
    (h : ∀ a b, a < b → ∃ x ∈ Ioo a b, P x) : {x | ¬P x}.Finite := by
  refine (hP.frontier hL).subset fun x hx => ?_
  by_contra h1
  have h2 : x ∈ interior {x | P x} ∪ interior {x | P x}ᶜ := by
    rw [← compl_frontier_eq_union_interior]; exact h1
  rcases h2 with h2 | h2
  · exact hx (interior_subset h2)
  · obtain ⟨c, d, h3, h4⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 h2)
    obtain ⟨y, hy, hy'⟩ := h c d (h3.1.trans h3.2)
    exact h4 hy hy'

/-- The four kinds of ends. -/
def Side (l : Filter ℝ) : Prop := (l = atTop ∨ l = atBot) ∨ ∃ z, l = 𝓝[>] z ∨ l = 𝓝[<] z

theorem IsEnd.side {l : Filter ℝ} {t : ℝ → ℝ} (h : IsEnd l t) : Side l := by
  rcases h with ⟨h, -⟩ | ⟨z, h, -⟩
  exacts [Or.inl h, Or.inr ⟨z, h⟩]

theorem Side.neBot {l : Filter ℝ} (h : Side l) : l.NeBot := by
  rcases h with (rfl | rfl) | ⟨z, rfl | rfl⟩ <;> infer_instance

/-- A finite set is not seen from an end. -/
theorem Side.eventually_notMem {l : Filter ℝ} (h : Side l) {F : Set ℝ} (hF : F.Finite) :
    ∀ᶠ x in l, x ∉ F := by
  have h1 : ∀ z, ∀ᶠ x in 𝓝[≠] z, x ∉ F := fun z => by
    have h2 : (F \ {z})ᶜ ∈ 𝓝 z := (hF.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with x hx hx' hF
    exact hx' ⟨hF, hx⟩
  rcases h with (rfl | rfl) | ⟨z, rfl | rfl⟩
  · obtain ⟨m, hm⟩ := hF.bddAbove
    filter_upwards [eventually_gt_atTop m] with x hx hF using (hm hF).not_gt hx
  · obtain ⟨m, hm⟩ := hF.bddBelow
    filter_upwards [eventually_lt_atBot m] with x hx hF using (hm hF).not_gt hx
  · exact (h1 z).filter_mono (nhdsGT_le_nhdsNE z)
  · exact (h1 z).filter_mono (nhdsLT_le_nhdsNE z)

/-- What holds near an end holds on a connected set of the filter. -/
theorem Side.exists_preconnected {l : Filter ℝ} (h : Side l) {s : Set ℝ} (hs : s ∈ l) :
    ∃ U ∈ l, IsPreconnected U ∧ U ⊆ s := by
  rcases h with (rfl | rfl) | ⟨z, rfl | rfl⟩
  · obtain ⟨m, hm⟩ := mem_atTop_sets.1 hs
    exact ⟨Ici m, Ici_mem_atTop m, isPreconnected_Ici, hm⟩
  · obtain ⟨m, hm⟩ := mem_atBot_sets.1 hs
    exact ⟨Iic m, Iic_mem_atBot m, isPreconnected_Iic, hm⟩
  · obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
    exact ⟨Ioo z u, Ioo_mem_nhdsGT hu, isPreconnected_Ioo, hs⟩
  · obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hs
    exact ⟨Ioo u z, Ioo_mem_nhdsLT hu, isPreconnected_Ioo, hs⟩

/-- **Near an end a definable predicate holds or fails.** -/
protected theorem Def.side (hL : OMinimal L) (hP : Def L P) {l : Filter ℝ} (h : Side l) :
    (∀ᶠ x in l, P x) ∨ ∀ᶠ x in l, ¬P x := by
  obtain ⟨U, hU, h1, h2⟩ := h.exists_preconnected (h.eventually_notMem (hP.frontier hL))
  rcases all_or_none h1 (Set.disjoint_left.2 h2) with h3 | h3
  · exact Or.inl (mem_of_superset hU h3)
  · exact Or.inr (mem_of_superset hU h3)

/-- **A definable function has a limit at each end**, which may be infinite. -/
theorem DFun.exists_lim (hL : OMinimal L) (hf : DFun L f) {l : Filter ℝ} (h : Side l) :
    ∃ M : EReal, Tendsto (fun x => (f x : EReal)) l (𝓝 M) := by
  have := h.neBot
  refine tendsto_of_no_upcrossings (s := univ) dense_univ fun p _ q _ hpq => ?_
  obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hpq
  rintro ⟨h3, h4⟩
  have hd : Def L fun x => f x < r := by definable
  rcases hd.side hL h with h5 | h5
  · obtain ⟨x, h6, h7⟩ := (h4.and_eventually h5).exists
    exact absurd (EReal.coe_lt_coe_iff.1 (h2.trans h6)) h7.not_gt
  · obtain ⟨x, h6, h7⟩ := (h3.and_eventually h5).exists
    exact h7 (EReal.coe_lt_coe_iff.1 (h6.trans h1))

/-! ## Monotone on a subinterval -/

/-- If `A` holds next to each point of `S` on the left and `B` on the right, and the two exclude
each other, then `S` is countable. -/
theorem countable_of_sides {S : Set ℝ} {A B : ℝ → ℝ → Prop}
    (h : ∀ x ∈ S, (∀ᶠ y in 𝓝[<] x, A x y) ∧ ∀ᶠ y in 𝓝[>] x, B x y)
    (hAB : ∀ x y, B x y → A y x → False) : S.Countable := by
  have h1 : S ⊆ ⋃ (p : ℚ) (q : ℚ), {x : ℝ | ((p : ℝ) < x ∧ x < q) ∧
      (∀ y : ℝ, p < y → y < x → A x y) ∧ ∀ y : ℝ, x < y → y < q → B x y} := by
    intro x hx
    obtain ⟨h2, h3⟩ := h x hx
    obtain ⟨u, hu, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h2
    obtain ⟨v, hv, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
    obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (show u < x from hu)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x < v from hv)
    simp only [mem_iUnion]
    exact ⟨p, q, ⟨hp', hq⟩, fun y h4 h5 => h2 ⟨hp.trans h4, h5⟩,
      fun y h4 h5 => h3 ⟨h4, h5.trans hq'⟩⟩
  refine (countable_iUnion fun p => countable_iUnion fun q => ?_).mono h1
  refine Set.Subsingleton.countable ?_
  have key : ∀ x y : ℝ, ((∀ y : ℝ, x < y → y < q → B x y)) → (∀ z : ℝ, p < z → z < y → A y z) →
      p < x → y < q → ¬x < y := fun x y h1 h2 h3 h4 h5 => hAB x y (h1 y h5 h4) (h2 x h3 h5)
  rintro x ⟨⟨x1, x2⟩, x3, x4⟩ y ⟨⟨y1, y2⟩, y3, y4⟩
  exact le_antisymm (not_lt.1 (key y x y4 x3 y1 x2)) (not_lt.1 (key x y x4 y3 x1 y2))

/-- A function that increases near each point increases. -/
theorem monotoneOn_of_sides (h1 : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[<] x, f y ≤ f x)
    (h2 : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[>] x, f x ≤ f y) : MonotoneOn f (Ioo a b) := by
  intro x hx y hy hxy
  by_contra hf
  set S : Set ℝ := {t | t ∈ Icc x y ∧ ∀ u ∈ Icc x t, f x ≤ f u}
  have hxS : x ∈ S := ⟨⟨le_rfl, hxy⟩, fun u hu => by rw [le_antisymm hu.2 hu.1]⟩
  have hB : BddAbove S := ⟨y, fun t ht => ht.1.2⟩
  have hs1 : x ≤ sSup S := le_csSup hB hxS
  have hs2 : sSup S ≤ y := csSup_le ⟨x, hxS⟩ fun t ht => ht.1.2
  have hsm : sSup S ∈ Ioo a b := ⟨hx.1.trans_le hs1, hs2.trans_lt hy.2⟩
  have below : ∀ u, x ≤ u → u < sSup S → f x ≤ f u := fun u hu hu' => by
    obtain ⟨t, ht, ht'⟩ := exists_lt_of_lt_csSup ⟨x, hxS⟩ hu'
    exact ht.2 u ⟨hu, ht'.le⟩
  have hfs : f x ≤ f (sSup S) := by
    rcases hs1.eq_or_lt with h | h
    · rw [← h]
    · obtain ⟨u, h3, h4⟩ := ((h1 _ hsm).and (Ioo_mem_nhdsLT h)).exists
      exact (below u h4.1.le h4.2).trans h3
  have hlt : sSup S < y := hs2.lt_of_ne fun h => hf (h ▸ hfs)
  obtain ⟨v, hv, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h2 _ hsm)
  obtain ⟨w, hw1, hw2⟩ := exists_between (lt_min (show sSup S < v from hv) hlt)
  refine (le_csSup hB (a := w) ⟨⟨hs1.trans hw1.le, (hw2.trans_le (min_le_right _ _)).le⟩,
    fun u hu => ?_⟩).not_gt hw1
  rcases lt_trichotomy u (sSup S) with h | h | h
  · exact below u hu.1 h
  · rw [h]; exact hfs
  · exact hfs.trans (h3 ⟨h, hu.2.trans_lt (hw2.trans_le (min_le_left _ _))⟩)

theorem antitoneOn_of_sides (h1 : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[<] x, f x ≤ f y)
    (h2 : ∀ x ∈ Ioo a b, ∀ᶠ y in 𝓝[>] x, f y ≤ f x) : AntitoneOn f (Ioo a b) := by
  have := monotoneOn_of_sides (f := fun x => -f x) (fun x hx => (h1 x hx).mono fun _ => neg_le_neg)
    fun x hx => (h2 x hx).mono fun _ => neg_le_neg
  exact fun x hx y hy hxy => neg_le_neg_iff.1 (this hx hy hxy)

/-- **Each interval contains a smaller one on which a definable function is monotone.** -/
theorem DFun.exists_monotone (hL : OMinimal L) (hf : DFun L f) (hab : a < b) : ∃ c d, c < d ∧
    Ioo c d ⊆ Ioo a b ∧ (MonotoneOn f (Ioo c d) ∨ AntitoneOn f (Ioo c d)) := by
  have hr : Def L fun x => ∀ᶠ y in 𝓝[>] x, f x ≤ f y := by
    refine Def.congr (P := fun x => ∃ u, x < u ∧ ∀ y, x < y → y < u → f x ≤ f y) (by definable)
      fun x => mem_nhdsGT_iff_exists_Ioo_subset.trans ?_
    exact exists_congr fun u => and_congr_right fun _ =>
      ⟨fun h y h1 h2 => h ⟨h1, h2⟩, fun h y hy => h y hy.1 hy.2⟩
  have hl : Def L fun x => ∀ᶠ y in 𝓝[<] x, f y ≤ f x := by
    refine Def.congr (P := fun x => ∃ u, u < x ∧ ∀ y, u < y → y < x → f y ≤ f x) (by definable)
      fun x => mem_nhdsLT_iff_exists_Ioo_subset.trans ?_
    exact exists_congr fun u => and_congr_right fun _ =>
      ⟨fun h y h1 h2 => h ⟨h1, h2⟩, fun h y hy => h y hy.1 hy.2⟩
  have nr : ∀ x, (¬∀ᶠ y in 𝓝[>] x, f x ≤ f y) → ∀ᶠ y in 𝓝[>] x, f y < f x := fun x h => by
    have hd : Def L fun y => f x ≤ f y := by definable
    exact ((hd.side hL (Or.inr ⟨x, Or.inl rfl⟩)).resolve_left h).mono fun _ => not_le.1
  have nl : ∀ x, (¬∀ᶠ y in 𝓝[<] x, f y ≤ f x) → ∀ᶠ y in 𝓝[<] x, f x < f y := fun x h => by
    have hd : Def L fun y => f y ≤ f x := by definable
    exact ((hd.side hL (Or.inr ⟨x, Or.inr rfl⟩)).resolve_left h).mono fun _ => not_le.1
  obtain ⟨c, d, h1, h2, h3⟩ := hr.shrink hL hab
  obtain ⟨p, q, h4, h5, h6⟩ := hl.shrink hL h1
  have hunc : ¬(Ioo p q).Countable := fun h => (Cardinal.Real.Ioo_countable_iff.1 h).not_gt h4
  refine ⟨p, q, h4, h5.trans h2, ?_⟩
  rcases h3 with h3 | h3 <;> rcases h6 with h6 | h6
  · exact Or.inl (monotoneOn_of_sides h6 fun x hx => h3 x (h5 hx))
  · exact absurd (countable_of_sides (A := fun x y => f x < f y) (B := fun x y => f x ≤ f y)
      (fun x hx => ⟨nl x (h6 x hx), h3 x (h5 hx)⟩) fun x y h h' => h'.not_ge h) hunc
  · exact absurd (countable_of_sides (A := fun x y => f y ≤ f x) (B := fun x y => f y < f x)
      (fun x hx => ⟨h6 x hx, nr x (h3 x (h5 hx))⟩) fun x y h h' => h.not_ge h') hunc
  · exact Or.inr (antitoneOn_of_sides (fun x hx => (nl x (h6 x hx)).mono fun _ => le_of_lt)
      fun x hx => (nr x (h3 x (h5 hx))).mono fun _ => le_of_lt)

/-! ## Differentiability -/

theorem exists_differentiableAt (hab : a < b) (h : MonotoneOn f (Ioo a b)) :
    ∃ x ∈ Ioo a b, DifferentiableAt ℝ f x := by
  have h1 := h.ae_differentiableWithinAt measurableSet_Ioo
  have h2 : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.2 fun h0 => by
    have h3 := Measure.restrict_eq_zero.1 h0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
    linarith
  obtain ⟨x, h3, h4⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨x, h4, h3.differentiableAt (isOpen_Ioo.mem_nhds h4)⟩

/-- **A definable function is differentiable off a finite set.** -/
theorem DFun.finite_not_differentiableAt (hL : OMinimal L) (hf : DFun L f) :
    {x | ¬DifferentiableAt ℝ f x}.Finite := by
  refine (Def.differentiableAt hL hf).finite_not hL fun a b hab => ?_
  obtain ⟨c, d, h1, h2, h3 | h3⟩ := hf.exists_monotone hL hab
  · obtain ⟨x, hx, h4⟩ := exists_differentiableAt h1 h3
    exact ⟨x, h2 hx, h4⟩
  · obtain ⟨x, hx, h4⟩ := exists_differentiableAt h1 h3.neg
    exact ⟨x, h2 hx, by simpa using h4.neg⟩

theorem DFun.eventually_differentiableAt (hL : OMinimal L) (hf : DFun L f) {l : Filter ℝ}
    (h : Side l) : ∀ᶠ x in l, DifferentiableAt ℝ f x :=
  (h.eventually_notMem (hf.finite_not_differentiableAt hL)).mono fun _ => not_not.1

end TameBins
