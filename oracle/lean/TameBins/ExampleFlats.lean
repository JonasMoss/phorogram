module

public import TameBins.ExampleSlope

/-!
# Every density in the class has a list of its flat intervals

So the hypothesis `Flats f J` of the limit theorems can always be met (`exists_flats`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f : ℝ → ℝ} {S T : Set ℝ} {Z : Finset ℝ} {c x y : ℝ}

/-- `f` has the pieces of `Shape` between the points of `Z`. -/
def Pieces (f : ℝ → ℝ) (Z : Finset ℝ) : Prop := ∀ a b, a < b → (∀ z ∈ Z, z ∉ Ioo a b) →
  (∀ x ∈ Ioo a b, f x = 0) ∨ (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, f x = c) ∨ Curved f a b

/-- A piece that meets a flat interval of height `c` has the height `c`. -/
theorem piece_const (hZ : Pieces f Z) {a b : ℝ} (hab : ∀ z ∈ Z, z ∉ Ioo a b) (hS : IsOpen S)
    (hc : 0 < c) (h : {x ∈ S | f x ≠ c}.Finite) (hx : x ∈ S) (hx' : x ∈ Ioo a b) :
    ∀ y ∈ Ioo a b, f y = c := by
  have hinf : (S ∩ Ioo a b).Infinite :=
    infinite_of_mem_nhds x (inter_mem (hS.mem_nhds hx) (isOpen_Ioo.mem_nhds hx'))
  obtain ⟨u, hu, hu'⟩ := (hinf.sdiff h).nonempty
  have hfu : f u = c := by_contra fun h1 => hu' ⟨hu.1, h1⟩
  have near : ∀ᶠ y in 𝓝 u, f y = c := by
    filter_upwards [hS.mem_nhds hu.1, h.isClosed.isOpen_compl.mem_nhds hu'] with y p q
    exact by_contra fun h1 => q ⟨p, h1⟩
  rcases hZ a b (hx'.1.trans hx'.2) hab with h1 | ⟨d, _, h1⟩ | h1
  · exact absurd (hfu.symm.trans (h1 u hu.2)) hc.ne'
  · have := hfu.symm.trans (h1 u hu.2)
    intro y hy
    rw [h1 y hy, this]
  · exact absurd ((hasDerivAt_const u c).congr_of_eventuallyEq near).deriv (h1.slope u hu.2)

/-- The exceptional points of a flat interval belong to `Z`. -/
theorem flat_exception (hZ : Pieces f Z) (hS : IsOpen S) (hc : 0 < c)
    (h : {x ∈ S | f x ≠ c}.Finite) : ∀ x ∈ S, x ∉ Z → f x = c := by
  intro x hx hxZ
  obtain ⟨a, b, hab, h'⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hxZ)
  exact piece_const hZ (fun y hy hy' => h' hy' hy) hS hc h hx hab x hab

/-- The union of two flat intervals that meet is flat. -/
theorem IsFlat.union (hS : IsFlat f S) (hT : IsFlat f T) (h : (S ∩ T).Nonempty) :
    IsFlat f (S ∪ T) := by
  obtain ⟨c, hc, h1⟩ := hS.const
  obtain ⟨d, hd, h2⟩ := hT.const
  obtain ⟨x, hx⟩ := h
  have hinf : (S ∩ T).Infinite := infinite_of_mem_nhds x ((hS.isOpen.inter hT.isOpen).mem_nhds hx)
  obtain ⟨u, hu, hu'⟩ := (hinf.sdiff (h1.union h2)).nonempty
  have e1 : f u = c := by_contra fun h => hu' (Or.inl ⟨hu.1, h⟩)
  have e2 : f u = d := by_contra fun h => hu' (Or.inr ⟨hu.2, h⟩)
  obtain rfl : c = d := e1.symm.trans e2
  refine ⟨hS.isOpen.union hT.isOpen, ⟨x, Or.inl hx.1⟩,
    (hS.interval.isPreconnected.union x hx.1 hx.2 hT.interval.isPreconnected).ordConnected, c, hc,
    (h1.union h2).subset ?_⟩
  rintro y ⟨hy | hy, h⟩
  exacts [Or.inl ⟨hy, h⟩, Or.inr ⟨hy, h⟩]

/-- The union of all flat intervals that contain the point `x`. -/
def hull (f : ℝ → ℝ) (x : ℝ) : Set ℝ := ⋃₀ {S | IsFlat f S ∧ x ∈ S}

theorem isFlat_hull (hZ : Pieces f Z) (hS : IsFlat f S) (hx : x ∈ S) : IsFlat f (hull f x) := by
  obtain ⟨c, hc, h1⟩ := hS.const
  refine ⟨isOpen_sUnion fun T (hT : IsFlat f T ∧ x ∈ T) => hT.1.isOpen, ⟨x, S, ⟨hS, hx⟩, hx⟩,
    (isPreconnected_sUnion x _ (fun T (hT : IsFlat f T ∧ x ∈ T) => hT.2)
      fun T (hT : IsFlat f T ∧ x ∈ T) => hT.1.interval.isPreconnected).ordConnected,
    c, hc, Z.finite_toSet.subset ?_⟩
  rintro y ⟨⟨T, ⟨hT, hxT⟩, hyT⟩, hy⟩
  by_contra hyZ
  have hU := hS.union hT ⟨x, hx, hxT⟩
  obtain ⟨d, hd, h2⟩ := hU.const
  have hinf : S.Infinite := infinite_of_mem_nhds x (hS.isOpen.mem_nhds hx)
  obtain ⟨u, hu, hu'⟩ := (hinf.sdiff (h1.union h2)).nonempty
  have e1 : f u = c := by_contra fun h => hu' (Or.inl ⟨hu, h⟩)
  have e2 : f u = d := by_contra fun h => hu' (Or.inr ⟨Or.inl hu, h⟩)
  obtain rfl : c = d := e1.symm.trans e2
  exact hy (flat_exception hZ hU.isOpen hc h2 y (Or.inr hyT) hyZ)

theorem subset_hull (hS : IsFlat f S) (hx : x ∈ S) : S ⊆ hull f x := fun _ hy =>
  ⟨S, ⟨hS, hx⟩, hy⟩

/-- Two flat intervals in the same gap of `Z` have the same hull. -/
theorem mem_hull_of_gap (hZ : Pieces f Z) (hS : IsFlat f S) (hx : x ∈ S) (hxZ : x ∉ Z)
    (hyZ : y ∉ Z) (hxy : x ≤ y) (h : ∀ z ∈ Z, z ∉ Ioo x y) : y ∈ hull f x := by
  obtain ⟨c, hc, h1⟩ := hS.const
  obtain ⟨a, a', ha, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hxZ)
  obtain ⟨b', b, hb, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hyZ)
  have hab : ∀ z ∈ Z, z ∉ Ioo a b := fun z hz hz' => by
    rcases lt_or_ge z a' with p | p
    · exact h2 ⟨hz'.1, p⟩ hz
    rcases lt_or_ge b' z with q | q
    · exact h3 ⟨q, hz'.2⟩ hz
    · exact h z hz ⟨ha.2.trans_le p, q.trans_lt hb.1⟩
  have hxI : x ∈ Ioo a b := ⟨ha.1, hxy.trans_lt hb.2⟩
  have h4 := piece_const hZ hab hS.isOpen hc h1 hx hxI
  exact ⟨Ioo a b, ⟨isFlat_Ioo (hxI.1.trans hxI.2) hc h4, hxI⟩, ha.1.trans_le hxy, hb.2⟩

theorem hull_eq (hZ : Pieces f Z) (hS : IsFlat f S) (hx : x ∈ S) (hy : y ∈ hull f x) :
    hull f y = hull f x := by
  have h1 := isFlat_hull hZ hS hx
  have h2 := isFlat_hull hZ h1 hy
  have hxx : x ∈ hull f x := subset_hull hS hx hx
  exact (subset_hull h2 (subset_hull h1 hy hxx)).antisymm (subset_hull h1 hy)

/-- **Every density in the class has a finite list of its maximal flat intervals.** -/
theorem exists_flats (hf : Shape f) : ∃ (K : ℕ) (J : Fin K → Set ℝ), Flats f J := by
  obtain ⟨Z, hZ⟩ := hf.pieces
  replace hZ : Pieces f Z := hZ
  set M : Set (Set ℝ) := {T | ∃ x S, IsFlat f S ∧ x ∈ S ∧ x ∉ Z ∧ T = hull f x} with hM
  have meets : ∀ S, IsFlat f S → ∃ x ∈ S, x ∉ Z := fun S hS => by
    obtain ⟨x, hx⟩ := hS.nonempty
    obtain ⟨y, hy, hy'⟩ :=
      ((infinite_of_mem_nhds x (hS.isOpen.mem_nhds hx)).sdiff Z.finite_toSet).nonempty
    exact ⟨y, hy, hy'⟩
  have hfin : M.Finite := by
    choose! p S hS hpS hpZ hp using fun T (hT : T ∈ M) => hT
    refine Set.Finite.of_finite_image (f := fun T => Z.filter (· < p T))
      ((Z.powerset.finite_toSet).subset ?_) ?_
    · rintro _ ⟨T, _, rfl⟩
      exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
    · have key : ∀ T ∈ M, ∀ T' ∈ M, p T ≤ p T' →
          Z.filter (· < p T) = Z.filter (· < p T') → T = T' := by
        intro T hT T' hT' hle h
        have hgap : ∀ z ∈ Z, z ∉ Ioo (p T) (p T') := fun z hz hz' => by
          have : z ∈ Z.filter (· < p T) := h ▸ Finset.mem_filter.2 ⟨hz, hz'.2⟩
          exact lt_asymm hz'.1 (Finset.mem_filter.1 this).2
        have := mem_hull_of_gap hZ (hS T hT) (hpS T hT) (hpZ T hT) (hpZ T' hT') hle hgap
        rw [hp T hT, hp T' hT']
        exact (hull_eq hZ (hS T hT) (hpS T hT) this).symm
      intro T hT T' hT' h
      rcases le_total (p T) (p T') with hle | hle
      · exact key T hT T' hT' hle h
      · exact (key T' hT' T hT hle h.symm).symm
  have := hfin.fintype
  let e := Fintype.equivFin M
  refine ⟨Fintype.card M, fun k => (e.symm k : Set ℝ), fun k => ?_, fun S hS => ?_⟩
  · obtain ⟨x, S, hS, hx, _, h⟩ := (e.symm k).2
    simp only [h]
    exact isFlat_hull hZ hS hx
  · obtain ⟨x, hx, hxZ⟩ := meets S hS
    refine ⟨e ⟨hull f x, x, S, hS, hx, hxZ, rfl⟩, by simpa using subset_hull hS hx, fun k hk => ?_⟩
    rw [← Equiv.symm_apply_eq]
    apply Subtype.ext
    obtain ⟨y, S', hS', hy, _, h⟩ := (e.symm k).2
    have hxy : x ∈ hull f y := h ▸ hk hx
    simp only [h]
    exact (hull_eq hZ hS' hy hxy).symm

end TameBins
