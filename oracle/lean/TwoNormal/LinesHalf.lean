module

public import TwoNormal.Interface
public import TwoNormal.LinesNear
import Mathlib.Tactic

/-!
# The lines in the two halves, for one sample

`Gate f α β a b c`: the density has the mean `c` between any two places of `[α,β]` that are not in
the hole `(a,b)`. If a best core has a knot in `[a,b]`, then `structure_even` applies to `[α,a]` and
to `[b,β]`. If it has none, then it is also a best core for the domain without the hole, and
`structure_even` applies to `[α,β]` (`lines_det`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Lines
open TameBins TameBins.FlatPiece
open FreeCuts (Knot below upto)
open Gap (IsCore IsBest knots)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D D' : Set ℝ} {s : List Knot}
  {α β α' β' a b c e E : ℝ}

/-! ## Smaller domains -/

theorem core_mono (hD : D' ⊆ D) (h1 : BddBelow D) (h2 : BddAbove D) (h : IsCore D' X s) :
    IsCore D X s := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := core_iff.1 h
  exact core_iff.2 ⟨g0, g1, fun z hz => ⟨hD (g2 z hz).1, (g2 z hz).2⟩,
    fun p hp => .inl ((g3 p hp).resolve_right (not_not.2 (h1.mono hD))),
    fun p hp => .inl ((g4 p hp).resolve_right (not_not.2 (h2.mono hD)))⟩

/-- A best core with all knots in a smaller domain is best there. -/
theorem best_mono (hD : D' ⊆ D) (h1 : BddBelow D) (h2 : BddAbove D) (h : IsBest f D X s)
    (hs : ∀ z ∈ s, z.1 ∈ D') : IsBest f D' X s := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := core_iff.1 h.1
  refine ⟨core_iff.2 ⟨g0, g1, fun z hz => ⟨hs z hz, (g2 z hz).2⟩,
    fun p hp => .inl ((g3 p hp).resolve_right (not_not.2 h1)),
    fun p hp => .inl ((g4 p hp).resolve_right (not_not.2 h2))⟩, fun s' hs' =>
      h.2 s' (core_mono hD h1 h2 hs')⟩

/-! ## The conclusion for a part of the interval -/

/-- A line that is close to `lam` at both ends is close between them. -/
theorem line_lam {r d t : ℝ} (hlt : α < β) (h1 : |r + d * α - lam X α β α| ≤ e)
    (h2 : |r + d * β - lam X α β β| ≤ e) (ht : t ∈ Icc α β) : |r + d * t - lam X α β t| ≤ e :=
  lam_between (p := (α, 0)) (q := (β, 0)) (d := d) h1 h2 hlt ht (by simp only; ring)
    (by simp only; ring)

/-- From `structure_even` to `Follows`, on a part of the interval. -/
theorem follows_of (hlt : α < β) (hE : 4 * e ≤ E) (h1 : α ≤ α') (h3 : α' ≤ β') (h2 : β' ≤ β)
    (H : ((counts (Icc α β) s).card ≤ 1 ∨ ∃ r d : ℝ, |r + d * α - lam X α β α| ≤ 4 * e ∧
      |r + d * β - lam X α β β| ≤ 4 * e ∧ ∀ w ∈ s, w.1 ∈ Icc α β → (w.2 : ℝ) = r + d * w.1) ∧
    ∃ t₁ t₂ : ℝ, ∀ a' b', α ≤ a' → a' < b' → b' ≤ β → t₁ ∉ Ioo a' b' → t₂ ∉ Ioo a' b' →
      ∃ r d : ℝ, |r + d * a' - lam X α β a'| ≤ 4 * e ∧ |r + d * b' - lam X α β b'| ≤ 4 * e ∧
        (0 < d → ∀ z : Knot, a' < z.1 → z.1 ≤ b' → (z.2 : ℝ) = r + d * z.1 → 0 < z.2 → z.2 < n →
          On s z)) : Follows n α' β' E (lam X α β) s := by
  have hI : Icc α' β' ⊆ Icc α β := Icc_subset_Icc h1 h2
  refine ⟨H.1.imp (fun h => (Finset.card_le_card fun k hk => ?_).trans h) ?_, ?_⟩
  · obtain ⟨z, hz, hz', e⟩ := mem_counts.1 hk
    exact mem_counts.2 ⟨z, hz, hI hz', e⟩
  · rintro ⟨r, d, g1, g2, g3⟩
    exact ⟨r, d, (line_lam hlt g1 g2 (hI ⟨le_rfl, h3⟩)).trans hE,
      (line_lam hlt g1 g2 (hI ⟨h3, le_rfl⟩)).trans hE, fun w hw hw' => g3 w hw (hI hw')⟩
  · obtain ⟨t₁, t₂, H⟩ := H.2
    refine ⟨t₁, t₂, fun a b g1 g2 g3 g4 g5 => ?_⟩
    obtain ⟨r, d, k1, k2, k3⟩ := H a b (h1.trans g1) g2 (g3.trans h2) g4 g5
    exact ⟨r, d, k1.trans hE, k2.trans hE, k3⟩

/-! ## The two cases -/

/-- The density has the mean `c` between any two places of `[α,β]` that are not in `(a,b)`. -/
structure Gate (f : ℝ → ℝ) (α β a b c : ℝ) : Prop where
  lt₁ : α < a
  lt₂ : a < b
  lt₃ : b < β
  sub : Icc α β ⊆ Icc 0 1
  mean : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, x ∉ Ioo a b → y ∉ Ioo a b → x < y →
    ∫ t in x..y, f t = c * (y - x)

/-- [0,1] without the hole. -/
def holed (a b : ℝ) : Set ℝ := Icc 0 1 \ Ioo a b

theorem holed_sub : holed a b ⊆ Icc 0 1 := sdiff_subset

/-- **The lines.** `e` bounds the deviations: at `α` and `β` for all best cores for both domains, at
`a` and `b` for the best cores with a knot in `[a,b]`. -/
theorem lines_det (hf : Integrable f) (hn : 0 < n) (hG : Gate f α β a b c)
    (hX : ∀ i, X i ≠ α ∧ X i ≠ a ∧ X i ≠ b ∧ X i ≠ β) (h : IsBest f (Icc 0 1) X s) (hE : 4 * e ≤ E)
    (h1 : ∀ D' : Set ℝ, D' = Icc 0 1 ∨ D' = holed a b → ∀ s', IsBest f D' X s' → Padded D' s' →
      Small f X s' α e ∧ Small f X s' β e)
    (h2 : ∀ s', IsBest f (Icc 0 1) X s' → (∃ z ∈ s', z.1 ∈ Icc a b) →
      Small f X s' a e ∧ Small f X s' b e) :
    ((∃ z ∈ s, z.1 ∈ Icc a b) → Follows n α a E (lam X α a) s ∧ Follows n b β E (lam X b β) s) ∧
    (¬ (∃ z ∈ s, z.1 ∈ Icc a b) →
      Follows n α a E (lam X α β) s ∧ Follows n b β E (lam X α β) s) := by
  obtain ⟨l1, l2, l3, hsub, hm⟩ := hG
  have uα := upto_eq fun i => (hX i).1
  have ua := upto_eq fun i => (hX i).2.1
  have ub := upto_eq fun i => (hX i).2.2.1
  have uβ := upto_eq fun i => (hX i).2.2.2
  constructor
  · rintro ⟨z, hz, hzI⟩
    have S1 : Even f n (Icc 0 1) X α a c := ⟨l1, fun x _ y _ g1 g2 g3 =>
      hm x ⟨g1, by linarith⟩ y ⟨by linarith, by linarith⟩ (fun k => by linarith [k.1])
        (fun k => by linarith [k.1]) g2, uα, ua, hsub ⟨le_rfl, by linarith⟩,
        hsub ⟨l1.le, by linarith⟩⟩
    have S2 : Even f n (Icc 0 1) X b β c := ⟨l3, fun x _ y _ g1 g2 g3 =>
      hm x ⟨by linarith, by linarith⟩ y ⟨by linarith, g3⟩ (fun k => by linarith [k.2])
        (fun k => by linarith [k.2]) g2, ub, uβ, hsub ⟨by linarith, l3.le⟩,
        hsub ⟨by linarith, le_rfl⟩⟩
    constructor
    · refine follows_of l1 hE le_rfl l1.le le_rfl (structure_even hf hn isClosed_Icc S1 h
        fun s' hs' hP hk => ⟨(h1 _ (.inl rfl) s' hs' hP).1, (h2 s' hs' ?_).1⟩)
      by_cases hza : z.1 ∈ Icc α a
      · obtain ⟨y, hy, g1, g2⟩ := hk.high z hz hza
        exact ⟨y, hy, hzI.1.trans g1, g2.trans l2.le⟩
      · exact ⟨z, hk.out z hz hza, hzI⟩
    · refine follows_of l3 hE le_rfl l3.le le_rfl (structure_even hf hn isClosed_Icc S2 h
        fun s' hs' hP hk => ⟨(h2 s' hs' ?_).2, (h1 _ (.inl rfl) s' hs' hP).2⟩)
      by_cases hza : z.1 ∈ Icc b β
      · obtain ⟨y, hy, g1, g2⟩ := hk.low z hz hza
        exact ⟨y, hy, l2.le.trans g1, g2.trans hzI.2⟩
      · exact ⟨z, hk.out z hz hza, hzI⟩
  · intro hno
    have S1 : Even f n (holed a b) X α β c := ⟨by linarith, fun x hx y hy g1 g2 g3 =>
      hm x ⟨g1, by linarith⟩ y ⟨by linarith, g3⟩ hx.2 hy.2 g2, uα, uβ,
      ⟨hsub ⟨le_rfl, by linarith⟩, fun k => by linarith [k.1]⟩,
      ⟨hsub ⟨by linarith, le_rfl⟩, fun k => by linarith [k.2]⟩⟩
    have hs : IsBest f (holed a b) X s := best_mono holed_sub bddBelow_Icc bddAbove_Icc h
      fun z hz => ⟨((core_iff.1 h.1).2.2.1 z hz).1, fun hI => hno ⟨z, hz, Ioo_subset_Icc_self hI⟩⟩
    have H := structure_even hf hn (isClosed_Icc.sdiff isOpen_Ioo) S1 hs
      fun s' hs' hP _ => h1 _ (.inr rfl) s' hs' hP
    exact ⟨follows_of (by linarith) hE le_rfl l1.le (by linarith) H,
      follows_of (by linarith) hE (by linarith) l3.le le_rfl H⟩

end TwoNormal.Lines
