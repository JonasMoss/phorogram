module

public import TameBins.RestGaps
public import TameBins.RestInside

/-!
# Arms, windows and flat intervals

The special points are cut by `Z`, and each curved gap `g` is cut at two points `c g < d g` into an
arm, a window and an arm (`Cuts`). With the closures of the flat intervals these are the pieces, with
the index set `Ix`. The windows are disjoint (`Cuts.disjoint`) and carry all of the probability of
`f' ≠ 0` except for that of the arms (`Cuts.mass`). The pieces have at most end points in common
(`Cuts.apart`), and almost surely each occupied bin without a cut inside lies in a piece
(`Cuts.cover`). So the number of bins is the sum of the numbers in the pieces, up to a constant
(`Cuts.count`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Rest
open Exhaust (seg)
open FreeCuts (Knot below upto)
open _root_.TameBins.Normal

variable {f : ℝ → ℝ} {Z : Finset ℝ} {K : ℕ} {J : Fin K → Set ℝ} {c d : EReal × EReal → ℝ}
  {D : Set ℝ} {n : ℕ} {s : List Knot}

/-- The curved gaps. -/
def curvedGaps (f : ℝ → ℝ) (Z : Finset ℝ) : Finset (EReal × EReal) := by
  classical
  exact (gaps Z).filter fun g => CurvedOn f g.1 g.2

theorem mem_curved {g : EReal × EReal} :
    g ∈ curvedGaps f Z ↔ g ∈ gaps Z ∧ CurvedOn f g.1 g.2 := by simp [curvedGaps]

/-- The index set of the pieces: three for each curved gap, and the flat intervals. -/
abbrev Ix (f : ℝ → ℝ) (Z : Finset ℝ) (K : ℕ) : Type := (curvedGaps f Z × Fin 3) ⊕ Fin K

/-- A closed interval with ends that may be infinite. -/
def cl (a b : EReal) : Set ℝ := {x | a ≤ x ∧ (x : EReal) ≤ b}

/-- The lower ends of the pieces. -/
def lo (J : Fin K → Set ℝ) (c d : EReal × EReal → ℝ) : Ix f Z K → EReal
  | .inl (g, 0) => g.1.1
  | .inl (g, 1) => c g
  | .inl (g, 2) => d g
  | .inr k => (sInf (J k) : ℝ)

/-- The upper ends of the pieces. -/
def hi (J : Fin K → Set ℝ) (c d : EReal × EReal → ℝ) : Ix f Z K → EReal
  | .inl (g, 0) => c g
  | .inl (g, 1) => d g
  | .inl (g, 2) => g.1.2
  | .inr k => (sSup (J k) : ℝ)

/-- What is used of the special points and of the cuts. -/
structure Cuts (f : ℝ → ℝ) {K : ℕ} (J : Fin K → Set ℝ) (Z : Finset ℝ) (c d : EReal × EReal → ℝ) :
    Prop where
  density : Density f
  flats : Flats f J
  kind : ∀ g ∈ gaps Z, (∀ x ∈ seg g.1 g.2, f x = 0) ∨
    (∃ c, 0 < c ∧ ∀ x ∈ seg g.1 g.2, f x = c) ∨ CurvedOn f g.1 g.2
  ends : ∀ k, sInf (J k) ∈ Z ∧ sSup (J k) ∈ Z
  cut : ∀ g ∈ curvedGaps f Z, c g ∈ seg g.1 g.2 ∧ d g ∈ seg g.1 g.2 ∧ c g < d g

theorem Cuts.window (h : Cuts f J Z c d) {g : EReal × EReal} (hg : g ∈ curvedGaps f Z) :
    IsWindow f (c g) (d g) :=
  (mem_curved.1 hg).2.window (h.cut g hg).1 (h.cut g hg).2.1 (h.cut g hg).2.2

theorem Cuts.disjoint (h : Cuts f J Z c d) {g g' : EReal × EReal} (hg : g ∈ curvedGaps f Z)
    (hg' : g' ∈ curvedGaps f Z) (hne : g ≠ g') : Disjoint (Ico (c g) (d g)) (Ico (c g') (d g')) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases gaps_apart (mem_curved.1 hg).1 (mem_curved.1 hg').1 hne with h1 | h1
  · have := EReal.coe_lt_coe_iff.1 (((h.cut g hg).2.1.2.trans_le h1).trans (h.cut g' hg').1.1)
    linarith [hx.2, hx'.1]
  · have := EReal.coe_lt_coe_iff.1 (((h.cut g' hg').2.1.2.trans_le h1).trans (h.cut g hg).1.1)
    linarith [hx'.2, hx.1]

/-- The gap of a point that is not special. -/
theorem exists_gap_point {x : ℝ} (hx : x ∉ Z) : ∃ g ∈ gaps Z, x ∈ seg g.1 g.2 := by
  have h1 : (Z : Set ℝ)ᶜ ∈ 𝓝 x := Z.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hx)
  obtain ⟨ρ, hρ, h2⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨g, hg, h3, h4⟩ := exists_gap (Z := Z) (show x - ρ / 2 < x + ρ / 2 by linarith)
    fun z hz hz' => by
      have : z ∈ Metric.ball x ρ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz'.1, hz'.2]
      exact h2 this (by simpa using hz)
  exact ⟨g, hg, h3.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)),
    (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le h4⟩

/-- **The windows carry almost all of the probability** of `f' ≠ 0`. -/
theorem Cuts.mass (h : Cuts f J Z c d) {η : ℝ} (h1 : ∀ g ∈ curvedGaps f Z,
      (law f).real (cl g.1 (c g)) ≤ η ∧ (law f).real (cl (d g) g.2) ≤ η) :
    slopeMass f - (curvedGaps f Z).card * (2 * η) ≤
      ∑ g ∈ curvedGaps f Z, (law f).real (Ico (c g) (d g)) := by
  have := h.density.prob
  have := law_noAtoms f
  have hsub : {x | deriv f x ≠ 0} ⊆ (Z : Set ℝ) ∪ ⋃ g ∈ curvedGaps f Z,
      ((cl g.1 (c g) ∪ cl (d g) g.2) ∪ Ico (c g) (d g)) := by
    intro x hx
    by_cases hZ : x ∈ Z
    · exact .inl hZ
    obtain ⟨g, hg, hxg⟩ := exists_gap_point hZ
    have flat (c : ℝ) (hc : ∀ x ∈ seg g.1 g.2, f x = c) : False := by
      refine hx ?_
      have : f =ᶠ[𝓝 x] fun _ => c := by
        filter_upwards [(Exhaust.isOpen_seg g.1 g.2).mem_nhds hxg] with y hy using hc y hy
      rw [this.deriv_eq, deriv_const]
    rcases h.kind g hg with h2 | ⟨c, -, h2⟩ | h2
    · exact (flat 0 h2).elim
    · exact (flat c h2).elim
    · refine .inr (mem_iUnion₂.2 ⟨g, mem_curved.2 ⟨hg, h2⟩, ?_⟩)
      rcases lt_or_ge x (c g) with h3 | h3
      · exact .inl (.inl ⟨hxg.1.le, EReal.coe_le_coe_iff.2 h3.le⟩)
      rcases lt_or_ge x (d g) with h4 | h4
      · exact .inr ⟨h3, h4⟩
      · exact .inl (.inr ⟨EReal.coe_le_coe_iff.2 h4, hxg.2.le⟩)
  have h2 : (law f).real (Z : Set ℝ) = 0 := by
    rw [measureReal_def, Z.finite_toSet.measure_zero]; rfl
  have h3 : slopeMass f ≤ (law f).real (Z : Set ℝ) + ∑ g ∈ curvedGaps f Z,
      ((η + η) + (law f).real (Ico (c g) (d g))) := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add_right ?_ _))
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
    exact (measureReal_union_le _ _).trans (add_le_add_left
      ((measureReal_union_le _ _).trans (add_le_add (h1 g hg).1 (h1 g hg).2)) _)
  rw [h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h3
  linarith

/-! ## The pieces are apart -/

theorem Cuts.bounds (h : Cuts f J Z c d) (g : curvedGaps f Z) (j : Fin 3) :
    g.1.1 ≤ lo (f := f) (Z := Z) J c d (.inl (g, j)) ∧
      hi (f := f) (Z := Z) J c d (.inl (g, j)) ≤ g.1.2 := by
  have h1 := h.cut g.1 g.2
  fin_cases j
  · exact ⟨le_rfl, h1.1.2.le⟩
  · exact ⟨h1.1.1.le, h1.2.1.2.le⟩
  · exact ⟨h1.2.1.1.le, le_rfl⟩

theorem Cuts.gap_flat (h : Cuts f J Z c d) {g : EReal × EReal} (hg : g ∈ curvedGaps f Z) (k : Fin K) :
    g.2 ≤ (sInf (J k) : ℝ) ∨ ((sSup (J k) : ℝ) : EReal) ≤ g.1 := by
  have m {z : ℝ} (hz : z ∈ Z) : (z : EReal) ∈ points Z := mem_points.2 (.inr (.inr ⟨z, hz, rfl⟩))
  have h0 := h.cut g hg
  rcases not_between (mem_curved.1 hg).1 (m (h.ends k).1) with h1 | h1
  · rcases not_between (mem_curved.1 hg).1 (m (h.ends k).2) with h2 | h2
    · exact .inr h2
    · refine (disjoint_left.1 ((h.window hg).disjoint_flat h.density (h.flats.flat k))
        (left_mem_Ico.2 h0.2.2) ⟨?_, ?_⟩).elim
      · exact EReal.coe_le_coe_iff.1 (h1.trans h0.1.1.le)
      · exact EReal.coe_lt_coe_iff.1 (h0.1.2.trans_le h2)
  · exact .inl h1

theorem Cuts.apart (h : Cuts f J Z c d) (i j : Ix f Z K) (hij : i ≠ j) :
    hi J c d i ≤ lo J c d j ∨ hi J c d j ≤ lo J c d i := by
  rcases i with ⟨g, i⟩ | k <;> rcases j with ⟨g', j⟩ | k'
  · by_cases e : g = g'
    · subst e
      have h1 := h.cut g.1 g.2
      have h2 : ((c g.1 : ℝ) : EReal) ≤ d g.1 := EReal.coe_le_coe_iff.2 h1.2.2.le
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact .inl le_rfl
        | exact .inr le_rfl
        | exact .inl h2
        | exact .inr h2
    · rcases gaps_apart (mem_curved.1 g.2).1 (mem_curved.1 g'.2).1 (fun k => e (Subtype.ext k))
        with h1 | h1
      · exact .inl ((h.bounds g i).2.trans (h1.trans (h.bounds g' j).1))
      · exact .inr ((h.bounds g' j).2.trans (h1.trans (h.bounds g i).1))
  · rcases h.gap_flat g.2 k' with h1 | h1
    · exact .inl ((h.bounds g i).2.trans h1)
    · exact .inr (h1.trans (h.bounds g i).1)
  · rcases h.gap_flat g'.2 k with h1 | h1
    · exact .inr ((h.bounds g' j).2.trans h1)
    · exact .inl (h1.trans (h.bounds g' j).1)
  · have h1 := flats_disjoint h.flats (show k ≠ k' from fun e => hij (by rw [e]))
    obtain ⟨-, -, l1, e1, -⟩ := (h.flats.flat k).shape h.density
    obtain ⟨-, -, l2, e2, -⟩ := (h.flats.flat k').shape h.density
    replace h1 : Disjoint (J k) (J k') := h1
    rw [e1, e2, Ioo_disjoint_Ioo] at h1
    simp only [lo, hi, EReal.coe_le_coe_iff]
    rcases le_or_gt (sSup (J k)) (sInf (J k')) with h2 | h2
    · exact .inl h2
    rcases le_or_gt (sSup (J k')) (sInf (J k)) with h3 | h3
    · exact .inr h3
    · exact absurd h1 (not_le.2 (max_lt (lt_min l1 h3) (lt_min h2 l2)))

/-! ## All bins -/

/-- All cuts. -/
def allCuts (f : ℝ → ℝ) (Z : Finset ℝ) (c d : EReal × EReal → ℝ) : Finset ℝ := by
  classical
  exact Z ∪ ((curvedGaps f Z).image c ∪ (curvedGaps f Z).image d)

/-- Each occupied bin without a cut inside lies in a piece. -/
theorem Cuts.cover (h : Cuts f J Z c d) {X : Fin n → ℝ} (hX : ∀ i, f (X i) ≠ 0 ∧ X i ∉ Z)
    (hs : ∀ z ∈ s, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) (p : Knot) (hp : p ∈ s) (q : Knot)
    (hq : q ∈ s) (hpq : p.1 < q.1) (h2 : p.2 < q.2) (h3 : ∀ z ∈ allCuts f Z c d, z ∉ Ioo p.1 q.1) :
    ∃ i : Ix f Z K, p.1 ∈ cl (lo J c d i) (hi J c d i) ∧ q.1 ∈ cl (lo J c d i) (hi J c d i) := by
  classical
  have h4 : ∀ z ∈ Z, z ∉ Ioo p.1 q.1 := fun z hz => h3 z (Finset.mem_union_left _ hz)
  obtain ⟨g, hg, g1, g2⟩ := exists_gap hpq h4
  have hin : ∀ x ∈ Ioo p.1 q.1, x ∈ seg g.1 g.2 := fun x hx =>
    ⟨g1.trans_lt (EReal.coe_lt_coe_iff.2 hx.1), (EReal.coe_lt_coe_iff.2 hx.2).trans_le g2⟩
  have hpq' : (p.1 : EReal) ≤ q.1 := EReal.coe_le_coe_iff.2 hpq.le
  rcases h.kind g hg with k | ⟨b, hb, k⟩ | k
  · obtain ⟨i, hi⟩ := exists_obs (hs p hp) (hs q hq) h2
    obtain ⟨g', hg', hx⟩ := exists_gap_point (hX i).2
    have l1 := g1.trans (EReal.coe_le_coe_iff.2 hi.1)
    have l2 := (EReal.coe_le_coe_iff.2 hi.2).trans g2
    have e : g = g' := by
      by_contra e
      rcases gaps_apart hg hg' e with h5 | h5
      · exact (hx.1.trans_le (l2.trans h5)).false
      · exact (hx.2.trans_le (h5.trans l1)).false
    exact ((hX i).1 (k _ (e ▸ hx))).elim
  · have hF : IsFlat f (Ioo p.1 q.1) := ⟨isOpen_Ioo, nonempty_Ioo.2 hpq, ordConnected_Ioo, b, hb,
      finite_empty.subset fun x hx => hx.2 (k x (hin x hx.1))⟩
    obtain ⟨j, hj, -⟩ := h.flats.all _ hF
    obtain ⟨-, -, l1, e1, -⟩ := (h.flats.flat j).shape h.density
    rw [e1] at hj
    have h5 := (Ioo_subset_Ioo_iff hpq).1 hj
    refine ⟨.inr j, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [lo, hi, EReal.coe_le_coe_iff] <;>
      linarith [h5.1, h5.2]
  · have hg' := mem_curved.2 ⟨hg, k⟩
    have hc : c g ∉ Ioo p.1 q.1 := h3 _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg')))
    have hd : d g ∉ Ioo p.1 q.1 := h3 _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg')))
    rcases le_or_gt (c g) p.1 with h5 | h5
    · rcases le_or_gt (d g) p.1 with h6 | h6
      · exact ⟨.inl (⟨g, hg'⟩, 2), ⟨EReal.coe_le_coe_iff.2 h6, hpq'.trans g2⟩,
          EReal.coe_le_coe_iff.2 (h6.trans hpq.le), g2⟩
      · have h7 : q.1 ≤ d g := not_lt.1 fun h7 => hd ⟨h6, h7⟩
        exact ⟨.inl (⟨g, hg'⟩, 1), ⟨EReal.coe_le_coe_iff.2 h5, EReal.coe_le_coe_iff.2 h6.le⟩,
          EReal.coe_le_coe_iff.2 (h5.trans hpq.le), EReal.coe_le_coe_iff.2 h7⟩
    · have h7 : q.1 ≤ c g := not_lt.1 fun h7 => hc ⟨h5, h7⟩
      exact ⟨.inl (⟨g, hg'⟩, 0), ⟨g1, EReal.coe_le_coe_iff.2 h5.le⟩, g1.trans hpq',
        EReal.coe_le_coe_iff.2 h7⟩

/-- **The number of bins is the sum over the pieces**, up to a constant. -/
theorem Cuts.count (h : Cuts f J Z c d) {X : Fin n → ℝ} (hX : ∀ i, f (X i) ≠ 0 ∧ X i ∉ Z)
    (hs : Gap.IsCore D X s) : |((Gap.cells n s).length : ℝ) -
      ∑ i : Ix f Z K, (inside (cl (lo J c d i) (hi J c d i)) s : ℝ)| ≤ (allCuts f Z c d).card + 2 := by
  have hc : Steps s ∧ ∀ z ∈ s, below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1 := by
    cases s with
    | nil => exact hs.elim
    | cons p s => exact ⟨hs.1.chain, hs.1.count⟩
  have h1 := inside_le_sum (I := fun i : Ix f Z K => cl (lo J c d i) (hi J c d i))
    (allCuts f Z c d) s hc.1 (h.cover hX hc.2)
  have h2 := sum_inside_le (I := fun i : Ix f Z K => cl (lo J c d i) (hi J c d i))
    (fun i j hij x hx y hy => by
      rcases h.apart i j hij with h3 | h3
      · have e1 := le_antisymm hx.1.2 (h3.trans hx.2.1)
        have e2 := le_antisymm hy.1.2 (h3.trans hy.2.1)
        exact EReal.coe_eq_coe_iff.1 (e1.trans e2.symm)
      · have e1 := le_antisymm hx.2.2 (h3.trans hx.1.1)
        have e2 := le_antisymm hy.2.2 (h3.trans hy.1.1)
        exact EReal.coe_eq_coe_iff.1 (e1.trans e2.symm)) s hc.1
  have h4 := cells_length n s
  have h5 := Finset.card_filter_le (allCuts f Z c d) fun z => ∀ p ∈ s.head?, p.1 < z
  have h6 : (Gap.cells n s).length ≤ ∑ i : Ix f Z K, inside (cl (lo J c d i) (hi J c d i)) s +
      ((allCuts f Z c d).card + 2) := by omega
  have h7 := h2.trans h4.1
  rw [abs_le]
  have h6' : ((Gap.cells n s).length : ℝ) ≤ ∑ i : Ix f Z K,
      (inside (cl (lo J c d i) (hi J c d i)) s : ℝ) + ((allCuts f Z c d).card + 2) := by
    exact_mod_cast h6
  have h7' : ∑ i : Ix f Z K, (inside (cl (lo J c d i) (hi J c d i)) s : ℝ) ≤
      (Gap.cells n s).length := by exact_mod_cast h7
  have h8 : (0 : ℝ) ≤ (allCuts f Z c d).card := Nat.cast_nonneg _
  constructor <;> linarith

end TameBins.Rest
