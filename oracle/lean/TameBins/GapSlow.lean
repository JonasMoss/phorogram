module

public import TameBins.GapZoneMain
public import TameBins.EdgeDenseSite
public import TameBins.EdgeSparseCost
import Mathlib.Tactic

/-!
# No long bins in a critical arm, without a logarithm

On an arm `I` in the coordinate `t` the density is `Slow`, so it falls on the whole arm. For a bin
between two knots of the arm the events of `Long.tame` are enough, and their probability has no
logarithm. So we look at the best histograms with knots of the arm on both sides of the zone
(`Sided`). To the right of the zone we may also have the end of an unbounded domain. These best
histograms have no long bins in the zone (`noLong_sided`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Agree
open Gap hiding inside Rest
open FreeCuts (Knot below upto loss binLoss)
open Zone (IsZone unit units)
open Edge (Slow mass price total)
open Edge.Dense (off)
open OracleCount (draw)

variable {f : ℝ → ℝ} {n : ℕ} {D I : Set ℝ} {X : Fin n → ℝ} {t : List Knot} {φ s a b α β : ℝ}

/-- The list `t` has knots of the arm `I` on both sides of `[a,b]`, or `I` and `D` go to infinity. -/
structure Sided (I D : Set ℝ) (a b : ℝ) (X : Fin n → ℝ) (t : List Knot) : Prop where
  ne : ∀ i, X i ≠ 0
  left : ∃ y ∈ t, y.1 ∈ I ∧ y.1 ≤ a
  right : (∃ q ∈ t, q.1 ∈ I ∧ b ≤ q.1) ∨ Ici a ⊆ I ∧ ¬ BddAbove D

theorem binLoss_eq (hf : Density f) (hn : 0 < n) (p q : Knot) :
    binLoss f n p q = price (mass f n) p q / (n : ℝ) ^ 2 := by
  simpa [loss, total] using Edge.loss_eq hf.integrable hn [p, q]

/-- **A bin over the stretch is too long.** -/
theorem Sided.hits (h : Sided I D a b X t)
    (hw : Long.Tame f n (off I) α β (3 / 4) (draw n X)) (hm : Long.MonoStretch f (off I) α β φ s)
    (hf : Density f) (hn : 0 < n) (hS : Slow f I) (hID : I ⊆ D) (h1 : a ≤ α) (h2 : β ≤ b)
    (ht : IsBest f D X t) : Long.Hits α β t := by
  by_contra hN
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  obtain ⟨c1, c2⟩ := Long.mid_mem hm.lt
  have hα := hm.sub (left_mem_Icc.2 hm.lt.le)
  obtain ⟨g1, g2, g3⟩ := Edge.Dense.mid_gain hw hm hf hn (Edge.Dense.anti hS) hS.nonneg
    hS.interval h.ne
  change (Long.mid α β, below X (Long.mid α β)) ∈ Gap.knots I X at g1
  change ∀ y ∈ Gap.knots I X, ∀ q ∈ Gap.knots I X, y.1 ≤ α → β ≤ q.1 →
    price (mass f n) y (Long.mid α β, below X (Long.mid α β)) +
      price (mass f n) (Long.mid α β, below X (Long.mid α β)) q < price (mass f n) y q at g2
  change ∀ y ∈ Gap.knots I X, y.1 ≤ α →
    price (mass f n) y (Long.mid α β, below X (Long.mid α β)) < 0 at g3
  set z : Knot := (Long.mid α β, below X (Long.mid α β)) with hz
  obtain ⟨t0, a1, a2, a3, a4, a5⟩ := isCore_iff.1 ht.1
  obtain ⟨u, v, rfl, hu, hv⟩ := Edge.split_at α t a1
  have hv' : ∀ q ∈ v, β ≤ q.1 := fun q hq => by
    by_contra! hc
    exact hN ⟨q, by simp [hq], hv q hq, hc⟩
  obtain ⟨y₀, hy₀, y1, y2⟩ := h.left
  have hy₀u : y₀ ∈ u := (List.mem_append.1 hy₀).resolve_right fun hc => by
    linarith [hv' y₀ hc, hm.lt]
  obtain ⟨u', y, rfl⟩ : ∃ u' y, u = u' ++ [y] :=
    ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_mem hy₀u)).symm⟩
  have pw := FreeCuts.Notch.chain_iff.1 a1
  have hyα : y.1 ≤ α := hu y (by simp)
  have hyI : y.1 ∈ I := by
    refine hS.interval.out y1 hα.1 ⟨?_, hyα⟩
    rcases List.mem_append.1 hy₀u with hc | hc
    · have := List.pairwise_append.1 (List.pairwise_append.1 pw).1
      exact (this.2.2 y₀ hc y (by simp)).1.le
    · rw [List.mem_singleton.1 hc]
  have hyk : y ∈ Gap.knots I X := ⟨hyI, a5 y (by simp)⟩
  have hyz : y.1 < z.1 := hyα.trans_lt c1
  have sy : y.1 < z.1 ∧ y.2 ≤ z.2 := ⟨hyz, hyk.2.2.trans (FreeCuts.upto_le_below X hyz)⟩
  cases v with
  | nil =>
    simp only [List.append_nil] at *
    have hD : ¬ BddAbove D := by
      rcases h.right with ⟨q, hq, -, h3⟩ | h
      · linarith [hu q hq, hm.lt]
      · exact h.2
    have hc : IsCore D X (u' ++ [y, z]) := by
      have k := List.isChain_append.1 a1
      refine isCore_iff.2 ⟨by simp, List.isChain_append.2 ⟨k.1, List.isChain_cons_cons.2
        ⟨sy, List.isChain_singleton _⟩, k.2.2⟩,
        fun p hp => a2 p (by cases u' <;> simpa using hp), fun _ _ => .inr hD,
        fun x hx => ?_, fun x hx => ?_⟩
      all_goals
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx a4 a5
        rcases hx with hx | rfl | rfl
      exacts [a4 x (.inl hx), a4 x (.inr rfl), hID g1.1, a5 x (.inl hx), a5 x (.inr rfl), g1.2]
    have h5 := ht.2 _ hc
    rw [FreeCuts.loss_append u' y [z]] at h5
    simp only [loss, add_zero] at h5
    rw [binLoss_eq hf hn] at h5
    have := div_neg_of_neg_of_pos (g3 y hyk hyα) hn2
    linarith
  | cons q v =>
    have hqβ : β ≤ q.1 := hv' q (by simp)
    have hαq : α ≤ q.1 := hm.lt.le.trans hqβ
    have hqI : q.1 ∈ I := by
      rcases h.right with ⟨r, hr, r1, r2⟩ | h
      · refine hS.interval.out hα.1 r1 ⟨hαq, ?_⟩
        rcases List.mem_append.1 hr with hc | hc
        · linarith [hu r hc, hm.lt]
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact le_rfl
          · exact ((List.pairwise_cons.1 (List.pairwise_append.1 pw).2.1).1 r hc).1.le
      · exact h.1 (h1.trans hαq)
    rw [List.append_assoc, List.singleton_append] at *
    have hqk : q ∈ Gap.knots I X := ⟨hqI, a5 q (by simp)⟩
    have hzq : z.1 < q.1 := c2.trans_le hqβ
    have hc : IsCore D X (u' ++ y :: z :: q :: v) := by
      refine isCore_iff.2 ⟨by simp, Long.steps_insert a1 a5 hyz hzq,
        fun p hp => a2 p (by cases u' <;> simpa using hp),
        fun p hp => a3 p (by simpa [List.getLast?_append, List.getLast?_cons] using hp),
        fun x hx => ?_, fun x hx => ?_⟩
      all_goals
        simp only [List.mem_append, List.mem_cons] at hx a4 a5
        rcases hx with hx | rfl | rfl | hx
      exacts [a4 x (.inl hx), a4 x (.inr (.inl rfl)), hID g1.1, a4 x (.inr (.inr hx)),
        a5 x (.inl hx), a5 x (.inr (.inl rfl)), g1.2, a5 x (.inr (.inr hx))]
    have h5 := ht.2 _ hc
    rw [Long.loss_insert, binLoss_eq hf hn, binLoss_eq hf hn, binLoss_eq hf hn] at h5
    have := div_lt_div_of_pos_right (g2 y hyk q hqk hyα hqβ) hn2
    rw [add_div] at this
    linarith

/-- **No long bins** for the best histograms with knots of the arm on both sides. -/
theorem noLong_sided : ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
    ∀ (f : ℝ → ℝ) (D I : Set ℝ) (φ s a b : ℝ) (n : ℕ), Density f → 0 < n → Slow f I → I ⊆ D →
      IsZone f φ s a b → Icc a b ⊆ off I → NoLong f D n φ s a b C c (Sided I D a b) := by
  obtain ⟨C, c, hC, hc, H⟩ := Long.tame
  refine ⟨max C 1, c * (3 / 4) ^ 2, le_max_right _ _, by positivity,
    fun f D I φ s a b n hf hn hS hID hZ hI α g h1 h2 hg => ?_⟩
  have hφ := hZ.pos
  have hs := hZ.slope_pos
  have hl := Zone.unit_pos hn hφ hs
  have h0 : 0 < g := hl.trans_le hg
  have hm : Long.MonoStretch f (off I) α (α + g) φ s :=
    ⟨hZ.stretch h1 (lt_add_of_pos_right α h0) h2, hS.interval.inter ordConnected_Ioi,
      (Icc_subset_Icc h1 h2).trans hI, .inr (Edge.Dense.anti hS)⟩
  refine ⟨{X | ¬Long.Tame f n (off I) α (α + g) (3 / 4) (draw n X)}, ?_, ?_,
    fun X hX t ht hP => hP.hits (not_not.1 hX) hm hf hn hS hID h1 h2 ht⟩
  · have k := OracleCount.CLT.countField_le (off I) _
      (Long.Tame.measurable (n := n) (θ := 3 / 4) hf hm.interval hm.lt hm.sub)
    exact (OracleCount.measurable_draw n k).compl
  · have hu : units n φ s α (α + g) = g / unit n φ s := by rw [units, add_sub_cancel_left]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (H f (off I) α (α + g) φ s (3 / 4) hf hm (by norm_num) (by norm_num) n).2).trans ?_
    rw [Zone.cube_eq hn hφ hs, hu]
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (sqrt_le_cube ((one_le_div hl).2 hg)) (by positivity)))) (Real.exp_pos _).le (by positivity)

end TameBins.Agree
