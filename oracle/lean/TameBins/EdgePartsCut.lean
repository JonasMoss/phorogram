module

public import TameBins.EdgeParts
import Mathlib.Tactic

/-!
# A cut in a best list

`cutInsert`: a best list with knots `x`, `y` on both sides of a cut `τ` can be changed between `x`
and `y` into a best list with the knot `τ`. This is `Gap.best_with_cut` for a part of a histogram
(`seg_with_cut`), for a sample of any size by padding (`pad_cuts`), and between `x` and `y` only
(`split`, `join`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge.Parts
open OracleCount (Bins draw countIn)
open OracleCount.CLT (winCost markCost markCnt markCost_false WinMin)
open OracleCount.AlmostSure (PartOn)
open FreeCuts (Knot below upto loss)
open Rigid (IsSeg)

variable {f g F : ℝ → ℝ} {n m k : ℕ} {X : Fin m → ℝ} {Y : Fin k → ℝ} {I : Set ℝ} {p q x y : Knot}
  {s : List Knot} {a b c lo hi p₀ q₀ τ : ℝ} {P : Bins} {σ : ℝ → Bool}

/-! ### The cuts of the padded sample -/

theorem pad_markCost (h : Pad f n X b g Y) (hP : PartOn a c P) (hσ : σ c = false) (hc : c ≤ b)
    (hF : ∀ x ∈ Icc a c, g x = F x) :
    markCost F k (draw k Y) σ P = n / k * markCost f n (draw m X) σ P := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast h.size.ne'
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast h.size'.ne'
  rw [markCost, markCost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hP.proper e he
  have h4 : e.2 - e.1 ≠ 0 := (sub_pos.2 h2).ne'
  rw [markCnt, markCnt, h.count _ fun x hx =>
    (Rigid.markSet_sub hP hσ he hx).2.le.trans hc]
  set N : ℝ := (countIn (OracleCount.CLT.markSet σ e.1 e.2) (draw m X) : ℝ)
  have e1 : ∫ x in e.1..e.2, (F x - N / (k * (e.2 - e.1))) ^ 2 =
      ∫ x in e.1..e.2, (n / k : ℝ) ^ 2 * (f x - N / (n * (e.2 - e.1))) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h2.le] at hx
    have h5 := h.eq x (hx.2.trans (h3.trans hc))
    have h6 : F x = n * f x / k := by
      rw [← hF x ⟨h1.trans hx.1, hx.2.trans h3⟩, ← h5]; field_simp
    simp only [h6]
    field_simp
  rw [e1, intervalIntegral.integral_const_mul]
  generalize (∫ x in e.1..e.2, (f x - N / (n * (e.2 - e.1))) ^ 2) = A
  field_simp

theorem pad_winMin (h : Pad f n X b g Y) (hc : c ≤ b) (hF : ∀ x ∈ Icc a c, g x = F x)
    (hP : WinMin F k a c (draw k Y) σ P) : WinMin f n a c (draw m X) σ P := by
  have hκ : (0 : ℝ) < n / k := div_pos (by exact_mod_cast h.size) (by exact_mod_cast h.size')
  refine ⟨hP.part, hP.left, hP.right, fun Q hQ => ?_⟩
  have h1 := hP.best Q hQ
  rw [← markCost_false, pad_markCost h hP.part hP.right hc hF, pad_markCost h hQ rfl hc hF] at h1
  rw [← markCost_false]
  exact le_of_mul_le_mul_left h1 hκ

/-- A local cut is a knot of all best parts for the padded sample. -/
theorem pad_cuts (h : Pad f n X b g Y) (hb : hi ≤ b) (hI : Icc lo hi ⊆ I) (hlo : lo < hi)
    (hc : ContinuousOn f (Icc lo hi)) (hcut : Rigid.LocalCut f n (draw m X) lo hi p₀ q₀ τ) :
    Gap.Cuts g I Y lo hi p₀ q₀ τ := by
  obtain ⟨F, hF, e⟩ := Zone.exists_ext hlo (f := g) (by
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast h.size'.ne'
    refine (hc.const_mul ((n : ℝ) / k)).congr fun x hx => ?_
    have := h.eq x (hx.2.trans hb)
    field_simp; linarith)
  refine Gap.cuts_of_local (g := F) (t := 0) (c := 1) ⟨one_pos, fun x hx => by simpa using e x hx⟩
    hF h.inj hI ?_
  simp only [zero_add, one_mul]
  refine ⟨hcut.1, fun a c h1 h2 h3 h4 σ P hP => hcut.2 a c h1 h2 h3 h4 σ P ?_⟩
  exact pad_winMin h (h4.trans hb) (fun x hx => e x ⟨h1.trans hx.1, hx.2.trans h4⟩) hP

/-! ### A cut in a best part -/

/-- **A best part with the cut**, see `Gap.best_with_cut`. -/
theorem seg_with_cut {n : ℕ} {X : Fin n → ℝ} (hf : Density f) (hD : IsClosed I) (hn : 0 < n)
    (hX : Function.Injective X) (hI : Icc lo hi ⊆ I) (hcut : Gap.Cuts f I X lo hi p₀ q₀ τ)
    (h : Rigid.IsBest f n (Gap.knots I X) p q s) (h1 : lo ≤ p.1) (h2 : p.1 < p₀) (h3 : q₀ < q.1)
    (h4 : q.1 < hi) : ∃ s', (τ, below X τ) ∈ s' ∧ Rigid.IsBest f n (Gap.knots I X) p q s' := by
  have hτ := hcut.1
  obtain ⟨l, rfl⟩ : ∃ l, s = p :: (l ++ [q]) := by
    obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 h.1.last
    have := h.1.first
    cases u with
    | nil => simp at this; subst this; linarith [hτ.1, hτ.2]
    | cons a u => simp at this; subst this; exact ⟨u, rfl⟩
  have hmid := h.1.chain
  have hm := (Gap.places (u := []) (v := []) hmid).2.2.1
  have hmem := h.1.mem
  obtain ⟨a, la, ha⟩ := Gap.shift hX (hmem p (by simp)).2 ((eventually_lt_nhds h2).and
    ((eventually_all_finite (List.finite_toSet l)).2 fun x hx => eventually_lt_nhds (hm x hx).1))
  obtain ⟨b, lb, hb⟩ := Gap.shift hX (hmem q (by simp)).2
    ((eventually_lt_nhds h4).and (eventually_gt_nhds h3))
  -- the best parts between the approximate ends
  have key (k) : ∃ s, Rigid.IsBest f n (Gap.knots I X) (a k, p.2) (b k, q.2) s ∧
      loss f n s ≤ loss f n ((a k, p.2) :: (l ++ [(b k, q.2)])) ∧ (τ, below X τ) ∈ s := by
    obtain ⟨a1, a2, a3, a4⟩ := ha k
    obtain ⟨b1, b2, b3, b4⟩ := hb k
    have hseg : IsSeg (Gap.knots I X) (a k, p.2) (b k, q.2) ((a k, p.2) :: (l ++ [(b k, q.2)])) := by
      refine ⟨?_, rfl, by rw [← List.cons_append]; exact List.getLast?_concat .., fun x hx => ?_⟩
      · have h0 := FreeCuts.Notch.chain_iff.1 hmid
        refine FreeCuts.Notch.chain_iff.2 ?_
        simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at h0 ⊢
        refine ⟨fun x hx => ?_, h0.2.1, by simp, fun x hx y hy => ?_⟩
        · rcases hx with hx | rfl
          · exact ⟨a4 x hx, (h0.1 x (.inl hx)).2⟩
          · exact ⟨by simp only; linarith [hτ.1, hτ.2], (h0.1 q (.inr rfl)).2⟩
        · subst hy
          exact ⟨(hm x hx).2.trans_le b1, (h0.2.2.2 x hx q rfl).2⟩
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · exact ⟨hI ⟨h1.trans a1, by simp only; linarith [hτ.1, hτ.2]⟩, a2.le,
            a2 ▸ FreeCuts.below_le_upto X _⟩
        · exact hmem x (by simp [hx])
        · exact ⟨hI ⟨by simp only; linarith [hτ.1, hτ.2], b3.le⟩, b2.le,
            b2 ▸ FreeCuts.below_le_upto X _⟩
    obtain ⟨s, hs⟩ := Gap.seg_exists hf hD hn hseg
    refine ⟨s, hs, hs.2 _ hseg, hcut.2 (a k) (b k) (h1.trans a1) a3.le b4.le b3.le s ?_⟩
    rw [a2, b2]; exact hs
  choose L hL hle hτL using key
  choose s₁ s₂ k1 k2 k3 using fun k => Gap.seg_through (f := f) (n := n) (hL k).1 (hτL k)
  have lim := Gap.loss_ends (n := n) hf.integrable la lb hmid
  -- the losses of the left parts converge along a subsequence
  obtain ⟨C, hC⟩ := Gap.seg_lower hf n
  have low {y z : Knot} {t : List Knot} (h : IsSeg (Gap.knots I X) y z t) : -C ≤ loss f n t := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h.first
    exact hC X I _ _ _ h
  obtain ⟨M, hM⟩ := lim.bddAbove_range
  obtain ⟨x₀, -, φ, hφ, lx⟩ := isCompact_Icc.tendsto_subseq (x := fun k => loss f n (s₁ k))
    fun k => ⟨low (k1 k), by
      have h5 := hle k; have h6 := hM ⟨k, rfl⟩; have h7 := low (k2 k)
      rw [k3] at h5; simp only at h6; show _ ≤ M + C; linarith⟩
  have l := hφ.tendsto_atTop
  obtain ⟨t₁, j1, j2⟩ := Gap.seg_limit (X := X) (D := I) hf hD hn (la.comp l) tendsto_const_nhds lx
    fun k => ⟨s₁ (φ k), k1 _, le_rfl⟩
  obtain ⟨t₂, j3, j4⟩ := Gap.seg_limit (X := X) (D := I) hf hD hn tendsto_const_nhds (lb.comp l)
    ((lim.comp l).sub lx) fun k => ⟨s₂ (φ k), k2 _, by
      have := hle (φ k); rw [k3] at this; simp only [Function.comp]; linarith⟩
  obtain ⟨m', i1, i2, i3⟩ := Gap.seg_join (f := f) (n := n) j1 j3 (h2.trans hτ.1) (hτ.2.trans h3)
  refine ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ i1), i2, fun s' hs' =>
    le_trans ?_ (h.2 s' hs')⟩
  rw [i3]; linarith

theorem places_snoc {w : List Knot} (h : IsPart I X x (some y) (w ++ [y])) :
    ∀ z ∈ w, z = x ∨ x.1 < z.1 ∧ z.1 < y.1 := by
  have h1 := Rest.steps_iff.1 h.chain
  cases w with
  | nil => simp
  | cons x' w =>
    obtain rfl : x' = x := by simpa using h.first
    intro z hz
    have h2 := (List.pairwise_append.1 h1).2.2 z hz y (by simp)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inl rfl
    · exact .inr ⟨((List.pairwise_cons.1 h1).1 z (List.mem_append_left _ hz)).1, h2.1⟩

/-- **A cut can be made to a knot.** -/
theorem _root_.TameBins.Edge.cutInsert : CutInsert := by
  intro f I n m X lo hi a b τ hf hn hX hD hI hc hcut p e s hs x hx y hy h1 h2 h3 h4
  have hxy : x.1 < y.1 := by linarith [hcut.1.1, hcut.1.2]
  obtain ⟨u, l, v, rfl⟩ := Gap.exists_split hs.1.chain hx hy hxy
  obtain ⟨g, Y, hY⟩ := exists_pad hf hn hX hi
  obtain ⟨g1, g2⟩ := split hs
  have g3 : Opt (mass f n) I X x (some y) ((x :: l) ++ [y]) := (split (u := x :: l) g2).1
  have g4 : Opt (mass f n) I X y e (y :: v) := (split (u := x :: l) g2).2
  obtain ⟨s', k1, k2⟩ := seg_with_cut hY.dens' hD hY.size' hY.inj hI
    (pad_cuts hY le_rfl hI (by linarith) hc hcut) ((hY.opt_iff h4.le).1 g3) h1 h2 h3 h4
  have k3 := (hY.opt_iff h4.le).2 k2
  rw [hY.below (by linarith [hcut.1.1, hcut.1.2])] at k1
  obtain ⟨w, rfl⟩ := eq_snoc k3.1
  have k4 : Opt (mass f n) I X x e (w ++ y :: v) := join g2 (by simp) k3 g4
  obtain ⟨w', hw'⟩ := eq_cons k4.1
  have k5 : Opt (mass f n) I X p e (u ++ x :: w') := join hs (by simp) g1 (hw' ▸ k4)
  rw [← hw'] at k5
  refine ⟨_, k5, ?_, fun z hz => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at k1 ⊢; tauto
  · obtain ⟨-, -, a1, -⟩ := Gap.places hs.1.chain
    have a2 := places_snoc k3.1
    have a6 : x ∈ w ++ y :: v := by rw [hw']; simp
    simp only [List.mem_append, List.mem_cons] at a6 ⊢
    constructor
    · rintro (h | h | h | h)
      · exact .inl h
      · rcases a2 z h with rfl | h
        · simp
        · rcases hz with hz | hz <;> linarith [h.1, h.2]
      · simp [h]
      · simp [h]
    · rintro (h | h | h | h | h)
      · exact .inl h
      · subst h; exact .inr a6
      · rcases hz with hz | hz <;> linarith [(a1 z h).1, (a1 z h).2]
      · simp [h]
      · simp [h]

end TameBins.Edge.Parts
