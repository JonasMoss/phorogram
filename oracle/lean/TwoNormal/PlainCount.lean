module

public import TwoNormal.NearDist
import Mathlib.Tactic

/-!
# Nearly full best cores of a density with flat intervals

A contact can be added to a best core as a knot: the histogram stays the same. So a best core with
at most `C` contacts has at most `C` bins less than a full one (`fill`). By `full_count` a full best
core has nearly the greatest number of bins, and `plainCount` follows from this and from the bound
for the second moment of the gap, `gap_ui`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal
namespace Plain
open TameBins CantorBins
open CantorBins.Stair (Bin Full)
open TameBins.Gap (IsBest cells)
open TameBins.FlatPiece (sl loss_cut)
open TwoNormal.Near (Meet mem_contacts core_split)
open FreeCuts (Knot below upto loss)

variable {n : ℕ} {X : Fin n → ℝ} {f h : ℝ → ℝ} {u v s : List Knot} {p q p' q' : Knot} {x y : ℝ}

theorem full_of_empty (h : contacts X s = ∅) : Full X s := fun u p q v e hpq x h1 h2 h3 h4 =>
  notMem_empty x (h ▸ ⟨h3, u, p, q, v, e, hpq, h1, h2, h4⟩)

/-- The bins of a core with one more knot. -/
theorem bin_split {z : Knot} (h : Bin p' q' (u ++ p :: z :: q :: v)) :
    Bin p' q' (u ++ p :: q :: v) ∨ (p' = p ∧ q' = z) ∨ (p' = z ∧ q' = q) := by
  induction u with
  | nil =>
    rcases Stair.bin_cons h with h | h
    · exact .inr (.inl h)
    rcases Stair.bin_cons h with h | h
    · exact .inr (.inr h)
    · exact .inl (h.append [p])
  | cons a u ih =>
    cases u with
    | nil =>
      rcases Stair.bin_cons h with ⟨rfl, rfl⟩ | h
      · exact .inl Stair.bin_head
      · exact (ih h).imp_left fun h => h.append [a]
    | cons b u =>
      rcases Stair.bin_cons h with ⟨rfl, rfl⟩ | h
      · exact .inl Stair.bin_head
      · exact (ih h).imp_left fun h => h.append [a]

/-- No knot lies inside of a bin. -/
theorem no_knot (hs : s.Pairwise FreeCuts.Notch.Rel) (h : Bin p q s) {z : Knot} (hz : z ∈ s)
    (h1 : p.1 < z.1) (h2 : z.1 < q.1) : False := by
  obtain ⟨u, v, rfl⟩ := h
  obtain ⟨-, k1, k2⟩ := List.pairwise_append.1 hs
  simp only [List.mem_append, List.mem_cons] at hz
  rcases hz with hz | rfl | rfl | hz
  · exact lt_asymm h1 (k2 _ hz p (by simp)).1
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2
  · exact lt_asymm h2 ((List.pairwise_cons.1 (List.pairwise_cons.1 k1).2).1 _ hz).1

/-- The data are on the same line in both parts of a bin that is divided at a contact. -/
theorem part_meet (h : Meet X p q x) :
    (Meet X p (x, below X x) y → Meet X p q y ∧ y ≠ x) ∧
      (Meet X (x, below X x) q y → Meet X p q y ∧ y ≠ x) := by
  obtain ⟨e1, e2⟩ := h.slopes
  obtain ⟨h1, h2, -, h3⟩ := h
  constructor
  · rintro ⟨k1, k2, k3, k4⟩
    exact ⟨⟨k1, k2.trans h2, k3, by rw [k4, e1]⟩, k2.ne⟩
  · rintro ⟨k1, k2, k3, k4⟩
    refine ⟨⟨h1.trans k1, k2, k3, ?_⟩, k1.ne'⟩
    rw [k4, e2]; simp only; rw [h3]; ring

/-- **A contact can be made a knot.** The core stays best, it has one more bin and does not have
this contact any more. -/
theorem fill_one (hf : Density f) (hn : 0 < n) (h : IsBest f (Icc 0 1) X s)
    (hx : x ∈ contacts X s) : ∃ s', IsBest f (Icc 0 1) X s' ∧
      (cells n s').length = (cells n s).length + 1 ∧ contacts X s' ⊆ contacts X s \ {x} := by
  obtain ⟨p, q, ⟨u, v, rfl⟩, hpq, hm⟩ := mem_contacts.1 hx
  obtain ⟨e1, e2⟩ := hm.slopes
  obtain ⟨h1, h2, hX, h3⟩ := id hm
  obtain ⟨r, r0, hr⟩ := Stair.count_const hX
  have c2 := (hr x (by simpa using r0)).2.2
  obtain ⟨hc, a1, a2⟩ := core_split h.1 (z := (x, below X x)) h1 h2 le_rfl c2.ge
  obtain ⟨c, -, e⟩ := loss_cut hf.integrable hn a1 a2
  simp only [TameBins.FlatPiece.lsl_concat, TameBins.FlatPiece.rsl_cons, e1, e2, sub_self] at e
  have hl : loss f n (u ++ p :: (x, below X x) :: q :: v) = loss f n (u ++ p :: q :: v) := by
    simpa using e
  have hs : 0 < sl p q :=
    div_pos (sub_pos.2 (by exact_mod_cast hpq)) (sub_pos.2 (h1.trans h2))
  have b1 : p.2 < below X x := by
    have : (p.2 : ℝ) < below X x := by rw [h3]; nlinarith
    exact_mod_cast this
  have b2 : below X x < q.2 := by
    have : (below X x : ℝ) < q.2 := by rw [h3, Near.chord (h1.trans h2)]; nlinarith
    exact_mod_cast this
  refine ⟨_, ⟨hc, fun s' h' => hl.le.trans (h.2 s' h')⟩, ?_, fun y hy => ?_⟩
  · rw [← (Stair.hist_of_core hc).2, ← (Stair.hist_of_core h.1).2, contents_length,
      contents_length, FreeCuts.bins_append, FreeCuts.bins_append u p (q :: v)]
    simp only [FreeCuts.bins, b1, b2, hpq, ite_true]
    omega
  · obtain ⟨p', q', hb₀, hpq', my⟩ := mem_contacts.1 hy
    rcases bin_split hb₀ with hb | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨mem_contacts.2 ⟨p', q', hb, hpq', my⟩, ?_⟩
      rintro rfl
      exact no_knot (TameBins.FlatPiece.core_iff.1 hc).2.1 hb₀ (z := (y, below X y)) (by simp)
        my.1 my.2.1
    · obtain ⟨m1, m2⟩ := (part_meet hm).1 my
      exact ⟨mem_contacts.2 ⟨_, _, ⟨u, v, rfl⟩, hpq, m1⟩, m2⟩
    · obtain ⟨m1, m2⟩ := (part_meet hm).2 my
      exact ⟨mem_contacts.2 ⟨_, _, ⟨u, v, rfl⟩, hpq, m1⟩, m2⟩

/-- **A nearly full best core becomes full** with at most `C` more bins. -/
theorem fill (hf : Density f) (hn : 0 < n) {C : ℕ} (h : IsBest f (Icc 0 1) X s)
    (hC : NearFull C X s) : ∃ s', IsBest f (Icc 0 1) X s' ∧ Full X s' ∧
      (cells n s').length ≤ (cells n s).length + C := by
  induction C generalizing s with
  | zero => exact ⟨s, h, full_of_empty (encard_eq_zero.1 (nonpos_iff_eq_zero.1 hC)), le_rfl⟩
  | succ C ih =>
    rcases (contacts X s).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact ⟨s, h, full_of_empty h0, Nat.le_add_right _ _⟩
    obtain ⟨s₁, h1, h2, h3⟩ := fill_one hf hn h hx
    obtain ⟨s', k1, k2, k3⟩ := ih h1 ((encard_le_encard h3).trans (by
      have k := encard_sdiff_singleton_add_one hx
      have hC : (contacts X s).encard ≤ ((C + 1 : ℕ) : ℕ∞) := hC
      rw [← k, Nat.cast_add_one] at hC
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 hC))
    exact ⟨s', k1, k2, by omega⟩

end Plain

open Plain TameBins CantorBins in
/-- **Without bumps** the nearly full best cores have about `greatest h` bins. -/
theorem plainCount : PlainCount := by
  classical
  intro h K J hL hJ C e he
  have hg := hL.shape
  have hD := hL.domain
  have hd := hg.density
  have hc : NoCritical h := Stair.noCritical hg hD (B := 3 / 2) fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact hL.high x hx
    · rw [hD.support x hx]; norm_num
  obtain ⟨η, hη, h1⟩ := Stair.gap_ui hg hD hc hJ (ε := e / 2) (by positivity)
  let ε : ℝ := min η (min 1 (e / 8))
  have hε : 0 < ε := by positivity
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1, Stair.full_count hg hD hc hJ hε, eventually_gt_atTop 0,
    hsq.eventually_ge_atTop (C / ε)] with n h1 ⟨S, s1, s2, s3⟩ hn hCn
  have := hd.prob_samples n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hε] at hCn
  set μ := samples h n
  set G : (Fin n → ℝ) → ℝ := fun X => (greatest h (Icc 0 1) X : ℝ) - least h (Icc 0 1) X
  have gn := Stair.greatest_le (n := n) h (Icc 0 1)
  have hGL : MemLp G 2 μ := (Near.count_mem (aemeasurable_greatest hd hD n) gn).sub
    (Near.count_mem (aemeasurable_least hd hD n) fun X => (Near.least_le_greatest h X).trans (gn X))
  let E (X : Fin n → ℝ) : ℝ := S.indicator G X + Sᶜ.indicator (fun _ => 2 * ε * √n) X
  have hE : MemLp E 2 μ := (hGL.indicator s1.nullMeasurableSet).add
    ((memLp_const _).indicator s1.compl.nullMeasurableSet)
  refine ⟨E, hE, ?_, ae_of_all _ fun X s hs hF => ?_⟩
  · have e1 : (fun X => E X ^ 2) = fun X => S.indicator (fun X => G X ^ 2) X +
        Sᶜ.indicator (fun _ => (2 * ε * √n) ^ 2) X := by
      funext X; by_cases h : X ∈ S <;> simp [E, h]
    rw [e1, integral_add (hGL.integrable_sq.indicator s1) ((integrable_const _).indicator s1.compl),
      integral_indicator s1, integral_indicator s1.compl, setIntegral_const, smul_eq_mul, mul_pow,
      Real.sq_sqrt hn'.le]
    have h2 := h1 S s1 (s2.trans (min_le_left _ _))
    have h3 : μ.real Sᶜ ≤ 1 := measureReal_le_one
    have h4 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h5 : ε ≤ e / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have h6 : (2 * ε) ^ 2 ≤ e / 2 := by nlinarith
    have h7 : μ.real Sᶜ * ((2 * ε) ^ 2 * n) ≤ 1 * (e / 2 * n) := by gcongr
    linarith
  · have k1 : ((Gap.cells n s).length : ℝ) ≤ greatest h (Icc 0 1) X := by
      exact_mod_cast le_greatest (hs.mem_best hd)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 k1)]
    by_cases hX : X ∈ S
    · have k2 : (least h (Icc 0 1) X : ℝ) ≤ (Gap.cells n s).length := by
        exact_mod_cast least_le (hs.mem_best hd)
      simp only [E, indicator_of_mem hX, indicator_of_notMem (notMem_compl_iff.2 hX), G]
      linarith
    · obtain ⟨s', a1, a2, a3⟩ := fill hd hn hs hF
      have k3 := (s3 X hX).2 s' a1 a2
      have k4 : ((Gap.cells n s').length : ℝ) ≤ (Gap.cells n s).length + C := by exact_mod_cast a3
      simp only [E, indicator_of_notMem hX, indicator_of_mem (mem_compl hX)]
      linarith

end TwoNormal
