module

public import Rigid.GapInterface
public import CountClt.LimitZoom
import Mathlib.Tactic

/-!
# Minimizers between shared knots

A marked minimizer, restricted to the interval between two of its knots, is a minimizer there
(`WinMin.middle`). It depends only on the data in the interval (`WinMin.same`), and it is a
minimizer of the problem in other units (`zoom_min`). So a cut of the problem near a critical point
in its own units is a knot of all minimizers on [0,1], if these have knots around it.
-/

open MeasureTheory Set Filter OracleCount OracleCount.CLT OracleCount.GeneralPilot
  OracleCount.AlmostSure
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid

variable {f φ : ℝ → ℝ} {n N : ℕ} {w w' : Batch} {a b c d u v t s τ lo hi p q : ℝ} {P : Bins}
  {σ : ℝ → Bool}

/-- The marked partition has the knot τ, with the count of the observations to the left. -/
def HasKnot (σ : ℝ → Bool) (P : Bins) (τ : ℝ) : Prop := σ τ = false ∧ ∃ e ∈ P, e.1 = τ

/-- All marked minimizers on [a,b) have the knot τ. -/
def AllHave (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) (τ : ℝ) : Prop :=
  ∀ σ P, WinMin f n a b w σ P → HasKnot σ P τ

/-- τ is a knot for all problems on intervals between [p,q] and [lo,hi]. -/
def LocalCut (f : ℝ → ℝ) (n : ℕ) (w : Batch) (lo hi p q τ : ℝ) : Prop :=
  τ ∈ Ioo p q ∧ ∀ a b, lo ≤ a → a ≤ p → q ≤ b → b ≤ hi → AllHave f n a b w τ

theorem HasKnot.mono {P' : Bins} (h : HasKnot σ P' τ) (hP : P' ⊆ P) : HasKnot σ P τ :=
  ⟨h.1, h.2.imp fun _ h => ⟨hP h.1, h.2⟩⟩

/-- Both sides of a knot of a minimizer are minimizers. -/
theorem _root_.OracleCount.CLT.WinMin.sides (hP : WinMin f n a b w σ P) (hf : Continuous f)
    (hn : 0 < n) (ha : a < τ) (hb : τ < b) (hk : HasKnot σ P τ) :
    WinMin f n a τ w σ (leftPart τ P) ∧ WinMin f n τ b w σ (rightPart τ P) := by
  have hab := ha.trans hb
  obtain ⟨hτ, hk⟩ := hk
  obtain ⟨h3, h4, h5⟩ := cut_at hP.part hb hk
  have h6 := mark_union (f := f) (n := n) (w := w) (σ := σ) h3 h4
  rw [h5] at h6
  refine ⟨⟨h3, hP.left, hτ, fun Q hQ => ?_⟩, ⟨h4, hτ, hP.right, fun Q hQ => ?_⟩⟩
  · have h7 := hP.le_marked hf hn hab (ρ := joinMarks τ (fun _ => false) σ)
      (hQ.union h4 ha.le hb.le) (by simp [joinMarks, ha]) (by
        rw [joinMarks, ite_eq_right hb.not_gt]; exact hP.right)
    rw [(mark_union hQ h4).1, (mark_congr (join_left hQ rfl hτ)).1,
      (mark_congr (join_right h4)).1, markCost_false, h6.1] at h7
    linarith
  · have h7 := hP.le_marked hf hn hab (ρ := joinMarks τ σ fun _ => false)
      (h3.union hQ ha.le hb.le) (by rw [joinMarks, ite_eq_left ha]; exact hP.left)
      (ite_eq_right hb.not_gt)
    rw [(mark_union h3 hQ).1, (mark_congr (join_left h3 hτ rfl)).1,
      (mark_congr (join_right hQ)).1, markCost_false, h6.1] at h7
    linarith

/-- The part between two knots. -/
theorem _root_.OracleCount.CLT.WinMin.middle (hP : WinMin f n a b w σ P) (hf : Continuous f)
    (hn : 0 < n) (hu : a < u) (huv : u < v) (hv : v < b) (h1 : HasKnot σ P u) (h2 : HasKnot σ P v) :
    ∃ P' ⊆ P, WinMin f n u v w σ P' := by
  have h3 := (hP.sides hf hn hu (huv.trans hv) h1).2
  obtain ⟨e, he, h4⟩ := h2.2
  have h5 : HasKnot σ (rightPart u P) v :=
    ⟨h2.1, e, Finset.mem_filter.mpr ⟨he, h4 ▸ huv.le⟩, h4⟩
  exact ⟨_, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
    (h3.sides hf hn huv hv h5).1⟩

/-- A local cut between two shared knots is a shared knot. -/
theorem LocalCut.shared (h : LocalCut f n w lo hi p q τ) (hf : Continuous f) (hn : 0 < n)
    (hau : a < u) (hvb : v < b) (hlo : lo ≤ u) (hu : u ≤ p) (hv : q ≤ v) (hhi : v ≤ hi)
    (h1 : AllHave f n a b w u) (h2 : AllHave f n a b w v) : AllHave f n a b w τ := by
  intro σ P hP
  have huv : u < v := by linarith [h.1.1, h.1.2]
  obtain ⟨P', hs, hP'⟩ := hP.middle hf hn hau huv hvb (h1 σ P hP) (h2 σ P hP)
  exact (h.2 u v hlo hu hv hhi σ P' hP').mono hs

/-- The bins between two cuts are among the bins of a problem around them. -/
theorem hi_le (hf : Continuous f) (hn : 0 < n) (hau : a < u) (huv : u < v) (hvb : v < b)
    (h1 : AllHave f n a b w u) (h2 : AllHave f n u b w v) : winHi f n u v w ≤ winHi f n a b w := by
  have e1 := winCounts_split hf hn hau (huv.trans hvb) h1
  have e2 := winCounts_split hf hn huv hvb h2
  obtain ⟨i, hi⟩ := winCounts_nonempty hf hn hau w
  obtain ⟨j, hj⟩ := winCounts_nonempty hf hn hvb w
  have h3 := (win_mem hf hn huv w).2
  have h4 : i + (sSup (winCounts f n u v w) + j) ∈ winCounts f n a b w := by
    rw [e1, e2]; exact Set.add_mem_add hi (Set.add_mem_add h3 hj)
  have h5 := le_csSup (winCounts_bdd hf hn ((hau.trans huv).trans hvb) w) h4
  unfold winHi
  exact_mod_cast (by omega : sSup (winCounts f n u v w) ≤ _)

/-! ### The data in the interval -/

theorem winCost_same (h : ∀ S, MeasurableSet S → S ⊆ Ico a b → countIn S w' = countIn S w)
    (hP : PartOn a b P) : winCost f n w' P = winCost f n w P := by
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 := hP.proper e he
  simp only [binCost, cnt]
  rw [h _ measurableSet_Ico (Ico_subset_Ico h1.1 h1.2.2)]

theorem markSet_meas (σ : ℝ → Bool) (l r : ℝ) : MeasurableSet (markSet σ l r) := by
  unfold markSet
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ ?_ <;> split_ifs
  exacts [measurableSet_Ioi, measurableSet_Ici, measurableSet_Iic, measurableSet_Iio]

theorem markSet_sub (h : PartOn a b P) (hb : σ b = false) {e : ℝ × ℝ} (he : e ∈ P) :
    markSet σ e.1 e.2 ⊆ Ico a b := by
  obtain ⟨h1, h2, h3⟩ := h.proper e he
  rintro x ⟨hx, hx'⟩
  constructor
  · split_ifs at hx <;> linarith
  · split_ifs at hx' with h4
    · rcases h3.eq_or_lt with h5 | h5
      · rw [h5, hb] at h4; cases h4
      · linarith
    · linarith

/-- A minimizer depends only on the data in the interval. -/
theorem _root_.OracleCount.CLT.WinMin.same (hP : WinMin f n a b w σ P)
    (h : ∀ S, MeasurableSet S → S ⊆ Ico a b → countIn S w' = countIn S w) :
    WinMin f n a b w' σ P := by
  refine ⟨hP.part, hP.left, hP.right, fun Q hQ => ?_⟩
  have h1 : markCost f n w' σ P = markCost f n w σ P := Finset.sum_congr rfl fun e he => by
    rw [markCnt, h _ (markSet_meas _ _ _) (markSet_sub hP.part hP.right he)]; rfl
  rw [h1, winCost_same h hQ]
  exact hP.best Q hQ

/-! ### Other units -/

/-- A bin in other units. -/
def zoomBin (t s : ℝ) (e : ℝ × ℝ) : ℝ × ℝ := (t + s*e.1, t + s*e.2)

theorem zoomBin_inj (hs : 0 < s) : Function.Injective (zoomBin t s) := fun e e' h => by
  simp only [zoomBin, Prod.mk.injEq] at h
  exact Prod.ext ((zoom_mono (t := t) hs).injective h.1) ((zoom_mono (t := t) hs).injective h.2)

/-- A minimizer in other units. -/
theorem zoom_min (h : Zoomed f φ n N t s c d) (ha : c ≤ a) (hab : a < b) (hb : b ≤ d)
    (hP : WinMin f n a b w σ P) :
    WinMin φ N (t+s*a) (t+s*b) (zoom t s w) (fun y => σ ((y-t)/s)) (P.image (zoomBin t s)) := by
  classical
  have hs := h.pos
  have hab' := zoom_mono (t := t) hs hab
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast h.size.ne'
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast h.size'.ne'
  have hκ : 0 < s*N/n := div_pos (mul_pos hs (by exact_mod_cast h.size'))
    (by exact_mod_cast h.size)
  have back (x : ℝ) : (t + s*x - t)/s = x := by field_simp; ring
  obtain ⟨C, hC, e0⟩ := exists_aff hab hP.part
  have e1 : P.image (zoomBin t s) = C.image (affBin (t+s*a) (t+s*b)) := by
    rw [e0, Finset.image_image]
    refine Finset.image_congr fun e _ => ?_
    simp only [Function.comp, zoomBin, affBin, zoom_aff]
  have e2 : markCost f n w σ P = s*N/n * markCost φ N (zoom t s w) (fun y => σ ((y-t)/s))
      (P.image (zoomBin t s)) := by
    rw [markCost, markCost, Finset.sum_image fun e _ d _ hed => zoomBin_inj hs hed,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨h1, h2, h3⟩ := hP.part.proper e he
    have e3 : markCnt (zoom t s w) (fun y => σ ((y-t)/s)) (zoomBin t s e) = markCnt w σ e := by
      rw [markCnt, countIn_zoom, markCnt]
      congr 1
      ext x
      simp only [markSet, zoomBin, mem_ofPred_eq, back, add_le_add_iff_left, add_lt_add_iff_left,
        mul_le_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs]
    rw [e3]
    simp only [zoomBin]
    have h4 := (sub_pos.mpr h2).ne'
    have e4 : ∫ x in e.1..e.2, (f x - markCnt w σ e/(n*(e.2-e.1)))^2 =
        ∫ x in e.1..e.2, (s*N/n)^2 *
        (fun y => (φ y - markCnt w σ e/(N*((t+s*e.2)-(t+s*e.1))))^2) (t + s*x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le h2.le] at hx
      have h5 := h.eq x ⟨(ha.trans h1).trans hx.1, hx.2.trans (h3.trans hb)⟩
      have h6 : f x = N*s*φ (t+s*x)/n := by rw [← h5]; field_simp
      simp only [h6]
      rw [← mul_pow]
      congr 1
      rw [show (t+s*e.2)-(t+s*e.1) = s*(e.2-e.1) by ring]
      field_simp
    rw [e4, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul
      (fun y => (φ y - markCnt w σ e/(N*((t+s*e.2)-(t+s*e.1))))^2) hs.ne', smul_eq_mul]
    generalize (∫ x in t+s*e.1..t+s*e.2, (φ x - markCnt w σ e/
      (N*((t+s*e.2)-(t+s*e.1))))^2) = A
    field_simp
  refine ⟨e1 ▸ (partOn_aff hab').mpr (PartOn.free.mpr hC), by rw [back]; exact hP.left,
    by rw [back]; exact hP.right, fun Q hQ => ?_⟩
  obtain ⟨D, hD, rfl⟩ := exists_aff hab' hQ
  have h3 := hP.best _ ((partOn_aff hab).mpr (PartOn.free.mpr hD))
  rw [e2, h.cost ha hab hb hD] at h3
  exact le_of_mul_le_mul_left h3 hκ

/-- **A cut in other units.** The configuration w' has the data of w in the other units. -/
theorem LocalCut.back (h : Zoomed f φ n N t s c d) (hpq : p < q)
    (hw : ∀ S, MeasurableSet S → S ⊆ Ico (t+s*c) (t+s*d) →
      countIn S w' = countIn S (zoom t s w))
    (hτ : LocalCut φ N w' 0 1 (t+s*p) (t+s*q) τ) : LocalCut f n w c d p q ((τ-t)/s) := by
  have hs := h.pos
  have hm := (zoom_mono (t := t) hs).monotone
  refine ⟨⟨?_, ?_⟩, fun a b ha hap hqb hb σ P hP => ?_⟩
  · rw [lt_div_iff₀ hs]; linarith [hτ.1.1]
  · rw [div_lt_iff₀ hs]; linarith [hτ.1.2]
  · have hab : a < b := by linarith
    have h1 := (zoom_min h ha hab hb hP).same (w' := w') fun S hS hs' =>
      hw S hS (hs'.trans (Ico_subset_Ico (hm ha) (hm hb)))
    obtain ⟨h2, e, he, h3⟩ := hτ.2 _ _ (h.low'.trans (hm ha)) (hm hap) (hm hqb)
      ((hm hb).trans h.high') _ _ h1
    refine ⟨h2, ?_⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    refine ⟨e', he', ?_⟩
    rw [← h3]; simp only [zoomBin]; field_simp; ring

end Rigid
