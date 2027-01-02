module

public import GridCounts.VisitGeometry
public import GridCounts.VisitCurveSample
public import GridCounts.WindowVisits
import Mathlib.Tactic

/-! # From clock-time cells to physical cells

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Each occupied
cell for the cumulative mass clock meets at most two physical cells
if its width is at most the lower density bound times their physical
width. The left endpoint of the window is counted separately.
-/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def clockKnots (f : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) (a b : ℝ) : Finset ℝ :=
  ((Finset.range (j+1)).filter fun i => x i ∈ Ioc a b).image (fun i => visitClock f (x i))

variable {f : ℝ → ℝ} {x : ℕ → ℝ} {j N d : ℕ} {a b m T w y : ℝ}

theorem clockKnots_mem :
    y ∈ clockKnots f x j a b ↔ ∃ i ≤ j, x i ∈ Ioc a b ∧ visitClock f (x i) = y := by
  simp [clockKnots,Finset.mem_image,Finset.mem_filter,and_assoc]

variable (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
  (hl : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) (ha : 0 ≤ a) (hb : b ≤ 1)
include hf hm hl ha hb

theorem clockKnots_in_clock (hy : y ∈ clockKnots f x j a b) :
    y ∈ Ioc (visitClock f a) (visitClock f b) := by
  obtain ⟨i,_,hi,rfl⟩ := clockKnots_mem.mp hy
  have hm' := visitClock_strict hf hm hl
  have hi' : x i ∈ Icc (0:ℝ) 1 := ⟨ha.trans hi.1.le,hi.2.trans hb⟩
  exact ⟨hm' ⟨ha,hi.1.le.trans hi'.2⟩ hi' hi.1,
    hm'.monotoneOn hi' ⟨hi'.1.trans hi.2,hb⟩ hi.2⟩

theorem clockKnots_support [IsProbabilityMeasure (densLaw f)] (hy : y ∈ clockKnots f x j a b) :
    y ∈ Ioc (0:ℝ) 1 := by
  have hy' := clockKnots_in_clock hf hm hl ha hb hy
  exact ⟨lt_of_le_of_lt measureReal_nonneg hy'.1,hy'.2.trans measureReal_le_one⟩

theorem clockKnots_span (h : visitClock f b - visitClock f a ≤ width d) :
    ∀ u ∈ clockKnots f x j a b, ∀ v ∈ clockKnots f x j a b, v-u ≤ width d := by
  intro u hu v hv
  exact le_trans (sub_le_sub (clockKnots_in_clock hf hm hl ha hb hv).2
    (clockKnots_in_clock hf hm hl ha hb hu).1.le) h

private theorem same_clock_cell {u v : ℝ} (hu : u ∈ Ioc a b) (hv : v ∈ Ioc a b)
    (ht : 0 < T) (hw : 0 < w) (hwidth : width N ≤ m*w/T)
    (he : cellOf N (visitClock f u) = cellOf N (visitClock f v)) :
    ⌊T*(v-a)/w⌋ ≤ ⌊T*(u-a)/w⌋ + 1 := by
  have hpos {z : ℝ} (hz : z ∈ Ioc a b) : 0 < visitClock f z := by
    have hx := visitClock_strict hf hm hl (show a ∈ Icc (0:ℝ) 1 from
      ⟨ha,hz.1.le.trans (hz.2.trans hb)⟩) ⟨ha.trans hz.1.le,hz.2.trans hb⟩ hz.1
    exact lt_of_le_of_lt measureReal_nonneg hx
  have h₁ := cellOf_mem (N := N) (hpos hu)
  have h₂ := cellOf_mem (N := N) (hpos hv)
  rw [he] at h₁
  have hlen : m*(v-u) ≤ width N := by
    rcases le_total u v with h|h
    · refine le_trans (visitClock_lower hf hm hl (ha.trans hu.1.le) h (hv.2.trans hb)) ?_
      exact (sub_le_sub h₂.2 h₁.1.le).trans_eq (right_sub_left _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr h)).trans
        (width_pos N).le
  have hs : T*(v-u) ≤ w := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [(le_div_iff₀ ht).mp (hlen.trans hwidth)]
  have hs' : T*(v-a)/w ≤ T*(u-a)/w+1 := by
    rw [div_le_iff₀ hw,add_mul,div_mul_cancel₀ _ hw.ne']
    linarith
  exact (Int.floor_le_floor hs').trans_eq (Int.floor_add_one _)

theorem knotVisits_le_clock (ht : 0 < T) (hw : 0 < w) (hwidth : width N ≤ m*w/T) :
    knotVisits x j a b T w ≤ 1 + 2*((clockKnots f x j a b).image (cellOf N)).card := by
  let I := (Finset.range (j+1)).filter fun i => x i ∈ Ioc a b
  let Q := (clockKnots f x j a b).image (cellOf N)
  let cell (i) := ⌊T*(x i-a)/w⌋
  let key (i) := cellOf N (visitClock f (x i))
  let V (k : ℕ) := (I.filter fun i => key i = k).image cell
  have hc (k) : (V k).card ≤ 2 := by
    rcases (V k).eq_empty_or_nonempty with he|he
    · simp [he]
    let p := (V k).min' he
    have hp : p ∈ V k := Finset.min'_mem _ _
    have hsub : V k ⊆ {p,p+1} := by
      intro r hr
      have hlo : p ≤ r := Finset.min'_le _ _ hr
      have hhi : r ≤ p+1 := by
        obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp hp
        obtain ⟨l,hl',hl''⟩ := Finset.mem_image.mp hr
        obtain ⟨hi,hki⟩ := Finset.mem_filter.mp hi
        obtain ⟨hl',hkl⟩ := Finset.mem_filter.mp hl'
        rw [← hi',← hl'']
        exact same_clock_cell hf hm hl ha hb (Finset.mem_filter.mp hi).2
          (Finset.mem_filter.mp hl').2 ht hw hwidth (hki.trans hkl.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsub : (((Finset.range (j+1)).filter fun i => x i ∈ Icc a b).image cell) ⊆
      insert 0 (Q.biUnion V) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hi,hle,hri⟩ := Finset.mem_filter.mp hi
    rcases hle.eq_or_lt with he|he
    · simp [cell,he]
    have hI : i ∈ I := Finset.mem_filter.mpr ⟨hi,he,hri⟩
    have hQ : key i ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hI)
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨key i,hQ,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hI,rfl⟩)⟩)
  have hv : (Q.biUnion V).card ≤ Q.card * 2 := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_sum (s := Q) (fun k _ => hc k)
  unfold knotVisits
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  change (Q.biUnion V).card + 1 ≤ 1 + 2*Q.card
  omega

/-- One endpoint plus at most two physical cells per clock cell in each
of at most two roots. -/
theorem knotVisits_le_two_roots [IsProbabilityMeasure (densLaw f)] {B : ℝ}
    (ht : 0 < T) (hw : 0 < w) (hwidth : width N ≤ m*w/T)
    (hspan : visitClock f b - visitClock f a ≤ width d) (hB : 0 ≤ B)
    (h : ∀ k < 2^d, ((((clockKnots f x j a b).filter fun y =>
      y ∈ Ioc (left d k) (right d k)).image (cellOf N)).card:ℝ) ≤ B) :
    (knotVisits x j a b T w : ℝ) ≤ 1 + 4*B := by
  have hQ := visit_two_roots (fun _ => clockKnots_support hf hm hl ha hb)
    (clockKnots_span hf hm hl ha hb hspan) hB h
  have hv := Nat.cast_le (α := ℝ) |>.mpr
    (knotVisits_le_clock (x := x) (j := j) hf hm hl ha hb ht hw hwidth)
  push_cast at hv
  linarith

end OracleCount.GridCone
