module

public import LinearZero.RampRunHeights
public import LinearZero.RampPlacedCuts

/-! # Optimal segments and their executable run data -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath
open FreeCuts Adaptive Cone.Graph
open Scan.Q (real knot edges Mark vertices)

variable {n : ℕ} {Y : Fin n → ℚ} {t : Knot} {m : List Knot}

structure SegmentData (Y : Fin n → ℚ) (e : ↥(edges Y)) (t : Knot) (m : List Knot) : Prop where
  valid : Run.Realizes (real Y) (knot e.val.1) (knot e.val.2.1) e.val.2.2 t m
  optimal : ∃ u v, IsOptimal ramp (real Y) (u ++ t :: (m ++ knot e.val.2.1 :: v))
  free : ∀ p ∈ m, ∀ i, real Y i ≠ p.1

variable {e : ↥(edges Y)}

namespace SegmentData

theorem data (h : SegmentData Y e t m) (hn : 0 < n) :
    ∃ (hm : Monotone (cumulative t m (knot e.val.2.1)))
      (hb : ∀ i, cumulative t m (knot e.val.2.1) i ≤ n),
      (runJobs hn Y e).data = runData hn _ hm hb := by
  let f := fun i => ((e.val.1.2 :: e.val.2.2) ++ [e.val.2.1.2]).getD i e.val.2.1.2
  have he : cumulative t m (knot e.val.2.1) = f := by
    have ht : t.2 = e.val.1.2 := h.valid.count
    funext i
    have hl : (t :: (m ++ [knot e.val.2.1])).map Prod.snd =
        (e.val.1.2 :: e.val.2.2) ++ [e.val.2.1.2] := by
      simp [ht,h.valid.2.1,knot]
    unfold cumulative point f
    rw [← hl,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases (t :: (m ++ [knot e.val.2.1]))[i]? <;> rfl
  rw [he]
  have w := valid_counts (Finset.mem_filter.mp e.property).2.2.2.2
  have mono := increasing (e.val.1.2 :: e.val.2.2) e.val.2.1.2 w.1
  exact ⟨mono.1,fun i => (mono.2 i).trans w.2.1,rfl⟩

def scalar (e : ↥(edges Y)) (t : Knot) (m : List Knot) :=
  height n t (point t m (knot e.val.2.1) 1)^2

theorem suffix (h : SegmentData Y e t m) (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    (e.val.2.1.1:ℝ) - (point t m (knot e.val.2.1) i).1 =
      ∑ j ∈ suffixSet n i, (runJobs hn Y e).data.real.exactWidth (scalar e t m) j := by
  obtain ⟨hm,hb,eq⟩ := h.data hn
  obtain ⟨u,v,ho⟩ := h.optimal
  rw [eq]
  exact suffix_exact hn ho h.free h.valid.2.2.1 hm hb hi

theorem len (h : SegmentData Y e t m) (hn : 0 < n) :
    (runJobs hn Y e).data.real.len (scalar e t m) = (e.val.2.1.1:ℝ) - t.1 := by
  have he : suffixSet n 0 = Finset.univ := by ext; simp [suffixSet]
  simpa [he,Approx.Run.len] using (h.suffix hn (Nat.zero_le n)).symm

theorem bracket (h : SegmentData Y e t m) (hn : 0 < n) :
    scalar e t m ∈ Set.Icc (Approx.Run.base n) 25 := by
  obtain ⟨_,_,ho⟩ := h.optimal
  exact run_bracket hn ho h.valid.2.2.1

def Fits (b : ℕ) (Y : Fin n → ℚ) (e : ↥(edges Y)) (t : Knot) (m : List Knot)
    (w : Fin n → ℚ) :=
  ∀ i ≤ n, let p := point t m (knot e.val.2.1) i
           p.1 ∈ Run.locus (real Y) (knot e.val.1) (knot e.val.2.1) p.2 →
           AccurateCut b Y e.val.1 e.val.2.1 p.2 p.1 (cut b Y e.val.1 e.val.2.1 w i p.2)

theorem anchored (h : SegmentData Y e t m) (hn : 0 < n) (hy : spaced Y 0) (b : ℕ)
    {L : ℚ} (hl : (L:ℝ) = (e.val.2.1.1:ℝ) - t.1) :
    Fits b Y e t m ((runJobs hn Y e).data.widths b L) := by
  intro i hi p hp
  obtain ⟨ha,hz,_⟩ := (Finset.mem_filter.mp e.property).2
  exact anchored_cut hn hy ha hz hp _ (h.bracket hn) ((h.len hn).trans hl.symm)
    (h.suffix hn hi) b

theorem stationary (h : SegmentData Y e t m) (hn : 0 < n) (hy : spaced Y 0) (b : ℕ)
    {q : ℚ} (hq : (q:ℝ) = scalar e t m) :
    Fits b Y e t m ((runJobs hn Y e).data.width b q) := by
  intro i hi p hp
  obtain ⟨ha,hz,_⟩ := (Finset.mem_filter.mp e.property).2
  exact free_cut hn hy ha hz hp _ q (by rw [hq]; exact h.suffix hn hi) b

theorem inner (h : SegmentData Y e t m) {b : ℕ} {w : Fin n → ℚ}
    (hw : Fits b Y e t m w) :
    List.Forall₂ (Matches (real Y) b) m
      ((GridPath.inner b Y e.val.1 e.val.2.1 w e.val.2.2).map (LossBits.decode (scale b Y))) := by
  rw [← h.valid.2.1]
  apply inner_match
  intro i hi
  have hp := h.valid.2.2.1
  have hpair := List.isChain_iff_pairwise.mp ((List.isChain_map Prod.snd).mpr hp)
  simp only [List.map_cons,List.map_append] at hpair
  have hs := count_span (i := t.2) (l := m.map Prod.snd) (j := e.val.2.1.2) hpair
  rw [List.length_map] at hs
  have hz := (valid_counts (Finset.mem_filter.mp e.property).2.2.2.2).2.1
  have hm : m[i] ∈ t :: (m ++ [knot e.val.2.1]) := by simp
  have ht := (List.pairwise_cons.mp hpair).1 m[i].2
    (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi)))
  have hc := hw (i+1) (by omega)
  have he : point t m (knot e.val.2.1) (i+1) = m[i] := by
    change (m ++ [knot e.val.2.1]).getD i _ = _
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi]
  rw [he] at hc
  exact ⟨by omega,hc (h.valid.locus _ hm)⟩

end SegmentData
end LinearZero.GridPath
