module

public import LinearZero.RampAttach

/-! # Both cases for a positive initial cut -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath.SegmentData
open FreeCuts Adaptive Cone.Graph Rigid Set
open Scan.Q (real knot edges Mark)
open Scan.Q.Bits (common)

variable {n : ℕ} {Y : Fin n → ℚ} {t : Knot} {m v : List Knot} {e : ↥(edges Y)}

theorem origin_eq (h : SegmentData Y e t m) (ht : t.2 = 0) : e.val.1 = (0,0) :=
  Scan.Q.knot_injective (by rw [← h.valid.1,ite_eq_left ht,Scan.Q.knot_zero])

theorem first_eq (h : SegmentData Y e t m) (hn : 0 < n) (ht : t.2 = 0)
    (hit : ∃ i, real Y i = t.1) : (first hn Y : ℝ) = t.1 := by
  obtain ⟨i,hi⟩ := hit
  have le : first hn Y ≤ Y i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  apply le_antisymm
  · rw [← hi]
    unfold real; exact_mod_cast le
  obtain ⟨j,hj⟩ := first_mem hn Y
  rw [← hj]
  by_contra! hlt
  have hh := (h.valid.2.2.2.knots t (by simp)).1.1
  have pos : 0 < below (real Y) t.1 :=
    Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩⟩
  omega

theorem first_scalar (h : SegmentData Y e t m) (hn : 0 < n) (ht : t.2 = 0)
    (ho : IsOptimal ramp (real Y) ((0,0) :: t :: (m ++ knot e.val.2.1 :: v)))
    (hf : ∀ i, real Y i ≠ t.1) :
    ((2*(runJobs hn Y e).data.p ⟨0,hn⟩ : ℚ):ℝ) = scalar e t m := by
  have rule (p : Knot) (l : List Knot)
      (hp : IsOptimal ramp (real Y) ([(0,0)] ++ t :: p :: l)) :
      2*((p.2:ℝ)/n - (t.2:ℝ)/n) = height n t p ^ 2 := by
    obtain ⟨h0,lt,h1,_⟩ := step hp.1
    have ho' : IsOptimal ramp (real Y) ([] ++ (0,0) :: t :: p :: l) := hp
    obtain ⟨_,lt',h1',_⟩ := step ho'.1
    have hz := force_zero ramp_density hn ho'
      (ramp_continuousOn.continuousAt (Icc_mem_nhds lt' (lt.trans_le h1))) hf
    rw [force,edge_left h0 lt h1,edge_right le_rfl lt' h1',height_empty (a := (0,0)) (b := t) ht.symm] at hz
    linarith [height_mul hn lt]
  obtain ⟨hm,hb,eq⟩ := h.data hn
  have he : 2*(((point t m (knot e.val.2.1) 1).2:ℝ)/n - (t.2:ℝ)/n) = scalar e t m := by
    cases m <;> exact rule _ _ ho
  rw [eq,← he]
  have hle := hm (show 0 ≤ 1 by decide)
  change t.2 ≤ (point t m (knot e.val.2.1) 1).2 at hle
  simp only [runData,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,
    Nat.zero_add,Nat.cast_sub hle,sub_div,cumulative,point_zero]

theorem pinned (h : SegmentData Y e t m) (hn : 0 < n) (hy : spaced Y 0) (b : ℕ)
    (ht : t.2 = 0) (hp : 0 < t.1) (hit : ∃ i, real Y i = t.1) :
    Reaches hn b Y ((0,0) :: t :: (m ++ [knot e.val.2.1])) (knot e.val.2.1) := by
  let x := first hn Y
  let z := e.val.2.1.1
  let j := runJobs hn Y e
  have he : (x:ℝ) = t.1 := h.first_eq hn ht hit
  have hx : 0 < x := by exact_mod_cast (show (0:ℝ) < x by rwa [he])
  have hz : x < z := by
    have hc := h.valid.2.2.2.chain.imp (fun _ _ h => h.1)
    have hc' := List.isChain_iff_pairwise.mp ((List.isChain_map Prod.fst).mpr hc)
    have hl : t.1 < (knot e.val.2.1).1 := (List.pairwise_cons.mp hc').1 _ (by simp)
    exact_mod_cast (show (x:ℝ) < (z:ℝ) by rw [he]; exact hl)
  have hu : z ≤ 1 := by
    have hy' := (h.valid.2.2.2.knots (knot e.val.2.1) (by simp)).2.2
    exact_mod_cast (show (z:ℝ) ≤ 1 from hy')
  have ha := h.origin_eq ht
  have hs : e.val.1.2 = 0 := by rw [ha]
  have hg : place b Y e.val (some x) (j.data.widths b (z-x)) ∈ proposals hn b Y e := by
    simp only [proposals,hs,ite_true,secondJobs]
    rw [dite_eq_left (show 0 ≤ first hn Y ∧ first hn Y < e.val.2.1.1 ∧ e.val.2.1.1 ≤ 1 from
      ⟨hx.le,hz,hu⟩)]
    simp [x,z,j,show 0 < first hn Y from hx,show first hn Y < e.val.2.1.1 from hz]
  have hr : Reaches hn b Y [(0,0)] (knot e.val.1) := by rw [ha,Scan.Q.knot_zero]; exact root_reaches hn hy b
  apply h.extend (T := t :: m) hr hg
  have hd := scale_pos b Y
  have hg' : x.den ∣ common Y := by
    obtain ⟨i,hi⟩ := first_mem hn Y
    unfold x
    rw [← hi]
    exact Finset.dvd_lcm (Finset.mem_univ _)
  have hu' := (tick_exact hd hx.le (dvd_mul_of_dvd_right hg' _)).trans he
  have htick : 0 < tick (scale b Y) x := by
    by_contra! he'
    rw [Nat.eq_zero_of_le_zero he'] at hu'
    simp at hu'; exact hp.ne hu'
  have hmid : (place b Y e.val (some x) (j.data.widths b (z-x))).mid =
      (tick (scale b Y) x,0) :: GridPath.inner b Y e.val.1 e.val.2.1 (j.data.widths b (z-x)) e.val.2.2 := by
    simp [place,hs,htick,GridPath.inner,cut]
  rw [hmid,List.map_cons,show LossBits.decode (scale b Y) (tick (scale b Y) x,0) = t from Prod.ext hu' ht.symm]
  exact .cons (fixed_match b (h.valid.2.2.2.knots t (by simp)).1)
    (h.inner (h.anchored hn hy b (L := z-x) (by rw [Rat.cast_sub,he])))

theorem initial (h : SegmentData Y e t m) (hn : 0 < n) (hy : spaced Y 0) (b : ℕ)
    (ht : t.2 = 0)
    (ho : IsOptimal ramp (real Y) ((0,0) :: t :: (m ++ knot e.val.2.1 :: v))) :
    Reaches hn b Y ((0,0) :: t :: (m ++ [knot e.val.2.1])) (knot e.val.2.1) := by
  have hp : 0 < t.1 := (List.isChain_cons_cons.mp ho.1.chain).1.1
  by_cases hit : ∃ i, real Y i = t.1
  · exact h.pinned hn hy b ht hp hit
  let j := runJobs hn Y e
  let q := 2*j.data.p ⟨0,hn⟩
  let w := j.data.width b q
  have hw : Fits b Y e t m w := h.stationary hn hy b
    (h.first_scalar hn ht ho (fun i hi => hit ⟨i,hi⟩))
  have ha := h.origin_eq ht
  have hz : e.val.1.2 = 0 := by rw [ha]
  have hg : place b Y e.val none w ∈ proposals hn b Y e := by
    simp only [proposals,hz,ite_true]
    split <;> simp [w,q,j]
  have hr : Reaches hn b Y [(0,0)] (knot e.val.1) := by rw [ha,Scan.Q.knot_zero]; exact root_reaches hn hy b
  apply h.extend (T := t :: m) hr hg
  have hmid : (place b Y e.val none w).mid =
      (max 1 (cut b Y e.val.1 e.val.2.1 w 0 0),0) :: GridPath.inner b Y e.val.1 e.val.2.1 w e.val.2.2 := by
    simp [place,hz,GridPath.inner,cut]
  rw [hmid,List.map_cons]
  have hu := hw 0 (Nat.zero_le _) (h.valid.locus t (by simp))
  rw [point_zero,ht] at hu
  have hm := free_start_match hn hy hp hu
  rw [show (t.1,0) = t from Prod.ext rfl ht.symm] at hm
  exact .cons hm (h.inner hw)

end LinearZero.GridPath.SegmentData
