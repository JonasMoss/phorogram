module

public import LinearZero.RampEdgeCoverage

/-! # Extending a matching path by a proposed run -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath
open FreeCuts Adaptive Cone.Graph LossBits
open Scan.Q (real knot edges Mark vertices)

variable {n b D : ℕ} {Y : Fin n → ℚ} {t : Knot} {m P : List Knot} {hn : 0 < n}
  {e : ↥(edges Y)}

def Reaches (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) (P : List Knot) (t : Knot) :=
  ∃ r, Walk (generate hn b Y) r ∧ decode (scale b Y) r.last = t ∧
    List.Forall₂ (Matches (real Y) b) P (r.knots.map (decode (scale b Y)))

theorem decode_inj (hd : 0 < D) : Function.Injective (decode D) := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  simp [decode,div_left_inj₀ (by positivity : (D:ℝ) ≠ 0)]

theorem fixed_match (b : ℕ) (h : t ∈ Rigid.allowed (real Y)) : Matches (real Y) b t t :=
  ⟨⟨rfl,by simp only [sub_self,abs_zero]; unfold Approx.mesh; positivity⟩,h,
    fun _ => ⟨id,id⟩⟩

theorem root_reaches (hn : 0 < n) (hy : spaced Y 0) (b : ℕ) :
    Reaches hn b Y [(0,0)] (0,0) := by
  have h : decode (scale b Y) (0,0) = (0,0) := by simp [decode]
  refine ⟨start,.root,h,?_⟩
  change List.Forall₂ _ _ [decode (scale b Y) (0,0)]
  rw [h]
  exact .cons (fixed_match b (Table.origin (spaced_zero.mp hy).1)) .nil

theorem join_match {X : Fin n → ℝ} {A B C E : List Knot}
    (h : List.Forall₂ (Matches X b) A B) (g : List.Forall₂ (Matches X b) C E) :
    List.Forall₂ (Matches X b) (A ++ C) (B ++ E) := by
  induction h with
  | nil => exact g
  | cons hp _ ih => exact .cons hp ih

namespace SegmentData

theorem extend (h : SegmentData Y e t m) {T : List Knot}
    (hr : Reaches hn b Y P (knot e.val.1))
    {l : Option ℚ} {w : Fin n → ℚ}
    (hg : place b Y e.val l w ∈ proposals hn b Y e)
    (hm : List.Forall₂ (Matches (real Y) b) T
      ((place b Y e.val l w).mid.map (decode (scale b Y)))) :
    Reaches hn b Y (P ++ (T ++ [knot e.val.2.1])) (knot e.val.2.1) := by
  obtain ⟨r,hw,he,hp⟩ := hr
  let a := place b Y e.val l w
  have hd := scale_pos b Y
  obtain ⟨hs,hz,_⟩ := (Finset.mem_filter.mp e.property).2
  have h0 : 0 ≤ e.val.1.1 := by
    have ht := (h.valid.2.2.2.knots t (by simp)).2.1
    have hh := h.valid.1
    have : 0 ≤ (knot e.val.1).1 := by rw [← hh]; split <;> simp [ht]
    exact_mod_cast (show 0 ≤ (e.val.1.1:ℝ) from this)
  have hk := h.valid.2.2.2.knots (knot e.val.2.1) (by simp)
  have h1 : 0 ≤ e.val.2.1.1 := by exact_mod_cast (show 0 ≤ (e.val.2.1.1:ℝ) from hk.2.1)
  have src : r.last = a.src := by
    apply decode_inj hd
    rw [he]
    exact Prod.ext (tick_exact hd h0 (dvd_mul_of_dvd_right (vertex_grid hs) _)).symm rfl
  have dst : decode (scale b Y) a.dst = knot e.val.2.1 :=
    Prod.ext (tick_exact hd h1 (dvd_mul_of_dvd_right (vertex_grid hz) _)) rfl
  have mem : a ∈ generate hn b Y := List.mem_flatMap.mpr ⟨e,edgeList_mem e,hg⟩
  refine ⟨push r a,.step hw mem src,dst,?_⟩
  have eq : (push r a).knots = r.knots ++ (a.mid ++ [a.dst]) := List.append_assoc ..
  rw [eq,List.map_append,List.map_append,List.map_singleton,dst]
  exact join_match hp (join_match hm (.cons (fixed_match b hk.1) .nil))

theorem fixed (h : SegmentData Y e t m) (hy : spaced Y 0)
    (ht : t = knot e.val.1) (hr : Reaches hn b Y P t) :
    Reaches hn b Y (P ++ (m ++ [knot e.val.2.1])) (knot e.val.2.1) := by
  let j := runJobs hn Y e
  have hl : (j.len:ℝ) = (e.val.2.1.1:ℝ) - t.1 := by
    change ((e.val.2.1.1 - e.val.1.1 : ℚ):ℝ) = _
    rw [Rat.cast_sub,ht]; rfl
  have hg : place b Y e.val (some e.val.1.1) (j.data.widths b j.len) ∈ proposals hn b Y e := by
    unfold proposals
    dsimp only
    split_ifs <;> simp [j]
  apply h.extend (ht ▸ hr) hg
  have he : ¬ (e.val.1.2 = 0 ∧ 0 < tick (scale b Y) e.val.1.1) := by
    rintro ⟨hz,hp⟩
    have ht0 : t.2 = 0 := h.valid.count.trans hz
    have hs : e.val.1 = (0,0) := Scan.Q.knot_injective (by
      rw [← h.valid.1,ite_eq_left ht0,Scan.Q.knot_zero])
    simp [hs,tick] at hp
  simpa only [place,ite_eq_right he,List.nil_append,GridPath.inner,cut] using
    h.inner (h.anchored hn hy b hl)

end SegmentData
end LinearZero.GridPath
