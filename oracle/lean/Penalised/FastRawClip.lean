module
public import Penalised.FastRawLattice
public import Penalised.FastShapeSparse
public import Penalised.FastEventRaw
import Mathlib.Tactic

/-! Intersect a lattice tile with the closed slope before applying the
sparse tile estimate. This keeps endpoint contacts while requiring
a Lipschitz bound only on that slope. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawClip
open Real Set EventPhase RawLattice Classical

def active (h τ s p q : ℝ) :=
  (grid h τ).filter (Meets h τ s p q)

def a (h τ s p : ℝ) (k : ℤ) := max p (origin h τ s k)

def b (h τ s q : ℝ) (k : ℤ) := min q (origin h τ s k+h*τ)

variable {h τ s p q B x T L : ℝ} {k : ℤ} {I : Set ℝ} {f : ℝ → ℝ}

@[simp] theorem mem_active : k ∈ active h τ s p q ↔ k ∈ grid h τ ∧ Meets h τ s p q k :=
  Finset.mem_filter

theorem active_card (hh : 0 < h) (ht : 0 < τ) (s p q : ℝ) :
    ((active h τ s p q).card:ℝ) ≤ 1/(h*τ)+3 :=
  (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans (grid_card hh ht)

theorem eligible_subset (hh : 0 < h) (ht : 0 < τ) (hB : 0 ≤ B) (s p q : ℝ) :
    eligible h τ s p q B ⊆ active h τ s p q := by
  intro k hk
  obtain ⟨hg,he⟩ := mem_eligible.mp hk
  obtain ⟨x,hx⟩ := exists_between (lt_add_of_pos_right (origin h τ s k) (mul_pos hh ht))
  exact mem_active.mpr ⟨hg,x,he.tile hh hB (Ioo_subset_Icc_self hx),hx⟩

theorem boundary_subset (h τ s p q B : ℝ) : RawLattice.boundary h τ s p q B ⊆ active h τ s p q :=
  fun _ hk => mem_active.mpr ⟨(mem_boundary.mp hk).1,(mem_boundary.mp hk).2.1⟩

theorem sdiff (h τ s p q B : ℝ) :
    active h τ s p q \ eligible h τ s p q B = RawLattice.boundary h τ s p q B := by
  ext k
  simp only [Finset.mem_sdiff,mem_active,mem_eligible,mem_boundary]
  tauto

theorem mem_clip (hx : x ∈ Icc p q) (hi : x ∈ Ioo (origin h τ s k) (origin h τ s k+h*τ)) :
    x ∈ Icc (a h τ s p k) (b h τ s q k) :=
  ⟨max_le hx.1 hi.1.le,le_min hx.2 hi.2.le⟩

theorem mem_of_local (hh : 0 < h) (hI : I ⊆ Ioo 0 τ) (hx : x ∈ Icc p q)
    (hi : (x-origin h τ s k)/h ∈ I) : x ∈ Icc (a h τ s p k) (b h τ s q k) :=
  mem_clip hx (EventPhase.inside hh hI hi)

theorem active_of_local (hh : 0 < h) (ht : 0 < τ) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hs : s ∈ Ico 0 (h*τ)) (hI : I ⊆ Ioo 0 τ) (hx : x ∈ Icc p q)
    (hi : (x-origin h τ s k)/h ∈ I) : k ∈ active h τ s p q :=
  mem_active.mpr ⟨mem_grid hh ht hI (Icc_subset_Icc hp hq hx) hs hi,
    x,hx,EventPhase.inside hh hI hi⟩

theorem clip_subset (h τ s p q : ℝ) (k : ℤ) :
    Icc (a h τ s p k) (b h τ s q k) ⊆ Icc p q :=
  Icc_subset_Icc (le_max_left ..) (min_le_left ..)

theorem width (h τ s p q : ℝ) (k : ℤ) : b h τ s q k - a h τ s p k ≤ h*τ := by
  exact (sub_le_sub (min_le_right ..) (le_max_right ..)).trans_eq (add_sub_cancel_left ..)

theorem nonempty (hk : k ∈ active h τ s p q) : a h τ s p k ≤ b h τ s q k := by
  obtain ⟨x,hx,hi⟩ := (mem_active.mp hk).2
  exact (mem_clip hx hi).1.trans (mem_clip hx hi).2

theorem eligible_eq (he : Eligible h τ s p q B k) (hh : 0 < h) (hB : 0 ≤ B) :
    a h τ s p k = origin h τ s k ∧ b h τ s q k = origin h τ s k+h*τ :=
  ⟨max_eq_right ((le_add_of_nonneg_right (mul_nonneg hB hh.le)).trans he.1),
    min_eq_right ((le_add_of_nonneg_right (mul_nonneg hB hh.le)).trans he.2)⟩

/-- The proof of disjointness works for any subfamily. In particular
it handles the boundary alone, or any set of bad tiles. -/
theorem tiles_on (hh : 0 < h) (ht : 0 < τ) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hL : τ ≤ L^3) (hT : 0 ≤ T)
    (hf : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |f x-f y| ≤ T*|x-y|) (s : ℝ) (J : Finset ℤ) :
    ShapeSparse.Tiles f J (a h τ s p) (b h τ s q) h L τ (T*τ) := by
  have sep {i j : ℤ} (hij : i < j) : b h τ s q i ≤ a h τ s p j :=
    (min_le_right ..).trans ((origin_le hh ht s hij).trans (le_max_right ..))
  refine ⟨?_,fun _ _ => hp.trans (le_max_left ..),fun _ _ => (min_le_left ..).trans hq,
    fun k _ => (width h τ s p q k).trans (mul_le_mul_of_nonneg_left hL hh.le),?_⟩
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hi hj
    rcases hij.lt_or_gt with h|h
    · exact hi.2.not_ge ((sep h).trans hj.1)
    · exact hj.2.not_ge ((sep h).trans hi.1)
  intro k _
  refine .inl ⟨(width h τ s p q k).trans_eq (mul_comm ..),?_⟩
  intro x hx y hy
  have hxy : |x-y| ≤ h*τ := by
    apply abs_sub_le_iff.mpr
    exact ⟨(sub_le_sub hx.2 hy.1).trans (width ..),(sub_le_sub hy.2 hx.1).trans (width ..)⟩
  exact (hf x (clip_subset _ _ _ _ _ _ hx) y (clip_subset _ _ _ _ _ _ hy)).trans
    ((mul_le_mul_of_nonneg_left hxy hT).trans_eq (by ring))

theorem tiles (hh : 0 < h) (ht : 0 < τ) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hL : τ ≤ L^3) (hT : 0 ≤ T)
    (hf : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, |f x-f y| ≤ T*|x-y|) (s : ℝ) :
    ShapeSparse.Tiles f (active h τ s p q) (a h τ s p) (b h τ s q) h L τ (T*τ) :=
  tiles_on hh ht hp hq hL hT hf s _

/-- Both endpoint conventions for raw counts result in a closed contact
with the clipped tile, including a bin extending off the slope. -/
theorem meeting {D : Bins} {e : ℝ × ℝ} {mark : Bool} {J : Finset ℤ}
    (hd : FreePartition D) (he : e ∈ D) (hk : k ∈ J)
    (hx : EventRaw.point mark e ∈ Icc (a h τ s p k) (b h τ s q k)) :
    e ∈ ShapePacking.meeting D J (a h τ s p) (b h τ s q) := by
  have h := (hd.proper e he).2.1.le
  refine Finset.mem_filter.mpr ⟨he,k,hk,?_⟩
  cases mark
  · exact ⟨h.trans hx.2,hx.1⟩
  · exact ⟨hx.2,hx.1.trans h⟩

end OracleCount.Penalised.Extreme.Fast.RawClip
