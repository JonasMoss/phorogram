module
public import GridCounts.MixBlock
public import GridCounts.LongTiling
import Mathlib.Tactic

/-! # Covering steep and flat pieces

For oracle/notes/ratio-one-general.md, §§2–3. The same two end
intervals work for both types. A piece too short to leave a flat
interval above the cutoff is covered by its ends alone.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
namespace CoverBlock

variable {n : ℕ} {T G a δ ζ R d l b r : ℝ} {f : ℝ → ℝ}

def ends (l r ζ : ℝ) : Fin 2 → ℝ × ℝ :=
  ![(l,min r (l+3*ζ)),(max l (r-3*ζ),r)]

theorem ends_short (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) (hz : 0 < ζ) :
    ∀ i, 0 ≤ (ends l r ζ i).1 ∧ (ends l r ζ i).1 ≤ (ends l r ζ i).2 ∧
      (ends l r ζ i).2 ≤ 1 ∧ (ends l r ζ i).2-(ends l r ζ i).1 ≤ 3*ζ := by
  intro i
  fin_cases i
  · change 0 ≤ l ∧ l ≤ min r (l+3*ζ) ∧ min r (l+3*ζ) ≤ 1 ∧ min r (l+3*ζ)-l ≤ 3*ζ
    exact ⟨hl,le_min hlr (by linarith),(min_le_left _ _).trans hr,
      by linarith [min_le_right r (l+3*ζ)]⟩
  · change 0 ≤ max l (r-3*ζ) ∧ max l (r-3*ζ) ≤ r ∧ r ≤ 1 ∧ r-max l (r-3*ζ) ≤ 3*ζ
    exact ⟨hl.trans (le_max_left _ _),max_le hlr (by linarith),hr,
      by linarith [le_max_right l (r-3*ζ)]⟩

theorem ends_cover {t : ℝ} (ht : t ∈ Icc l r) (ζ : ℝ) :
    (∃ i, t ∈ Icc (ends l r ζ i).1 (ends l r ζ i).2) ∨ t ∈ Icc (l+3*ζ) (r-3*ζ) := by
  by_cases h : t ≤ l+3*ζ
  · exact .inl ⟨0,ht.1,le_min ht.2 h⟩
  by_cases h' : r-3*ζ ≤ t
  · exact .inl ⟨1,max_le ht.1 h',ht.2⟩
  exact .inr ⟨le_of_not_ge h,le_of_not_ge h'⟩

theorem of_steep (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) (hz : 0 < ζ)
    (hg : 1/G ≤ ζ) (hd : d ≤ ζ) (w : SteepTiling n T G a δ ζ R d l r f) :
    ∃ v : CoverBlock n T G a δ ζ R d l r f, v.m = 2 ∧ v.k = w.k ∧ v.p = 0 := by
  refine ⟨⟨w.k,2,0,w.W,ends l r ζ,Fin.elim0,w.ordered,?_,ends_short hl hr hlr hz,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩,rfl,rfl,rfl⟩
  · intro i
    obtain ⟨hx,hy⟩ := w.inside i
    exact ⟨by linarith,by linarith,w.guard i,w.width i,w.buffer i⟩
  · intro t ht
    rcases ends_cover ht ζ with he|⟨hx,hy⟩
    · exact .inr (.inl he)
    exact .inl (mem_iUnion.mp (w.cover ⟨by linarith,by linarith⟩))

theorem of_flat (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) (hz : 0 < ζ) (ht : 0 < T)
    (hc : flatLength δ ≤ ζ*T) (hf : BoundedSlope l r (2*δ) f) :
    ∃ v : CoverBlock n T G a δ ζ R d l r f, v.m = 2 ∧ v.k = 0 ∧ (3*ζ ≤ r-l → v.p = 1) := by
  by_cases h : 3*ζ ≤ r-l
  · refine ⟨⟨0,2,1,Fin.elim0,ends l r ζ,fun _ => (l+ζ,r-ζ),fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,ends_short hl hr hlr hz,?_,?_,?_⟩,rfl,rfl,fun _ => rfl⟩
    · intro i j hij
      omega
    · intro _
      have hw := hc.trans (mul_le_mul_of_nonneg_right (show ζ ≤ r-ζ-(l+ζ) by linarith) ht.le)
      rw [mul_comm _ T] at hw
      exact ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,
        hw,hf.restrict (by dsimp; linarith) (by dsimp; linarith)⟩
    · intro t ht'
      right
      rcases ends_cover ht' ζ with he|⟨hx,hy⟩
      · exact .inl he
      exact .inr ⟨0,by dsimp; linarith,by dsimp; linarith⟩
  · refine ⟨⟨0,2,0,Fin.elim0,ends l r ζ,Fin.elim0,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,ends_short hl hr hlr hz,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,?_⟩,rfl,rfl,fun he => (h he).elim⟩
    intro t ht'
    exact .inr (.inl ⟨0,ht'.1,le_min ht'.2 (by linarith [ht'.2])⟩)

end CoverBlock
end OracleCount.GridCone
