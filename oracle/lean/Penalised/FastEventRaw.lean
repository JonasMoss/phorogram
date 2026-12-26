module
public import Penalised.FastEventMeas
public import Penalised.FastOuterTile
import Mathlib.Tactic

/-! Raw counts charge each short at its left endpoint and each long
at its right endpoint, omitting the right end of the domain. On a
successful tile these counts are exactly zero or one. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EventRaw
open Set Real ShapeInterface OuterTile Classical

def keep (mark : Bool) (d : ℝ) (e : ℝ × ℝ) :=
  if mark then e.2-e.1 ≤ d else d < e.2-e.1 ∧ e.2 < 1

def point (mark : Bool) (e : ℝ × ℝ) := if mark then e.1 else e.2

open Classical in
def bins (D : Bins) (d : ℝ) (mark : Bool) (y h : ℝ) (I : Set ℝ) :=
  D.filter fun e => keep mark d e ∧ (point mark e-y)/h ∈ I

def event {n : ℕ} (fit : (Fin n → ℝ) → Bins) (d : ℝ) (mark : Bool) (y h : ℝ) (I : Set ℝ) :=
  if mark then EventMeas.marks fit d y h I else EventMeas.cuts fit d y h I

variable {n : ℕ} {X : Fin n → ℝ} {D : Bins} {f g : ℝ → ℝ}
  {w y h τ ρ α z v L η δ B p q b U M P C : ℝ} {mark : Bool}
  {e e' : ℝ × ℝ} {I : Set ℝ} {fit : (Fin n → ℝ) → Bins}

variable (S : Site f g X D w y h τ ρ α z v L η δ B p q b U M P C)
include S

theorem recover (hs : I ⊆ Icc 0 τ) (he : e ∈ bins D (h/L^6) mark y h I) :
    let t := point mark e
    t ∈ Icc y (y+τ*h) ∧ ∃ l u r, Cut D (h/L^6) l t u r ∧
      e = (if mark then (t,u) else (l,t)) ∧ (mark = true → u ≠ t) := by
  obtain ⟨heD,hkeep,hmem⟩ := Finset.mem_filter.mp he
  have hh := S.setup.calibrated.pos
  intro t
  have ht : t ∈ Icc y (y+τ*h) := by
    have hm : (t-y)/h ∈ Icc 0 τ := hs hmem
    exact ⟨by linarith only [(le_div_iff₀ hh).mp hm.1],
      by linarith only [(div_le_iff₀ hh).mp hm.2]⟩
  have hl : p ≤ t-32*(B*h) := by linarith only [ht.1,S.before]
  have hr : t+32*(B*h) ≤ q := by linarith only [ht.2,S.after]
  refine ⟨ht,?_⟩
  unfold t at hl hr ⊢
  cases mark <;> simp only [point,keep,Bool.false_eq_true,ite_false,ite_true] at hkeep hl hr ⊢
  · obtain ⟨u,r,hc⟩ := of_long S.fit.valid.1 S.shape S.setup.right S.cut
      (mul_pos S.radius hh) heD hkeep.1 hl hr
    exact ⟨_,_,_,hc,rfl,fun h => False.elim h⟩
  obtain ⟨l,r,hc⟩ := of_short S.fit.valid.1 S.shape S.cut heD hkeep hl hr
  exact ⟨_,_,_,hc,rfl,fun _ => (S.fit.valid.1.proper _ heD).2.1.ne'⟩

theorem unique (hs : I ⊆ Icc 0 τ)
    (he : e ∈ bins D (h/L^6) mark y h I) (he' : e' ∈ bins D (h/L^6) mark y h I) :
    e = e' := by
  obtain ⟨ht,l,u,r,c,hm,_⟩ := recover S hs he
  obtain ⟨ht',l',u',r',c',hm',_⟩ := recover S hs he'
  have hh := S.setup.calibrated.pos
  obtain ⟨heq,rfl,rfl,rfl⟩ := unique_tile S.fit.valid.1 S.spacing hh
    (by linarith only [S.tight,S.short,S.tol] : τ < ρ-η)
    (by linarith only [S.left,mul_pos S.tol hh] : p ≤ y-P*h)
    (by linarith only [S.right,mul_pos S.tol hh]) c c' ht ht'
  rw [heq] at hm
  exact hm.trans hm'.symm

theorem count (hs : I ⊆ Icc 0 τ) :
    (bins D (h/L^6) mark y h I).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ he _ he' => unique S hs he he'

theorem occurs (hs : I ⊆ Icc 0 τ) (hD : fit X = D) :
    X ∈ event fit (h/L^6) mark y h I ↔ (bins D (h/L^6) mark y h I).Nonempty := by
  have hh := S.setup.calibrated.pos
  have ht (t : ℝ) : (y+h*t-y)/h = t := by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne']
  constructor
  · cases mark
    · rintro ⟨t,hmem,l,u,r,hc⟩
      rw [hD] at hc
      refine ⟨(l,y+h*t),Finset.mem_filter.mpr ⟨hc.1,⟨hc.2.2.1,?_⟩,?_⟩⟩
      · obtain ⟨_,h₁,h₂⟩ := hc.ordered S.fit.valid.1
        exact (h₁.trans_lt h₂).trans_le (S.fit.valid.1.proper _ hc.2.1).2.2
      · simpa only [point,Bool.false_eq_true,ite_false,ht] using hmem
    rintro ⟨t,hmem,l,u,r,hc,hu⟩
    rw [hD] at hc
    exact ⟨(y+h*t,u),Finset.mem_filter.mpr ⟨(hc.short hu).1,(hc.short hu).2,by
      simpa only [point,ite_true,ht] using hmem⟩⟩
  rintro ⟨e,he⟩
  obtain ⟨_,l,u,r,hc,_,hu⟩ := recover S hs he
  have hmem := (Finset.mem_filter.mp he).2.2
  rw [← hD] at hc
  have hpos := show y+h*((point mark e-y)/h) = point mark e by
    rw [mul_div_cancel₀ _ hh.ne',add_sub_cancel]
  cases mark
  · exact ⟨_,hmem,l,u,r,by rwa [hpos]⟩
  exact ⟨_,hmem,l,u,r,by rwa [hpos],by rw [hpos]; exact hu rfl⟩

theorem card_eq (hs : I ⊆ Icc 0 τ) (hD : fit X = D) :
    ((bins D (h/L^6) mark y h I).card:ℝ) =
      (event fit (h/L^6) mark y h I).indicator (fun _ => (1:ℝ)) X := by
  simp only [indicator,occurs S hs hD]
  split
  · rename_i hn
    have := (Finset.card_pos.mpr hn)
    have hb := count S (mark := mark) hs
    exact_mod_cast (show (bins D (h/L^6) mark y h I).card = 1 by omega)
  · rename_i hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,Nat.cast_zero]

end OracleCount.Penalised.Extreme.Fast.EventRaw
