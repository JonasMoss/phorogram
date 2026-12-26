module
public import Penalised.Template
import Mathlib.Tactic

/-! Cuts at positive distance less than two have no intervening cut. -/

@[expose] public section
namespace OracleCount.Penalised.Local

private theorem later_cut {L R a x : ℝ} {left tail : List Bin}
    (hl : Tiles L a left) (h : a < x) (hx : HasCut L R x (left ++ tail)) :
    HasCut a R x tail := by
  induction hl with
  | nil => exact hx
  | @cons i j k l hi hj ih =>
    obtain ⟨u,v,hu,hv,he⟩ := hx
    cases hu with
    | nil => linarith [hj.ordered]
    | cons hw ht =>
      simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨_,rfl⟩,he⟩ := he
      exact ih h ⟨_,_,ht,hv,he⟩

private theorem short_cut {a x R : ℝ} {l : List Bin}
    (h : a < x) (hd : x < a+2) (hx : HasCut a R x l) :
    ∃ k, l = (a,x)::k ∧ Tiles x R k := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hx
  cases hu with
  | nil => exact (lt_irrefl _ h).elim
  | cons hw ht =>
    cases ht with
    | nil => exact ⟨_,rfl,hv⟩
    | cons hw' ht' => linarith [ht'.ordered]

theorem three_consecutive {L R c r : ℝ} {l : List Bin} (hl : Tiles L R l)
    (hr : r ≤ 1/32)
    (hh : ∀ z : ℝ, z = c-3/2 ∨ z = c ∨ z = c+3/2 →
      ∃ t, |t-z| ≤ r ∧ HasCut L R t l) :
    ∃ (a x b : ℝ) (left right : List Bin),
      |a-(c-3/2)| ≤ r ∧ |x-c| ≤ r ∧ |b-(c+3/2)| ≤ r ∧
      Tiles L a left ∧ Tiles b R right ∧ l = left ++ [(a,x),(x,b)] ++ right := by
  obtain ⟨a,ha,left,k,hL,hk,rfl⟩ := hh _ (.inl rfl)
  obtain ⟨x,hx,hx'⟩ := hh _ (.inr (.inl rfl))
  obtain ⟨b,hb,hb'⟩ := hh _ (.inr (.inr rfl))
  have ha' := abs_le.mp ha
  have hx₀ := abs_le.mp hx
  have hb₀ := abs_le.mp hb
  have hax : a < x := by linarith
  have hxb : x < b := by linarith
  have hbk := later_cut hL (hax.trans hxb) hb'
  obtain ⟨j,rfl,hj⟩ := short_cut hax (by linarith) (later_cut hL hax hx')
  cases hk with
  | cons hw _ =>
    have ht : Tiles a x [(a,x)] := .cons hw (.nil _)
    obtain ⟨right,rfl,hR⟩ := short_cut hxb (by linarith) (later_cut (tail := j) ht hxb hbk)
    exact ⟨a,x,b,left,right,ha,hx,hb,hL,hR,by simp⟩

end OracleCount.Penalised.Local
