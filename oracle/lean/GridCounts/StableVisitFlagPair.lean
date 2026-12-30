module
public import GridCounts.StableVisitFlag
import Mathlib.Tactic

/-! # Two guard times in each selected block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Only the extreme starts of a selected block occur in the subsequence.
The endpoints of the window cannot add a third guard.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {k l r j m P i : ℕ} {u D K L : ℝ} {x y : ℕ → ℝ} {I : Finset ℕ}
    {f : Fin l → Fin k} {g : Fin r → Fin k}

def visitFlagPair (u D : ℝ) (f : Fin l → Fin k) (x : ℕ → ℝ) (j i : ℕ) : Prop :=
  ∃ a c, visitFlagGuards u D f i = {a,c} ∧ a < c ∧
    x (visitFirst D 1 0 x j i) = visitTime u a ∧ x (visitLast D 1 0 x j i) = visitTime u c

theorem visitFlagPair.nonempty (h : visitFlagPair u D f x j i) :
    (visitFlagGuards u D f i).Nonempty := by
  obtain ⟨a,c,he,_⟩ := h
  simp [he]

theorem Route.visit_flag_pair (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (hu : 0 < u) {σ : ℕ → ℕ} {U : Finset ℕ}
    (hs : U ⊆ range (j+1)) (hσ : σ 0 = 0)
    (hm : ∀ n, n ∈ U ↔ ∃ h ≤ l, σ h = n)
    (hd : ∀ h ≤ l, x (σ h) = decodeWidth u f h)
    (hc : (visitCore D 1 0 x j y m i).Nonempty)
    (h₀ : visitBlock D 1 0 0 ≠ i) (hL : visitBlock D 1 0 (u*k) ≠ i)
    (he : visitFirst D 1 0 x j i ∈ U ∧ visitLast D 1 0 x j i ∈ U)
    (hn : ∀ n ∈ U, n < j → visitBlock D 1 0 (x n) = i →
      n = visitFirst D 1 0 x j i ∨ n = visitLast D 1 0 x j i) :
    visitFlagPair u D f x j i := by
  obtain ⟨_,_,_,h⟩ := hx.visit_core_anchors hu (I:={i})
    (fun w hw => (mem_singleton.mp hw).symm ▸ hc) (fun w hw => (mem_singleton.mp hw).symm ▸ h₀)
  obtain ⟨a,c,_,hac,ha,hc'⟩ := h i (mem_singleton_self i)
  obtain ⟨_,_,ha',hc''⟩ := hx.visit_core_span hc
  have mem {n} {w : Fin k} (hu' : n ∈ U) (hi : visitBlock D 1 0 (x n) = i)
      (he' : x n = visitTime u w) : w ∈ visitFlagGuards u D f i := by
    obtain ⟨s,hl,rfl⟩ := (hm _).mp hu'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by rwa [← he']⟩
    cases s with
    | zero => rw [hσ,hx.left] at hi; exact (h₀ hi).elim
    | succ s => exact ⟨s,hl,(hd _ hl).symm.trans he'⟩
  refine ⟨a,c,?_,hac,ha,hc'⟩
  ext w
  constructor
  · intro hw
    obtain ⟨hp,hi⟩ := mem_filter.mp hw
    obtain ⟨s,hl,hh⟩ := (mem_filter.mp hp).2
    have hw' : x (σ (s+1)) = visitTime u w := (hd _ hl).trans hh
    rw [← hw'] at hi
    have hu' := (hm _).mpr ⟨s+1,hl,rfl⟩
    have hj := Nat.le_of_lt_succ (mem_range.mp (hs hu'))
    have hj' := hj.lt_of_ne fun he' => hL (by rwa [he',hx.right] at hi)
    rw [mem_insert,mem_singleton]
    rcases hn _ hu' hj' hi with hl'|hl' <;> rw [hl'] at hw'
    · exact .inl (visitTime_injective hu (hw'.symm.trans ha))
    exact .inr (visitTime_injective hu (hw'.symm.trans hc'))
  rw [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · exact mem he.1 ha' ha
  exact mem he.2 hc'' hc'

end OracleCount.GridCone
