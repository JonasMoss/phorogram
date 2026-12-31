import Greedy.RoundingNet
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Card

/-!
# Thinning preserves a prescribed seed and costs at most r in distance

Apply with the two support endpoints as the seed. The original grid and
the pool may have different assignments at positions where they intersect.
-/

namespace GreedyRounding

noncomputable section

variable (p : Params)

def Separated (S : Finset ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → p.r ≤ |y-x|

/-- A separated set in an interval has at most a fixed number of points. -/
theorem separated_card {S : Finset ℝ} {a b : ℝ} (hS : Separated p S) (hb : (S : Set ℝ) ⊆ Set.Icc a b) :
    S.card ≤ ⌊(b-a)/p.r⌋₊ + 1 := by
  have hr := p.hr
  rw [← Finset.card_range (⌊(b-a)/p.r⌋₊ + 1)]
  have hlt {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (h : x < y) :
      ⌊(x-a)/p.r⌋₊ < ⌊(y-a)/p.r⌋₊ := by
    have h1 := hS x hx y hy h.ne
    rw [abs_of_pos (sub_pos.mpr h)] at h1
    have h2 : 0 ≤ (x-a)/p.r := div_nonneg (sub_nonneg.mpr (hb hx).1) hr.le
    have h3 : (x-a)/p.r + 1 ≤ (y-a)/p.r := by
      rw [div_add_one hr.ne']; exact div_le_div_of_nonneg_right (by linarith) hr.le
    have h4 := Nat.floor_le_floor h3
    rw [Nat.floor_add_one h2] at h4
    exact h4
  refine Finset.card_le_card_of_injOn (fun x => ⌊(x-a)/p.r⌋₊) (fun x hx => ?_) fun x hx y hy h => ?_
  · refine Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)))
    exact div_le_div_of_nonneg_right (by linarith [(hb hx).2]) hr.le
  · rcases lt_trichotomy x y with h1 | h1 | h1
    · exact absurd h (hlt hx hy h1).ne
    · exact h1
    · exact absurd h (hlt hy hx h1).ne'

/-- Extend any prescribed separated seed to a finite separated subset of a bounded
pool, which may be infinite, covering the whole pool at distance at most r. -/
theorem thin {pool : Set ℝ} {seed : Finset ℝ} {a b : ℝ} (hpool : pool ⊆ Set.Icc a b)
    (hseed : (seed : Set ℝ) ⊆ pool) (hsep : Separated p seed) :
    ∃ S : Finset ℝ, seed ⊆ S ∧ (S : Set ℝ) ⊆ pool ∧ Separated p S ∧
      ∀ t ∈ pool, ∃ s ∈ S, |s-t| ≤ p.r := by
  classical
  let Q (m : ℕ) := ∃ S : Finset ℝ, seed ⊆ S ∧ (S : Set ℝ) ⊆ pool ∧ Separated p S ∧ S.card = m
  let M := ⌊(b-a)/p.r⌋₊ + 1
  have hM {S : Finset ℝ} (h1 : (S : Set ℝ) ⊆ pool) (h2 : Separated p S) : S.card ≤ M :=
    separated_card p h2 (h1.trans hpool)
  obtain ⟨S,h2,hs,h3,hcard⟩ : Q (Nat.findGreatest Q M) :=
    Nat.findGreatest_spec (hM hseed hsep) ⟨seed,Finset.Subset.refl _,hseed,hsep,rfl⟩
  refine ⟨S,h2,hs,h3,?_⟩
  intro t ht
  by_contra! hfar
  have hnot : t ∉ S := by
    intro htS
    have := hfar t htS
    simp only [sub_self,abs_zero] at this
    exact (not_lt.mpr p.hr.le) this
  have hnew : Separated p (insert t S) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl|hxS
    · rcases Finset.mem_insert.mp hy with heq|hy
      · exact False.elim (hxy heq.symm)
      · exact (hfar y hy).le
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · rw [abs_sub_comm]
        exact (hfar x hxS).le
      · exact h3 x hxS y hy hxy
  have hsub : ((insert t S : Finset ℝ) : Set ℝ) ⊆ pool := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ht
    · exact hs hx
  have hle := Nat.le_findGreatest (hM hsub hnew)
    (show Q (insert t S).card from ⟨_,fun x hx => Finset.mem_insert_of_mem (h2 hx),hsub,hnew,rfl⟩)
  rw [Finset.card_insert_of_notMem hnot] at hle
  omega

/-- Choose a nearest image and take as oscillation the largest change
from the image's assigned value to a retained value within the radius.
A maximizing witness is included so this envelope is controlled by the
oscillation of the actual process in the paper proof. -/
theorem round_site (N : Net p) {S : Finset ℝ} (hS : N.points = (S : Set ℝ))
    (hne : S.Nonempty) (x z : ℝ) :
    ∃ a : Site, a.x = x ∧ a.z = z ∧ Nearest p N a ∧
      ∃ t ∈ N.points, |t-a.x| ≤ radius p a ∧ a.osc = |N.value t-a.y| := by
  classical
  obtain ⟨s,hs,hmin⟩ := S.exists_min_image (fun t => |t-x|) hne
  let R := (2 + 2/p.η) * |s-x|
  let W := S.filter (fun t => |t-x| ≤ R)
  have hw : W.Nonempty := by
    have h1 : 1 ≤ 2 + 2/p.η := by
      have := p.hη
      linarith only [show 0 ≤ 2/p.η by positivity]
    exact ⟨s, Finset.mem_filter.mpr ⟨hs,le_mul_of_one_le_left (abs_nonneg _) h1⟩⟩
  obtain ⟨t,ht,hmax⟩ := W.exists_max_image (fun u => |N.value u-N.value s|) hw
  obtain ⟨htS,htR⟩ := Finset.mem_filter.mp ht
  refine ⟨⟨x,s,z,N.value s,|N.value t-N.value s|⟩, rfl, rfl, ?_,
    t, by rw [hS]; exact htS, htR, rfl⟩
  refine ⟨by rw [hS]; exact hs, rfl, ?_, ?_⟩
  · intro u hu
    rw [hS] at hu
    exact hmin u hu
  · intro u hu hur
    rw [hS] at hu
    have hm := hmax u (Finset.mem_filter.mpr ⟨hu,hur⟩)
    change (N.value u-N.value s)^2 ≤ |N.value t-N.value s|^2
    rw [← sq_abs (N.value u-N.value s)]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2

#print axioms thin
#print axioms round_site

end
end GreedyRounding
