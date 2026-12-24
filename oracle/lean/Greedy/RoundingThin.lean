import Greedy.RoundingNet
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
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

/-- Extend any prescribed separated seed to a separated subset of a
finite pool covering the whole pool at distance at most r. -/
theorem thin {pool seed : Finset ℝ} (hseed : seed ⊆ pool) (hsep : Separated p seed) :
    ∃ S : Finset ℝ, seed ⊆ S ∧ S ⊆ pool ∧ Separated p S ∧
      ∀ t ∈ pool, ∃ s ∈ S, |s-t| ≤ p.r := by
  classical
  let A := pool.powerset.filter (fun S => seed ⊆ S ∧ Separated p S)
  have h : A.Nonempty :=
    ⟨seed, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hseed, Finset.Subset.refl _, hsep⟩⟩
  obtain ⟨S,hS,hmax⟩ := A.exists_max_image Finset.card h
  obtain ⟨h1,h2,h3⟩ := Finset.mem_filter.mp hS
  have hs := Finset.mem_powerset.mp h1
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
  have hmem : insert t S ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, hnew⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ht
      · exact hs hx
    · intro x hx
      exact Finset.mem_insert_of_mem (h2 hx)
  have hcard := hmax _ hmem
  rw [Finset.card_insert_of_notMem hnot] at hcard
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
