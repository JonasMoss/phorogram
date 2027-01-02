module
public import GridCounts.ConeMinimizer
import Mathlib.Tactic

/-! # Constructing an optimum from expanding finite fits

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Take an ultrafilter
limit of the finite knot sets. On a bounded interval the lattice is finite,
so all membership decisions there occur together in some finite optimum.
The argument needs no uniqueness or measurable choice of optimizers.
-/

open Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}

theorem BestPath.restrict_set (h : BestPath S F x n) {l r : ℝ}
    (hl : l ∈ x '' Iic n) (hr : r ∈ x '' Iic n) (hlr : l < r) :
    ∃ (y : ℕ → ℝ) (m : ℕ), y 0 = l ∧ y m = r ∧ BestPath S F y m ∧
      (x '' Iic n) ∩ Icc l r = y '' Iic m := by
  obtain ⟨i,hi,rfl⟩ := hl
  obtain ⟨j,hj,rfl⟩ := hr
  change i ≤ n at hi
  change j ≤ n at hj
  have hij : i < j := lt_of_not_ge fun he => hlr.not_ge (h.ordered he hi)
  refine ⟨fun k => x (i+k),j-i,rfl,by simp [Nat.add_sub_of_le hij.le],h.restrict hij.le hj,?_⟩
  ext z
  constructor
  · rintro ⟨⟨k,hk,rfl⟩,hl,hr⟩
    have hlk : i ≤ k := le_of_not_gt fun he => hl.not_gt (h.mono he hi)
    have hkr : k ≤ j := le_of_not_gt fun he => hr.not_gt (h.mono he hk)
    exact ⟨k-i,Nat.sub_le_sub_right hkr i,by simp [Nat.add_sub_of_le hlk]⟩
  · rintro ⟨k,hk,rfl⟩
    change k ≤ j-i at hk
    have hkj : i+k ≤ j := by omega
    exact ⟨⟨_,hkj.trans hj,rfl⟩,h.ordered (Nat.le_add_right _ _) (hkj.trans hj),h.ordered hkj hj⟩

variable {a u : ℝ}

/-- A site in all sufficiently large fits belongs to the resulting line
optimum, provided such sites are unbounded in both directions. -/
theorem optimalLine_of_finite (hu : 0 < u) {X : ℕ → ℕ → ℝ} {N : ℕ → ℕ}
    (hx : ∀ m, BestPath (latticeSites a u) F (X m) (N m))
    (hl : ∀ z : ℝ, ∃ l ≤ z, ∀ᶠ m in atTop, l ∈ X m '' Iic (N m))
    (hr : ∀ z : ℝ, ∃ r ≥ z, ∀ᶠ m in atTop, r ∈ X m '' Iic (N m)) :
    ∃ K, optimalLine (latticeSites a u) F K := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let P := fun m => X m '' Iic (N m)
  let K := {z | ∀ᶠ m in (U : Filter ℕ), z ∈ P m}
  have hs (m) : P m ⊆ latticeSites a u := by
    rintro _ ⟨i,hi,rfl⟩
    exact (hx m).mem i hi
  have sub : K ⊆ latticeSites a u := by
    intro z hz
    obtain ⟨m,hm⟩ := (show ∀ᶠ m in (U : Filter ℕ), z ∈ P m from hz).exists
    exact hs m hm
  have agree (z : ℝ) : ∀ᶠ m in (U : Filter ℕ), z ∈ K ↔ z ∈ P m := by
    rcases (Ultrafilter.eventually_or (f := U)).mp (Eventually.of_forall
      (fun m => em (z ∈ P m))) with h|h
    · exact h.mono fun _ hm => iff_of_true h hm
    · have hn : z ∉ K := fun hz => (h.and hz).exists.elim fun _ he => he.1 he.2
      exact h.mono fun _ hm => iff_of_false hn hm
  refine ⟨K,?_,?_,?_⟩
  · intro z
    obtain ⟨l,hle,he⟩ := hl z
    exact ⟨l,he.filter_mono (Ultrafilter.of_le _),hle⟩
  · intro z
    obtain ⟨r,hle,he⟩ := hr z
    exact ⟨r,he.filter_mono (Ultrafilter.of_le _),hle⟩
  intro l hl r hr hlr
  have hf : (latticeSites a u ∩ Icc l r).Finite := by simpa using latticeSites_finite a l (r-l) hu
  have hev : ∀ᶠ m in (U : Filter ℕ), ∀ z ∈ latticeSites a u ∩ Icc l r, z ∈ K ↔ z ∈ P m :=
    (eventually_all_finite hf).mpr fun z _ => agree z
  obtain ⟨m,hm⟩ := hev.exists
  have he : K ∩ Icc l r = P m ∩ Icc l r := by
    ext z
    exact ⟨fun hz => ⟨(hm z ⟨sub hz.1,hz.2⟩).mp hz.1,hz.2⟩,
      fun hz => ⟨(hm z ⟨hs m hz.1,hz.2⟩).mpr hz.1,hz.2⟩⟩
  rw [he]
  exact (hx m).restrict_set ((hm _ ⟨sub hl,le_rfl,hlr.le⟩).mp hl)
    ((hm _ ⟨sub hr,hlr.le,le_rfl⟩).mp hr) hlr

end OracleCount.GridCone
