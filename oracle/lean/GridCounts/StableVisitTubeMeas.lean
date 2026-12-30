module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # Measurable separation and proximity of the candidate tubes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Two tubes intersect precisely when the midpoint of the two chords
belongs to both tubes at some common time. Such times range over a
compact interval. Proximity is a closed condition at every time.
-/

open Set Real MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_tubes_apart (D a c f g : ℝ) :
    IsOpen {p | Disjoint (visitTube (linePath p) D a c) (visitTube (linePath p) D f g)} := by
  let U := Icc a c ∩ Icc f g
  have : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_Icc.inter_right isClosed_Icc)
  let V := {p : (Path × Path) × U |
    |splitChord (linePath p.1) p.2.val a c - splitChord (linePath p.1) p.2.val f g| ≤ 4*D^2}
  have hv : IsClosed V := isClosed_le (by unfold splitChord linePath; fun_prop) continuous_const
  rw [← isClosed_compl_iff]
  suffices {p | Disjoint (visitTube (linePath p) D a c) (visitTube (linePath p) D f g)}ᶜ =
      Prod.fst '' V by
    rw [this]
    exact isClosedMap_fst_of_compactSpace _ hv
  ext p
  rw [mem_compl_iff,mem_ofPred,not_disjoint_iff]
  constructor
  · rintro ⟨⟨s,z⟩,⟨hs,hz⟩,ht,hw⟩
    refine ⟨⟨p,⟨s,hs,ht⟩⟩,?_,rfl⟩
    change |splitChord (linePath p) s a c - splitChord (linePath p) s f g| ≤ 4*D^2
    obtain ⟨h₁,h₂⟩ := abs_le.mp hz
    obtain ⟨h₃,h₄⟩ := abs_le.mp hw
    rw [abs_le]
    constructor <;> linarith
  rintro ⟨⟨q,⟨s,hs,ht⟩⟩,hq,rfl⟩
  change |splitChord (linePath q) s a c - splitChord (linePath q) s f g| ≤ 4*D^2 at hq
  obtain ⟨hl,hr⟩ := abs_le.mp hq
  let z := (splitChord (linePath q) s a c + splitChord (linePath q) s f g)/2
  refine ⟨(s,z),⟨hs,?_⟩,ht,?_⟩
  · change |z - splitChord (linePath q) s a c| ≤ 2*D^2
    unfold z
    rw [abs_le]
    constructor <;> linarith
  change |z - splitChord (linePath q) s f g| ≤ 2*D^2
  unfold z
  rw [abs_le]
  constructor <;> linarith

theorem measurableSet_visitApart (b : ℝ) (P r : ℕ) (D : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m i : ℕ) :
    MeasurableSet {p | visitApart b P r (linePath p) D x j y m i} := by
  simp only [visitApart,ofPred_forall]
  repeat' refine MeasurableSet.iInter fun _ => ?_
  exact (visit_tubes_apart _ _ _ _ _).measurableSet

private theorem visit_nearby_iff (W : ℝ → ℝ) (D ρ a c f g : ℝ) :
    (∀ ⦃s z w : ℝ⦄, (s,z) ∈ visitTube W D a c → (s,w) ∈ visitTube W D f g → |w-z| ≤ ρ) ↔
    (∀ s ∈ Icc a c ∩ Icc f g, |splitChord W s f g - splitChord W s a c| + 4*D^2 ≤ ρ) := by
  constructor
  · intro h s hs
    have hp (l r : ℝ) (ht : s ∈ Icc l r) :
        (s,splitChord W s l r + 2*D^2) ∈ visitTube W D l r :=
      ⟨ht,by simp [abs_of_nonneg (by positivity : 0 ≤ 2*D^2)]⟩
    have hm (l r : ℝ) (ht : s ∈ Icc l r) :
        (s,splitChord W s l r - 2*D^2) ∈ visitTube W D l r :=
      ⟨ht,by simp [abs_of_nonneg (by positivity : 0 ≤ 2*D^2)]⟩
    have h₁ := (abs_le.mp (h (hp _ _ hs.1) (hm _ _ hs.2))).1
    have h₂ := (abs_le.mp (h (hm _ _ hs.1) (hp _ _ hs.2))).2
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  rintro h s z w ⟨hs,hz⟩ ⟨ht,hw⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  obtain ⟨h₃,h₄⟩ := abs_le.mp hw
  obtain ⟨hl,hr⟩ := abs_le.mp (le_sub_iff_add_le.mpr (h s ⟨hs,ht⟩))
  rw [abs_le]
  constructor <;> linarith

theorem measurableSet_visitNearby (b : ℝ) (P r : ℕ) (D ρ : ℝ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m i : ℕ) :
    MeasurableSet {p | visitNearby b P r (linePath p) D ρ x j y m i} := by
  apply IsClosed.measurableSet
  simp only [visitNearby,visit_nearby_iff,ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  exact isClosed_le (by unfold splitChord linePath; fun_prop) continuous_const

end OracleCount.GridCone
