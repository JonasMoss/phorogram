module

public import GridMiddle.HitTail
public import GridCounts.Transfer

/-! Occupation of a deterministic tube on grid sites. The target may be
arbitrary. A union over targets is taken before choosing a fitted curve. -/

open Set MeasureTheory Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

variable {n G D : ℕ} {h C : ℝ} {S : Finset ℕ}

def probe (G : ℕ) (h : ℝ) (F : ℕ → ℝ) (i : ℕ) : Set Batch :=
  {w | |(countIn (gridCell G 0 i) w:ℝ) - F i| ≤ h}

theorem probe_past {i j : ℕ} (hji : j ≤ i) (F : ℕ → ℝ) :
    MeasurableSet[regionField (gridCell G 0 i)] (probe G h F j) := by
  have hm := region_count (measurableSet_gridCell G 0 i) (measurableSet_gridCell G 0 j)
    (gridCell_subset le_rfl hji)
  exact hm (t := {k : ℕ | |(k:ℝ) - F j| ≤ h}) (Set.to_countable _).measurableSet

theorem measurable_probe (G : ℕ) (h : ℝ) (F : ℕ → ℝ) (i : ℕ) :
    MeasurableSet (probe G h F i) :=
  region_le (measurableSet_gridCell G 0 i) _ (probe_past le_rfl F)

theorem root_window (i : ℕ) (hs : ∀ j ∈ S, j ≤ i+D) :
    ∑ j ∈ S.filter (i < ·), 1/√((j:ℝ)-i) ≤ 2*√(D:ℝ) := by
  refine le_trans ?_ (root_sum D)
  have e : ∀ j ∈ S.filter (i < ·), 1/√((j:ℝ)-i) = 1/√(((j-i-1:ℕ):ℝ)+1) := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    congr 2
    have : ((j-i-1+1:ℕ):ℝ) = (j:ℝ)-i := by rw [Nat.sub_add_cancel (by omega),Nat.cast_sub h.le]
    rw [← this]; push_cast; ring
  rw [Finset.sum_congr rfl e,← Finset.sum_image (f := fun j : ℕ => 1/√((j:ℝ)+1)) (g := fun j => j-i-1)]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
      have := hs j h1
      exact Finset.mem_range.mpr (by omega)
    · exact fun _ _ _ => by positivity
  · intro j hj j' hj' he
    have h1 := (Finset.mem_filter.mp hj).2
    have h2 := (Finset.mem_filter.mp hj').2
    simp only at he
    omega

/-- Each additional group of this many hits halves the tail bound. -/
def hitBudget (C : ℝ) (n G D : ℕ) (h : ℝ) : ℕ :=
  ⌈4*(6*h+1)*C*√(D:ℝ)/√((n:ℝ)/G)⌉₊ + 1

theorem poisson_occupation : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n G D : ℕ) (h : ℝ), 0 < n → 0 < G → 0 < h →
    ∀ S : Finset ℕ, (∀ i ∈ S, i ≤ G) → (∀ i ∈ S, ∀ j ∈ S, j ≤ i+D) →
    ∀ (F : ℕ → ℝ) (k : ℕ), (poissonSample uniformTime n).real
      {w | k*hitBudget C n G D h < hitTotal S (probe G h F) w} ≤ (1/2:ℝ)^k := by
  obtain ⟨C,hC,atom⟩ := gridCell_atom
  refine ⟨C,hC,?_⟩
  intro n G D h hn hg hh S hs hd F k
  let P := poissonSample uniformTime n
  let E := probe G h F
  have hc : 0 < C := by linarith
  refine hit_tail (fun i _ => measurable_probe G h F i) (Nat.succ_pos _) ?_ k
  intro m i hi
  let A := atHit S E m i
  have ha : MeasurableSet[regionField (gridCell G 0 i)] A :=
    @measurable_atHit Batch S E (regionField (gridCell G 0 i)) m i hi (fun _ _ hji => probe_past hji F)
  let B := (6*h+1)*C/√((n:ℝ)/G)
  have hb : 0 ≤ B := by unfold B; positivity
  have pair (j : ℕ) (hj : j ∈ S.filter (i < ·)) :
      P.real (A ∩ E j) ≤ P.real A * B * (1/√((j:ℝ)-i)) := by
    obtain ⟨hj,hij⟩ := Finset.mem_filter.mp hj
    let x := F j - F i - 3*h
    let V := {w | x < (countIn (gridCell G i j) w:ℝ) ∧ (countIn (gridCell G i j) w:ℝ) < x+6*h}
    have hv : MeasurableSet[regionField (gridCell G i j)] V := by
      exact region_count (measurableSet_gridCell G i j) (measurableSet_gridCell G i j)
        Subset.rfl (t := {k : ℕ | x < (k:ℝ) ∧ (k:ℝ) < x+6*h}) (Set.to_countable _).measurableSet
    have sub : A ∩ E j ⊆ A ∩ V := by
      intro w hw
      have h1 := abs_le.mp (show |(countIn (gridCell G 0 i) w:ℝ) - F i| ≤ h from hw.1.1)
      have h2 := abs_le.mp (show |(countIn (gridCell G 0 j) w:ℝ) - F j| ≤ h from hw.2)
      rw [gridCell_split (Nat.zero_le i) hij.le,Nat.cast_add] at h2
      refine ⟨hw.1,?_,?_⟩ <;> unfold x <;> linarith
    have hprob : P.real V ≤ (6*h+1)*(C/(√((n:ℝ)/G)*√((j:ℝ)-i))) := by
      apply countInterval_upper (by positivity)
      intro z
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (atom n G i j hn hg hij (hs j hj) z)).trans
        (ENNReal.toReal_ofReal (by positivity)).le
    refine (measureReal_mono sub).trans ?_
    rw [show P.real (A ∩ V) = P.real A * P.real V from region_pair n
      (measurableSet_gridCell G 0 i) (measurableSet_gridCell G i j) (gridCell_disjoint le_rfl) ha hv]
    exact (mul_le_mul_of_nonneg_left hprob measureReal_nonneg).trans_eq (by unfold B; ring)
  refine (Finset.sum_le_sum pair).trans ?_
  rw [← Finset.mul_sum]
  have hcost : 4*(6*h+1)*C*√(D:ℝ)/√((n:ℝ)/G) ≤ hitBudget C n G D h := by
    unfold hitBudget
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  have hcost' : B*(2*√(D:ℝ)) ≤ (hitBudget C n G D h:ℝ)/2 := by
    exact le_trans (le_of_eq (by unfold B; ring)) (div_le_div_of_nonneg_right hcost (by norm_num : (0:ℝ) ≤ 2))
  change _ ≤ (hitBudget C n G D h:ℝ)/2 * P.real A
  rw [mul_assoc,mul_comm ((hitBudget C n G D h:ℝ)/2)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (root_window i (hd i hi)) hb).trans hcost') measureReal_nonneg

end OracleCount.GridMiddle
