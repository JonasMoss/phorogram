import FlatPrice.Cluster

/-! # A tree is cut into clusters

Go down a tree S from an interval and remember the root J of the current cluster. If the height at the next interval is
more than twice or less than half the one at J, this interval is the root of a new cluster. `fresh φ` adds up φ over all
possible new roots. `path`: the noise minus price of S is at most the one of one tree in the first cluster, plus `fresh` of
the largest values. `fresh_le`: the heights of all new roots have together at most 8/(K log n) times the number of levels
times the squared distance of f from its average. So the lower limit for the mass pays for the number of levels. -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.PrunedTree.Flat
open GeneralPilot hiding bias
variable {n : ℕ} {K lam : ℝ} {f : ℝ → ℝ} {X : Fin n → ℝ} {i J : ℕ × ℕ} {S : Finset (ℕ × ℕ)}

open Classical in
/-- The sum of g over the first d levels of S below i. -/
def below (S : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) : ℕ → ℕ × ℕ → ℝ
  | 0, _ => 0
  | d+1, i => if i ∈ S then g i + (below S g d (low i) + below S g d (high i)) else 0

open Classical in
/-- The sum of φ over the new roots at i or up to d levels below it. J is the root of the current cluster. -/
def fresh (K : ℝ) (f : ℝ → ℝ) (n : ℕ) (φ : ℕ → ℕ × ℕ → ℝ) : ℕ → ℕ × ℕ → ℕ × ℕ → ℝ
  | 0, _, _ => 0
  | d+1, J, i => if Heavy K f n i then
      if Near f n J i then fresh K f n φ d J (low i) + fresh K f n φ d J (high i)
      else φ (d+1) i + (fresh K f n φ d i (low i) + fresh K f n φ d i (high i))
    else 0

theorem fresh_mono {φ ψ : ℕ → ℕ × ℕ → ℝ} (h : ∀ d i, Heavy K f n i → φ d i ≤ ψ d i) (d : ℕ) (J i : ℕ × ℕ) :
    fresh K f n φ d J i ≤ fresh K f n ψ d J i := by
  induction d generalizing J i with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [fresh]
    split_ifs with h1 h2
    · exact add_le_add (ih _ _) (ih _ _)
    · exact add_le_add (h _ _ h1) (add_le_add (ih _ _) (ih _ _))
    · exact le_rfl

theorem fresh_nonneg {φ : ℕ → ℕ × ℕ → ℝ} (h : ∀ d i, Heavy K f n i → 0 ≤ φ d i) (d : ℕ) (J i : ℕ × ℕ) :
    0 ≤ fresh K f n φ d J i := by
  induction d generalizing J i with
  | zero => exact le_rfl
  | succ d ih =>
    simp only [fresh]
    split_ifs with h1 h2
    · exact add_nonneg (ih _ _) (ih _ _)
    · exact add_nonneg (h _ _ h1) (add_nonneg (ih _ _) (ih _ _))
    · exact le_rfl

/-- The mean goes through `fresh`. -/
theorem fresh_mean {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : ℕ → ℕ × ℕ → α → ℝ}
    (h : ∀ d i, Heavy K f n i → Integrable (φ d i) μ) (d : ℕ) (J i : ℕ × ℕ) :
    Integrable (fun x => fresh K f n (fun d i => φ d i x) d J i) μ ∧
      ∫ x, fresh K f n (fun d i => φ d i x) d J i ∂μ = fresh K f n (fun d i => ∫ x, φ d i x ∂μ) d J i := by
  induction d generalizing J i with
  | zero => simp [fresh]
  | succ d ih =>
    simp only [fresh]
    split_ifs with h1 h2
    · obtain ⟨a, b⟩ := ih J (low i)
      obtain ⟨c, e⟩ := ih J (high i)
      exact ⟨a.add c, by rw [integral_add a c, b, e]⟩
    · obtain ⟨a, b⟩ := ih i (low i)
      obtain ⟨c, e⟩ := ih i (high i)
      exact ⟨(h _ _ h1).add (a.add c), (integral_add (h _ _ h1) (a.add c)).trans (by
        rw [← b, ← e]; exact congrArg _ (integral_add a c))⟩
    · simp

theorem near_self (h : 0 ≤ noise f n i) : Near f n i i := ⟨by linarith, by linarith⟩

/-- **A tree and its clusters.** -/
theorem path {g : ℕ × ℕ → ℝ} {φ : ℕ → ℕ × ℕ → ℝ} (hS : ∀ i ∈ S, Heavy K f n i) (hw : ∀ i, Heavy K f n i → 0 ≤ noise f n i)
    (h0 : ∀ d i, Heavy K f n i → 0 ≤ φ d i)
    (h : ∀ d i, Heavy K f n i → ∀ t ∈ shapes d, t.All (Mem K f n i) i → t.sum g i ≤ φ d i) (d : ℕ) (J i : ℕ × ℕ) :
    ∃ t ∈ shapes d, t.All (Mem K f n J) i ∧ below S g d i ≤ t.sum g i + fresh K f n φ d J i := by
  induction d generalizing J i with
  | zero => exact ⟨.leaf, leaf_mem 0, trivial, by simp [below, Shape.sum, fresh]⟩
  | succ d ih =>
    by_cases hi : i ∈ S
    · have hH := hS i hi
      by_cases hN : Near f n J i
      · obtain ⟨l, l1, l2, l3⟩ := ih J (low i)
        obtain ⟨r, r1, r2, r3⟩ := ih J (high i)
        refine ⟨.node l r, node_mem l1 r1, ⟨⟨hH, hN⟩, l2, r2⟩, ?_⟩
        simp only [below, fresh, ite_eq_left hi, ite_eq_left hH, ite_eq_left hN, Shape.sum]
        linarith
      · obtain ⟨l, l1, l2, l3⟩ := ih i (low i)
        obtain ⟨r, r1, r2, r3⟩ := ih i (high i)
        refine ⟨.leaf, leaf_mem _, trivial, ?_⟩
        have h4 := h (d+1) i hH (.node l r) (node_mem l1 r1) ⟨⟨hH, near_self (hw i hH)⟩, l2, r2⟩
        simp only [Shape.sum] at h4
        simp only [below, fresh, ite_eq_left hi, ite_eq_left hH, ite_eq_right hN, Shape.sum]
        linarith
    · refine ⟨.leaf, leaf_mem _, trivial, ?_⟩
      have := fresh_nonneg h0 (d+1) J i
      simpa [below, ite_eq_right hi, Shape.sum] using this

/-- The sum over S below its leaves, and over S without T. -/
theorem sum_below {T : Finset (ℕ × ℕ)} (hS : IsTree n S) (hT : IsTree n T) (g : ℕ × ℕ → ℝ) {M : ℕ} (hM : ∀ i, Allowed n i → i.1 < M) :
    ∑ i ∈ S \ T, g i = ∑ i ∈ leaves T, below S g (M - i.1) i := by
  classical
  set h : ℕ × ℕ → ℝ := fun i => below S g (M - i.1) i with hh
  have h0 (i) (hi : i ∉ S) : h i = 0 := by
    simp only [hh]; cases M - i.1 <;> simp [below, hi]
  have hlow (i) (hi : i ∉ S) : low i ∉ S := fun hl => hi (by
    have := (hS _ hl).2 (by simp [low])
    rwa [show ((low i).1-1, (low i).2/2) = i by obtain ⟨a, b⟩ := i; simp [low]] at this)
  have hhigh (i) (hi : i ∉ S) : high i ∉ S := fun hl => hi (by
    have := (hS _ hl).2 (by simp [high])
    rwa [show ((high i).1-1, (high i).2/2) = i by obtain ⟨a, b⟩ := i; simp only [high, Prod.mk.injEq]; omega] at this)
  have step (i) (hi : i ∈ S ∪ T) : h (low i) + h (high i) - h i = -(if i ∈ S then g i else 0) := by
    by_cases hi' : i ∈ S
    · have h1 : i.1 < M := hM i (hS i hi').1
      obtain ⟨d, hd⟩ : ∃ d, M - i.1 = d+1 := ⟨M - i.1 - 1, by omega⟩
      have h2 : M - (low i).1 = d := by simp only [low]; omega
      have h3 : M - (high i).1 = d := by simp only [high]; omega
      simp only [hh]; rw [h2, h3, hd]; simp only [below, ite_eq_left hi']; ring
    · rw [h0 _ hi', h0 _ (hlow i hi'), h0 _ (hhigh i hi')]; simp [hi']
  have e1 := hS.sum_leaves h
  have e2 := hT.sum_leaves h
  rw [Finset.sum_eq_zero (s := leaves S) fun i hi => h0 i (Finset.mem_sdiff.mp hi).2,
    Finset.sum_congr rfl fun i hi => step i (Finset.mem_union_left _ hi), Finset.sum_neg_distrib,
    Finset.sum_congr rfl fun i hi => ite_eq_left hi] at e1
  rw [Finset.sum_congr rfl fun i hi => step i (Finset.mem_union_right _ hi), Finset.sum_neg_distrib,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm] at e2
  have e3 := Finset.sum_inter_add_sum_sdiff S T g
  rw [e2]; linarith

end OracleCount.PrunedTree.Flat
