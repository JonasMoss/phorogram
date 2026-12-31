module
public import GridCounts.ConeReplace

/-! # Optimal subpaths of grid partitions

For the comparisons in oracle/notes/ratio-one-general.md, §3, Lemma 1.
The splice is also used in Corollary 3.
A path with n edges has vertices indexed by 0 through n. Only those entries
of the function x are used. The cost F may already include a price per bin.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Cost from vertex i to vertex j, excluding the edge starting at j. -/
def pathCost (F : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, F (x k) (x (k+1))

/-- An increasing path of grid points minimizing total edge cost among all
finite increasing paths with the same endpoints, of any length. -/
structure BestPath (S : Set ℝ) (F : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : Prop where
  mem : ∀ i ≤ n, x i ∈ S
  inc : ∀ i < n, x i < x (i+1)
  best : ∀ (y : ℕ → ℝ) (m : ℕ), y 0 = x 0 → y m = x n →
    (∀ i ≤ m, y i ∈ S) → (∀ i < m, y i < y (i+1)) →
    pathCost F x 0 n ≤ pathCost F y 0 m

variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {n i j k : ℕ}

/-- Consecutive segments have additive cost. -/
theorem pathCost_add (F : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (hij : i ≤ j) (hjk : j ≤ k) :
    pathCost F x i j + pathCost F x j k = pathCost F x i k :=
  Finset.sum_Ico_consecutive _ hij hjk

@[simp] theorem pathCost_single (F : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) :
    pathCost F x i (i+1) = F (x i) (x (i+1)) := by
  simp [pathCost]

/-- Translating the indices of a segment does not change its cost. -/
theorem pathCost_shift (F : ℝ → ℝ → ℝ) {y : ℕ → ℝ} {a b m : ℕ}
    (h : ∀ r ≤ m, x (a+r) = y (b+r)) :
    pathCost F x a (a+m) = pathCost F y b (b+m) := by
  simp only [pathCost, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hlt := Finset.mem_range.mp hr
  rw [h r hlt.le, Nat.add_assoc, h (r+1) hlt, Nat.add_assoc]

theorem BestPath.mono (hx : BestPath S F x n) {i j : ℕ} (hij : i < j) (hjn : j ≤ n) :
    x i < x j := by
  induction j, hij using Nat.le_induction with
  | base => exact hx.inc i hjn
  | succ j _ ih => exact (ih (by omega)).trans (hx.inc j hjn)

/-- Splice any competitor between two vertices of a best path. Neither
the competitor nor the resulting path needs to preserve the number of bins. -/
theorem BestPath.splice_path (hx : BestPath S F x n) (hij : i ≤ j) (hjn : j ≤ n)
    (y : ℕ → ℝ) (m : ℕ) (h0 : y 0 = x i) (hm : y m = x j)
    (hmem : ∀ r ≤ m, y r ∈ S) (hinc : ∀ r < m, y r < y (r+1)) :
    ∃ z : ℕ → ℝ, z 0 = x 0 ∧ z (i+m+(n-j)) = x n ∧
      (∀ r ≤ i+m+(n-j), z r ∈ S) ∧ (∀ r < i+m+(n-j), z r < z (r+1)) ∧
      (∀ r ≤ i, z r = x r) ∧ (∀ r ≤ m, z (i+r) = y r) ∧
      (∀ r ≤ n-j, z (i+m+r) = x (j+r)) ∧
      pathCost F z 0 (i+m+(n-j)) = pathCost F x 0 i + pathCost F y 0 m + pathCost F x j n := by
  let z := fun r : ℕ => if r < i then x r else if r ≤ i+m then y (r-i) else x (j+(r-(i+m)))
  have left (r : ℕ) (hr : r ≤ i) : z r = x r := by
    rcases hr.eq_or_lt with rfl|hlt
    · simp [z, h0]
    · simp [z, hlt]
  have mid (r : ℕ) (hr : r ≤ m) : z (i+r) = y r := by
    simp [z, hr]
  have right (r : ℕ) : z (i+m+r) = x (j+r) := by
    by_cases hr : r = 0
    · subst r
      simpa using (mid m le_rfl).trans hm
    · simp [z, show ¬i+m+r < i by omega, hr]
  have zmem (r : ℕ) (hr : r ≤ i+m+(n-j)) : z r ∈ S := by
    by_cases hl : r ≤ i
    · rw [left _ hl]
      exact hx.mem r (by omega)
    by_cases hc : r ≤ i+m
    · rw [show r = i+(r-i) by omega, mid _ (by omega)]
      exact hmem _ (by omega)
    · rw [show r = i+m+(r-(i+m)) by omega, right]
      exact hx.mem _ (by omega)
  have zinc (r : ℕ) (hr : r < i+m+(n-j)) : z r < z (r+1) := by
    by_cases hl : r < i
    · rw [left _ hl.le, left _ hl]
      exact hx.inc _ (by omega)
    by_cases hc : r < i+m
    · rw [show r = i+(r-i) by omega, Nat.add_assoc, mid _ (by omega), mid _ (by omega)]
      exact hinc _ (by omega)
    · rw [show r = i+m+(r-(i+m)) by omega, Nat.add_assoc (i+m), right, right, ← Nat.add_assoc j]
      exact hx.inc _ (by omega)
  refine ⟨z,left 0 (Nat.zero_le _),(right (n-j)).trans (by rw [Nat.add_sub_of_le hjn]),
    zmem,zinc,left,mid,fun r _ => right r,?_⟩
  have pc : pathCost F z 0 i = pathCost F x 0 i := by
    simpa using pathCost_shift F (x := z) (y := x) (a := 0) (b := 0) (m := i)
      (fun r hr => by simpa using left r hr)
  have mc : pathCost F z i (i+m) = pathCost F y 0 m := by
    simpa using pathCost_shift F (x := z) (y := y) (a := i) (b := 0) (m := m)
      (fun r hr => by simpa using mid r hr)
  have sc : pathCost F z (i+m) (i+m+(n-j)) = pathCost F x j n := by
    simpa only [Nat.add_sub_of_le hjn] using
      pathCost_shift F (x := z) (y := x) (a := i+m) (b := j) (m := n-j) (fun r _ => right r)
  rw [← pathCost_add F z (Nat.zero_le (i+m)) (by omega),
      ← pathCost_add F z (Nat.zero_le i) (by omega), pc, mc, sc]

theorem BestPath.segment (hx : BestPath S F x n) (hij : i ≤ j) (hjn : j ≤ n)
    (y : ℕ → ℝ) (m : ℕ) (h0 : y 0 = x i) (hm : y m = x j)
    (hmem : ∀ r ≤ m, y r ∈ S) (hinc : ∀ r < m, y r < y (r+1)) :
    pathCost F x i j ≤ pathCost F y 0 m := by
  obtain ⟨z,hz₀,hz₁,hmem',hinc',_,_,_,he⟩ := hx.splice_path hij hjn y m h0 hm hmem hinc
  have hz := hx.best z _ hz₀ hz₁ hmem' hinc'
  rw [he, ← pathCost_add F x (Nat.zero_le _) hjn, ← pathCost_add F x (Nat.zero_le _) hij] at hz
  exact le_of_add_le_add_left (le_of_add_le_add_right hz)

/-- The two-edge competitor through a prescribed interior grid point. -/
theorem BestPath.two (hx : BestPath S F x n) (hij : i < j) (hjn : j ≤ n)
    {t : ℝ} (ht : t ∈ S) (hl : x i < t) (hr : t < x j) :
    pathCost F x i j ≤ F (x i) t + F t (x j) := by
  let y := fun k : ℕ => if k = 0 then x i else if k = 1 then t else x j
  have hm (r : ℕ) (h : r ≤ 2) : y r ∈ S := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl
    · exact hx.mem i (by omega)
    · exact ht
    · exact hx.mem j hjn
  have hi (r : ℕ) (h : r < 2) : y r < y (r+1) := by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · exact hl
    · exact hr
  have h := hx.segment hij.le hjn y 2 rfl rfl hm hi
  rw [← pathCost_add F y (Nat.zero_le 1) (by decide : 1 ≤ 2)] at h
  simpa [y] using h

end OracleCount.GridCone
