module

public import LinearZero.RampReadBits

/-!
# A rational adaptive round with a loss approximation subroutine

The only interface to the histogram search is a reduced loss with a
feasible composition at most 2⁻ᵇ above optimal. The executable round takes
a vector of binary prefixes and evaluates the centre once. It makes no
calls if any of the spacings is too small.
-/

@[expose] public section
namespace LinearZero.Adaptive
open FreeCuts GapIntegral

variable {n : ℕ}

abbrev Solver (n : ℕ) := ℕ → (Fin n → ℚ) → ℚ × List ℕ

def spaced (Y : Fin n → ℚ) (s : ℚ) : Prop :=
  ∀ i, s < Y i ∧ Y i < 1-s ∧ ∀ k, k ≠ i → s < |Y i - Y k|

instance (Y : Fin n → ℚ) (s : ℚ) : Decidable (spaced Y s) := by
  unfold spaced
  infer_instance

def test (S : Solver n) (Y : Fin n → ℚ) (j : ℕ) (u : ℚ) : Prop :=
  ∀ i, -8 * gapQ n j <
    (S (bits n j) (shift Y i (stepQ n j))).1 +
    (S (bits n j) (shift Y i (-stepQ n j))).1 - 2*u - 2*tol (bits n j)

instance (S : Solver n) (Y : Fin n → ℚ) (j : ℕ) (u : ℚ) :
    Decidable (test S Y j u) := by
  unfold test
  infer_instance

def check (S : Solver n) (j : ℕ) (w : Fin n → ℕ) : Option (List ℕ) :=
  let Y := centre (bits n j) w
  if spaced Y (stepQ n j) then
    let v := S (bits n j) Y
    if test S Y j v.1 then some v.2 else none
  else none

noncomputable section

def Sound (S : Solver n) : Prop :=
  ∀ b Y, (∀ i, Scan.Q.real Y i ∈ Set.Ioo (0:ℝ) 1) → Function.Injective (Scan.Q.real Y) →
    ∃ P, IsPartition (Scan.Q.real Y) P ∧ composition P = (S b Y).2 ∧
      loss ramp n P = ((S b Y).1:ℝ) ∧
      ((S b Y).1:ℝ) ∈ Set.Icc (value (Scan.Q.real Y)) (value (Scan.Q.real Y) + (tol b:ℝ))

/-- The interface can be met with rational witnesses. This choice argument
asserts existence only and is not used as a cost bound for the solver. -/
theorem exists_solver (hn : 0 < n) : ∃ S : Solver n, Sound S := by
  classical
  have h (b : ℕ) (Y : Fin n → ℚ) : ∃ v : ℚ × List ℕ,
      (∀ i, Scan.Q.real Y i ∈ Set.Ioo (0:ℝ) 1) → Function.Injective (Scan.Q.real Y) →
      ∃ P, IsPartition (Scan.Q.real Y) P ∧ composition P = v.2 ∧
        loss ramp n P = (v.1:ℝ) ∧
        (v.1:ℝ) ∈ Set.Icc (value (Scan.Q.real Y)) (value (Scan.Q.real Y) + (tol b:ℝ)) := by
    by_cases hy : ∀ i, Scan.Q.real Y i ∈ Set.Ioo (0:ℝ) 1
    · by_cases hi : Function.Injective (Scan.Q.real Y)
      · obtain ⟨P,hP⟩ := exists_optimal ramp_density hn (fun i => Set.Ioo_subset_Icc_self (hy i))
        obtain ⟨Q,U,hQ,_,_,_,_,hu,lo,up⟩ := Approx.rational_witness hn hP
          (fun i => ⟨Y i,rfl⟩) b
        refine ⟨(U,composition Q),fun _ _ => ⟨Q,hQ,rfl,hu.symm,?_⟩⟩
        rw [value_eq hi hP, tol_real]
        exact ⟨up,by dsimp; linarith⟩
      exact ⟨(0,[]),fun _ h => (hi h).elim⟩
    exact ⟨(0,[]),fun h => (hy h).elim⟩
  choose S hS using h
  exact ⟨S,hS⟩

/-- Extend rational evaluations off the queried set just to apply the
real-valued finite-difference theorem. -/
private def upper (S : Solver n) (j : ℕ) (Z : Fin n → ℝ) : ℝ :=
  (S (bits n j) (Function.invFun Scan.Q.real Z)).1

private theorem upper_real (S : Solver n) (j : ℕ) (Y : Fin n → ℚ) :
    upper S j (Scan.Q.real Y) = ((S (bits n j) Y).1 : ℝ) := by
  have hinj : Function.Injective (Scan.Q.real (n := n)) := by
    intro A B h
    funext i
    exact_mod_cast (show (A i : ℝ) = B i from congrFun h i)
  rw [upper, Function.leftInverse_invFun hinj Y]

private theorem spaced_iff (Y : Fin n → ℚ) (s : ℚ) :
    spaced Y s ↔ Room (Scan.Q.real Y) (s:ℝ) := by
  unfold spaced Room Scan.Q.real
  norm_cast

private theorem pass_iff {S : Solver n} {j : ℕ} {Y : Fin n → ℚ} :
    Pass (Scan.Q.real Y) (stepQ n j) (gapQ n j) (tol (bits n j)) (upper S j) ↔
    spaced Y (stepQ n j) ∧ test S Y j (S (bits n j) Y).1 := by
  rw [Pass, ← spaced_iff, test, upper_real]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [← real_shift, ← Rat.cast_neg, ← real_shift, upper_real, upper_real]
  norm_cast

private theorem accurate (hn : 0 < n) {S : Solver n} (hS : Sound S)
    {Y : Fin n → ℚ} {j : ℕ} (h : Room (Scan.Q.real Y) (stepQ n j)) :
    Accurate (Scan.Q.real Y) (stepQ n j) (tol (bits n j)) (upper S j) := by
  have hs : 0 < (stepQ n j : ℝ) := (step_real hn j).symm ▸ probe_pos hn (forceScale_pos hn) j
  intro i t ht
  have hh : ∃ r : ℚ, t = r := by
    rcases ht with rfl | rfl | rfl
    · exact ⟨0,by simp⟩
    · exact ⟨_,rfl⟩
    · exact ⟨-stepQ n j,by simp⟩
  have le : |t| ≤ (stepQ n j:ℝ) := by
    rcases ht with rfl|rfl|rfl <;> simp [hs.le,abs_of_pos hs]
  obtain ⟨hi,hj,_⟩ := shifted h hs i le
  obtain ⟨r,rfl⟩ := hh
  rw [← real_shift] at hi hj ⊢
  rw [upper_real]
  obtain ⟨_,_,_,_,bound⟩ := hS (bits n j) _ hi hj
  exact bound

variable {S : Solver n} {X : Fin n → ℝ}

def result (S : Solver n) (X : Fin n → ℝ) (j : ℕ) :=
  check S j (digits X (bits n j))

private theorem result_iff {j : ℕ} {c : List ℕ} :
    result S X j = some c ↔
      Pass (Scan.Q.real (sample X j)) (stepQ n j) (gapQ n j) (tol (bits n j)) (upper S j) ∧
      (S (bits n j) (sample X j)).2 = c := by
  rw [pass_iff]
  simp only [result, check, sample]
  split_ifs <;> simp_all

/-- A concrete rejection is one of the admissible rejections in the
geometric probability bound. -/
theorem reject (hn : 0 < n) (hS : Sound S) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    (j : ℕ) (hr : result S X j = none) : X ∈ mayFail n (forceScale n) j := by
  have he := gap_real hn j
  rw [← step_real hn] at he
  unfold mayFail
  simp only [Set.mem_ofPred_eq, ← he, ← step_real hn]
  refine ⟨Scan.Q.real (sample X j),sample_error hn inside j,?_⟩
  by_cases h : Room (Scan.Q.real (sample X j)) (stepQ n j)
  · right
    refine ⟨_,_,tol_le_gap hn j,accurate hn hS h,fun ht => ?_⟩
    have hx := result_iff.mpr ⟨ht,rfl⟩
    rw [hr] at hx
    contradiction
  exact .inl h

/-- An actual successful call recovers all positive counts, in order. -/
theorem exact_result (hn : 0 < n) (hS : Sound S) (inside : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1)
    {j : ℕ} {c : List ℕ} (hr : result S X j = some c) :
    (∀ Q, IsOptimal ramp X Q → composition Q = c) ∧
    mMin ramp X = c.length ∧ mMax ramp X = c.length := by
  obtain ⟨ht,hc⟩ := result_iff.mp hr
  have hu := accurate hn hS ht.1
  have hs : 0 < (stepQ n j : ℝ) := (step_real hn j).symm ▸ probe_pos hn (forceScale_pos hn) j
  obtain ⟨hi,hj,_⟩ := shifted ht.1 hs ⟨0,hn⟩ (t := 0) (by simpa using hs.le)
  simp only [shiftAt,add_zero,Function.update_eq_self] at hi hj
  obtain ⟨P,hP,comp,hw,_⟩ := hS (bits n j) _ hi hj
  rw [← upper_real S j] at hw
  obtain ⟨h,m,l⟩ := certified_probe hn j (step_real hn j) (by rw [step_real hn, gap_real hn])
    hu ht (tol_le_gap hn j) (sample_error hn inside j) hP hw
  rw [← hc, ← comp, length_composition]
  exact ⟨h,m,l⟩

end
end LinearZero.Adaptive
