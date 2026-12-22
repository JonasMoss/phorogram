module

public import Count.Windows
public import Count.ListedTail

/-!
# Dyadic window counts from a single uniform-mesh process

The n subcells in dyadic cell (d,k) are entries k*n through (k+1)*n-1
of the mesh with 2^d*n cells. Restriction preserves joint independence.
All changes of count convention are made on the common countable mesh.
-/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℝ} {X : ℕ → ℕ → Ω → ℕ} {N : Ω → ℝ → ℝ}

private lemma local_index {d k n i : ℕ} (hk : k < 2^d) (hi : i < n) :
    k*n + i < 2^d*n := by
  have h : (k + 1) * n ≤ 2^d * n := Nat.mul_le_mul_right n hk
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

private lemma local_time {n : ℕ} (d k i : ℕ) (hn : 0 < n) :
    left d k + width d * ((i:ℝ)/n) = ((k*n+i:ℕ):ℝ) / (2^d*n:ℕ) := by
  simp only [left, width, one_div, inv_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

private lemma local_rate (ε : ℝ) (d k n i : ℕ) :
    cellRate ε (2^d*n) (k*n+i) = windowRate ε (width d) n i := by
  simp only [cellRate, windowRate, width, one_div, inv_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [mul_assoc, mul_inv, div_eq_mul_inv]

theorem Dyadic.WindowTail.of_mesh_counts (he : 0 < ε)
    (hx : ∀ n k, k < n → Measurable (X n k))
    (hlaw : ∀ n k, k < n → P.map (X n k) = poissonMeasure (cellRate ε n k))
    (hi : ∀ n, iIndepFun (fun k : Fin n => X n k.val) P)
    (hN : ∀ᵐ w ∂P, Monotone (N w) ∧ ∀ n i, i < n →
      (X n i w : ℝ) = N w (((i+1:ℕ):ℝ)/n) - N w ((i:ℝ)/n)) :
    WindowTail P (fun w t => ε * N w t - t / ε) ε := by
  apply WindowTail.of_laws he
  intro d k hk
  let Y (n i : ℕ) := X (2^d*n) (k*n+i)
  let M (w : Ω) (t : ℝ) := N w (left d k + width d * t) - N w (left d k)
  refine ⟨Y, M, fun n i h => hx _ _ (local_index hk h), ?_, ?_, ?_, ?_⟩
  · intro n i h
    exact (hlaw _ _ (local_index hk h)).trans (congrArg poissonMeasure (local_rate ε d k n i))
  · intro n
    let f (i : Fin n) : Fin (2^d*n) := ⟨k*n+i, local_index hk i.isLt⟩
    have hinj : Function.Injective f := by
      intro a b h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    exact (hi _).precomp hinj
  · filter_upwards [hN] with w hw
    refine ⟨by simp [M], ?_, ?_⟩
    · intro s _ t _ hst
      unfold M
      exact sub_le_sub (hw.1 (by gcongr; exact (width_pos _).le)) le_rfl
    · intro n i h
      have hn := Nat.zero_lt_of_lt h
      unfold Y M
      rw [sub_sub_sub_cancel_right, local_time d k _ hn, local_time d k _ hn, ← Nat.add_assoc]
      exact hw.2 _ _ (local_index hk h)
  · refine ae_of_all _ fun w t _ => ?_
    unfold M
    ring

/-- The input laws imply that the path using strict pre-jump counts
also satisfies the window bound. This is simultaneous over the countable
set of mesh endpoints, without replacing either continuum supremum. -/
theorem preState_windowTail {τ : Ω → Finset ℝ} (he : 0 < ε)
    (hx : ∀ n k, k < n → Measurable (cellData τ n k))
    (hlaw : ∀ n k, k < n → P.map (cellData τ n k) = poissonMeasure (cellRate ε n k))
    (hi : ∀ n, iIndepFun (fun k : Fin n => cellData τ n k.val) P)
    (hτ : ∀ᵐ w ∂P, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1) :
    WindowTail P (fun w => preState ε (τ w)) ε := by
  let N (w : Ω) (t : ℝ) := ∑ s ∈ τ w, if s < t then (1:ℝ) else 0
  have ha : ∀ᵐ w ∂P, ∀ n i : ℕ, (i:ℝ)/n ∉ τ w :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => cellData_no_fixed_jump hx hlaw hτ _
  apply WindowTail.of_mesh_counts (N := N) he hx hlaw hi
  filter_upwards [hτ, ha] with w ht ha'
  constructor
  · intro s t hst
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs <;> norm_num
    linarith
  · intro n i hi'
    have hv (k : ℕ) : N w ((k:ℝ)/n) = ∑ m ∈ Finset.range k, (cellData τ n m w : ℝ) := by
      rw [cellData_sum (Nat.zero_lt_of_lt hi') ht]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hne : s ≠ (k:ℝ)/n := fun e => ha' n k (e ▸ hs)
      simp only [le_iff_lt_or_eq, or_iff_left hne]
    rw [hv, hv, Finset.sum_range_succ, add_sub_cancel_left]

end OracleCount
