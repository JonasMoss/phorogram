module

public import Mathlib.Tactic

/-! # Selecting disjoint active tuples

The conflict count includes the diagonal and counts both orders. At each step
choose a vertex of minimum closed degree d and discard its closed neighbourhood.
The discarded rows of the conflict matrix contain at least d² entries. -/

open Finset
@[expose] public section
namespace OracleCount.PseudoRegular

private theorem add_trial {m k E d : ℕ} (h : m^2 ≤ k*E) :
    (m+d)^2 ≤ (k+1)*(E+d^2) := by
  have hi : 2*m*d ≤ E+k*d^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have h1 := Nat.mul_le_mul_right (4*d^2) h
    have h2 : 2*E*(k*d^2) ≤ E^2 + (k*d^2)^2 := by
      rcases le_total E (k*d^2) with h' | h' <;> nlinarith
    nlinarith
  nlinarith

/-- Among Y trials with D ordered conflicts, at least Y²/D can be selected. -/
theorem disjoint_trials {α : Type*} (A : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x) :
    ∃ S ⊆ A, (S : Set α).Pairwise (fun x y => ¬ R x y) ∧
      A.card ^ 2 ≤ S.card * (∑ x ∈ A, (A.filter (R x)).card) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨∅,by simp⟩
    let deg := fun x => (A.filter (R x)).card
    obtain ⟨x,hx,hmin⟩ := exists_min_image A deg hA
    let N := A.filter (R x)
    let B := A \ N
    have hN : N ⊆ A := filter_subset _ _
    have hB : B ⊆ A := sdiff_subset
    have hxN : x ∈ N := mem_filter.mpr ⟨hx,hr x⟩
    have hxB : x ∉ B := fun h => (mem_sdiff.mp h).2 hxN
    obtain ⟨S,hS,hi,hk⟩ := ih B ⟨hB,fun h => hxB (h hx)⟩
    have hsep (y) (hy : y ∈ S) : ¬ R x y :=
      fun h => (mem_sdiff.mp (hS hy)).2 (mem_filter.mpr ⟨hB (hS hy),h⟩)
    refine ⟨insert x S,insert_subset hx (hS.trans hB),?_,?_⟩
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hsep _ hb'
      · exact fun h => hsep _ ha' (hs _ _ h)
      · exact hi ha' hb' hab
    · have h1 : (∑ y ∈ B, (B.filter (R y)).card) ≤ ∑ y ∈ B, deg y :=
        sum_le_sum fun y _ => card_le_card (filter_subset_filter _ hB)
      have h2 : N.card^2 ≤ ∑ y ∈ N, deg y := by
        have h3 : (∑ _y ∈ N, N.card) ≤ ∑ y ∈ N, deg y :=
          sum_le_sum fun y hy => hmin y (hN hy)
        simpa [sq] using h3
      rw [card_insert_of_notMem (fun h => hxB (hS h))]
      have he : B.card + N.card = A.card := card_sdiff_add_card_eq_card hN
      refine (he ▸ add_trial (d := N.card) hk : A.card^2 ≤ _).trans ?_
      apply Nat.mul_le_mul_left
      exact (Nat.add_le_add h1 h2).trans_eq (sum_sdiff hN)

/-- In each coordinate the selected tuples use distinct child windows. -/
theorem disjoint_tuples {ι β : Type*} [Nonempty ι] [Fintype ι] [DecidableEq β]
    (A : Finset (ι → β)) :
    ∃ S ⊆ A, (∀ i, Set.InjOn (fun x : ι → β => x i) S) ∧
      A.card ^ 2 ≤ S.card * (∑ x ∈ A, (A.filter fun y => ∃ i, x i = y i).card) := by
  obtain ⟨S,hS,hi,hk⟩ := disjoint_trials A (fun x y => ∃ i, x i = y i)
    (fun _ => ⟨Classical.arbitrary ι,rfl⟩) (fun _ _ ⟨i,h⟩ => ⟨i,h.symm⟩)
  refine ⟨S,hS,fun i _ hx _ hy h => ?_,hk⟩
  exact by_contra fun hne => hi hx hy hne ⟨i,h⟩

open Real Filter

private theorem trial_growth {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (m : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ y d k : ℝ, 0 ≤ k →
      c * √M ≤ y → d ≤ C * √M * (1+log M)^m → y^2 ≤ k*d → M^(1/3:ℝ) ≤ k := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (by norm_num : (0:ℝ) < 1/6)).bound
    (by positivity : 0 < c^2 / (C * 2^m))
  filter_upwards [h, eventually_gt_atTop 0, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with M hM hp hl y d k hk hy hd hi
  have hlog : 0 < log M := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, abs_of_pos (by positivity :
    0 < M^(1/6:ℝ)), abs_of_nonneg (by positivity : 0 ≤ (log M)^m)] at hM
  have h1 : C * (1+log M)^m ≤ c^2 * M^(1/6:ℝ) := by
    calc
      _ ≤ C * (2*log M)^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC.le
      _ = C * 2^m * (log M)^m := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        have h2 := mul_le_mul_of_nonneg_left hM (show 0 ≤ C * 2^m by positivity)
        rwa [← mul_assoc (C * 2^m), mul_div_cancel₀ _ (by positivity : C * 2^m ≠ 0)] at h2
  have h2 : M^(1/3:ℝ) * M^(1/6:ℝ) = √M := by
    rw [← Real.rpow_add hp, Real.sqrt_eq_rpow]; norm_num
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √M * c^2 * M^(1/6:ℝ))
  calc
    _ = (c * √M)^2 := by linear_combination √M * c^2 * h2
    _ ≤ y^2 := pow_le_pow_left₀ (by positivity) hy _
    _ ≤ k*d := hi
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hk
      exact hd.trans (by linarith [mul_le_mul_of_nonneg_left h1 (sqrt_nonneg M)])

/-- The count and conflict bounds from the bridge construction yield at least
M^(1/3) trials, simultaneously disjoint in every coordinate. -/
theorem many_disjoint_tuples {ι β : Type*} [Nonempty ι] [Fintype ι] [DecidableEq β]
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (m : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ A : Finset (ι → β), c * √M ≤ A.card →
      (∑ x ∈ A, ((A.filter fun y => ∃ i, x i = y i).card : ℝ)) ≤ C * √M * (1+log M)^m →
      ∃ S ⊆ A, (∀ i, Set.InjOn (fun x : ι → β => x i) S) ∧ M^(1/3:ℝ) ≤ S.card := by
  filter_upwards [trial_growth hc hC m] with M h A hy hd
  obtain ⟨S,hS,hi,hk⟩ := disjoint_tuples A
  exact ⟨S,hS,hi,h _ _ _ (by positivity) hy hd (by exact_mod_cast hk)⟩

end OracleCount.PseudoRegular
