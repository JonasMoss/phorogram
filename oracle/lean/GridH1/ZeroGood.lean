module

public import GridH1.VisitGood

/-! # Quiet cells with a knot, inside a small part of [0,1]

`good_cells_in` for windows inside a set 𝔅 of at most K dyadic cells of depth e. The energy of the
curve has mean of order K, and the bound is of order K √(2^m) μ^β. Here K can be much smaller than
n^(1/3). This is needed near a zero of f, where the energy per observation is not the same as in
the rest of [0,1]. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {β : ℝ} {e m : ℕ} {E : ℝ} {v : ℝ → ℝ}

private theorem child_card {d : ℕ} (hv : HasEnergyOn v 0 1 E) (s : Finset (Fin (2^(d+1))))
    (hs : ∀ i ∈ s, ¬ HasEnergyOn v (left d (i.val/2)) (right d (i.val/2)) 1) :
    (s.card:ℝ) ≤ 2*E := by
  let c := s.image Fin.val
  let p := c.image fun i => i/2
  have h (k : ℕ) (hk : k ∈ p) : k < 2^d ∧ ¬ HasEnergyOn v (left d k) (right d k) 1 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨parent_valid l.isLt, hs l hl⟩
  have hb := hv.failing_card (level_intervals p (fun k hk => (h k hk).1))
    (fun i => (h i i.property).2)
  rw [Fintype.card_coe] at hb
  have hc : s.card ≤ 2*p.card := by
    rw [← Finset.card_image_of_injective s Fin.val_injective]
    exact children_card c
  exact le_trans (by exact_mod_cast hc : (s.card:ℝ) ≤ 2*(p.card:ℝ))
    (mul_le_mul_of_nonneg_left hb (by norm_num))

/-- `energy_stopping` with the bound 2 E at every depth below the first one. -/
theorem energy_stopping_below (hv : HasEnergyOn v 0 1 E) (d J : ℕ) :
    ∃ s : ∀ j : ℕ, Finset (Fin (2^(d+j))),
      (∀ j ≤ J, j ≠ 0 → ((s j).card:ℝ) ≤ 2*E) ∧
      (∀ j ≤ J, ∀ i ∈ s j, j = J ∨
        HasEnergyOn v (left (d+j) i) (left (d+j) i + width (d+j)) 1) ∧
      ∀ x ∈ Ioc (0:ℝ) 1, ∃ j ≤ J, ∃ i ∈ s j,
        x ∈ Ioc (left (d+j) i) (left (d+j) i + width (d+j)) := by
  have stop_right (d i : ℕ) : left d i + width d = right d i := by
    rw [← right_sub_left d i, add_sub_cancel]
  let pass (j i : ℕ) := HasEnergyOn v (left (d+j) i) (right (d+j) i) 1
  let s (j : ℕ) := Finset.univ.filter fun i : Fin (2^(d+j)) =>
    (j = J ∨ pass j i) ∧ (j = 0 ∨ ¬ pass (j-1) (i.val/2))
  have hs (j : ℕ) (i : Fin (2^(d+j))) :
      i ∈ s j ↔ (j = J ∨ pass j i) ∧ (j = 0 ∨ ¬ pass (j-1) (i.val/2)) := by simp [s]
  refine ⟨s, ?_, ?_, ?_⟩
  · rintro (_ | j) _ hj0
    · exact (hj0 rfl).elim
    · exact child_card (d := d+j) hv (s (j+1))
        (fun i hi => ((hs (j+1) i).mp hi).2.resolve_left (Nat.succ_ne_zero j))
  · intro j _ i hi
    rw [stop_right]
    exact ((hs j i).mp hi).1
  · intro x hx
    simp_rw [stop_right]
    have cover (j : ℕ) (hj : j ≤ J) (i : Fin (2^(d+j)))
        (hx' : x ∈ Ioc (left (d+j) i) (right (d+j) i)) (hp : j = J ∨ pass j i) :
        ∃ k ≤ J, ∃ l ∈ s k, x ∈ Ioc (left (d+k) l) (right (d+k) l) := by
      induction j with
      | zero => exact ⟨0, hj, i, (hs 0 i).mpr ⟨hp, Or.inl rfl⟩, hx'⟩
      | succ j ih =>
        by_cases hf : pass j (i.val/2)
        · exact ih (by omega) ⟨i.val/2, parent_valid i.isLt⟩
            (Ioc_subset_Ioc (parent_left (d+j) i) (parent_right _ _) hx') (Or.inr hf)
        · exact ⟨j+1, hj, i, (hs _ i).mpr ⟨hp, Or.inr hf⟩, hx'⟩
    obtain ⟨k, hk, hmem⟩ := Dyadic.level_covers_Ioc (d+J) hx
    exact cover J le_rfl ⟨k, hk⟩ hmem (Or.inl rfl)

/-- `share_power` when at most M of the shares are not zero. -/
theorem share_power_few {p μ M : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hμ : 0 < μ) {N : ℕ}
    (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ M*μ)
    (hM : ((Finset.univ.filter fun i => x i ≠ 0).card:ℝ) ≤ M) : ∑ i, x i^p ≤ 2*M*μ^p := by
  have h (i) : x i^p ≤ μ^p*(1 + x i/μ) := by
    have h1 : x i^p = μ^p*(x i/μ)^p := by
      rw [← mul_rpow hμ.le (div_nonneg (hx i) hμ.le), mul_div_cancel₀ _ hμ.ne']
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := div_nonneg (hx i) hμ.le
    rcases le_total (x i/μ) 1 with h3 | h3
    · linarith [rpow_le_one h2 h3 hp.le]
    · have := rpow_le_rpow_of_exponent_le h3 hp1
      rw [rpow_one] at this; linarith
  set S := Finset.univ.filter fun i => x i ≠ 0
  have h0 : ∑ i, x i^p = ∑ i ∈ S, x i^p := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
    have : x i = 0 := by
      by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [this, zero_rpow hp.ne']
  rw [h0]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
  have h1 : ∑ i ∈ S, x i ≤ M*μ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => hx i).trans hs
  have h2 : (∑ i ∈ S, x i)/μ ≤ M := by rw [div_le_iff₀ hμ]; exact h1
  have h3 : 0 ≤ μ^p := by positivity
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  nlinarith

theorem cellOf_eq {N k : ℕ} {x : ℝ} (hx : x ∈ Ioc (left N k) (right N k)) :
    0 < x ∧ cellOf N x = k := by
  have h0 := (left_nonneg N k).trans_lt hx.1
  have h1 := width_mul N
  have h2 : (0:ℝ) < 2^N := by positivity
  push_cast at h1
  refine ⟨h0, cellOf_unique h0 ?_ ?_⟩
  · have := mul_lt_mul_of_pos_right hx.1 h2
    unfold left at this
    calc (k:ℝ) = k*width N*2^N := by rw [mul_assoc, mul_comm (width N), h1, mul_one]
      _ < _ := this
  · have := mul_le_mul_of_nonneg_right hx.2 h2.le
    unfold right left at this
    push_cast at this
    calc _ ≤ ((k:ℝ)+1)*width N*2^N := this
      _ = _ := by rw [mul_assoc, mul_comm (width N), h1, mul_one]

/-- A cell inside a window is a descendant of the window. -/
theorem node_div {j i k : ℕ} (hj : j ≤ m) (h1 : left (e+j) i ≤ left (e+m) k)
    (h2 : right (e+m) k ≤ left (e+j) i + width (e+j)) : i = k/2^(m-j) := by
  obtain ⟨hx, h3⟩ := cellOf_eq (N := e+m) (k := k) ⟨left_lt_right _ _, le_rfl⟩
  have h4 : cellOf (e+j) (right (e+m) k) = i := by
    refine (cellOf_eq ⟨h1.trans_lt (left_lt_right _ _), ?_⟩).2
    have := right_sub_left (e+j) i
    linarith
  have h5 := cellOf_div (N := e+m) (j := m-j) (by omega) hx
  rw [h3, show e+m-(m-j) = e+j by omega, h4] at h5
  exact h5.symm

/-- At most K cells of depth e, with at most K 2^(-j) + 2 ancestors j levels higher. -/
structure Block (e : ℕ) (K : ℝ) (Q : Finset ℕ) : Prop where
  card : (Q.card:ℝ) ≤ K
  up : ∀ j ≤ e, ((Q.image fun l => l/2^j).card:ℝ) ≤ K*(1/2)^j + 2

/-- Only windows inside the block have a share, and there are at most K 2^j of them. -/
theorem block_nodes {K : ℝ} {Q S₀ : Finset ℕ} (hQ : (Q.card:ℝ) ≤ K)
    (hS : ∀ k ∈ S₀, k/2^m ∈ Q) {j : ℕ} (hj : j ≤ m) :
    ((Finset.univ.filter fun i : Fin (2^(e+j)) => (inNode e m j i S₀).Nonempty).card:ℝ) ≤
      K*2^j := by
  set F := Finset.univ.filter fun i : Fin (2^(e+j)) => (inNode e m j i S₀).Nonempty
  have h1 : F.image Fin.val ⊆ Q.biUnion fun q => (Finset.range (2^j)).image fun r => 2^j*q+r := by
    intro i hi
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hi').2
    obtain ⟨hk, h1, h2⟩ := Finset.mem_filter.mp hk
    have h3 := node_div hj h1 h2
    refine Finset.mem_biUnion.mpr ⟨_, hS k hk, Finset.mem_image.mpr ⟨i'.val%2^j,
      Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩⟩
    have h4 : k/2^m = i'.val/2^j := by
      rw [h3, Nat.div_div_eq_div_mul, ← pow_add, Nat.sub_add_cancel hj]
    rw [h4]; exact Nat.div_add_mod _ _
  have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ (2^j) fun q _ =>
    Finset.card_image_le.trans (Finset.card_range _).le)
  rw [Finset.card_image_of_injective _ Fin.val_injective] at h2
  calc (F.card:ℝ) ≤ (Q.card*2^j:ℕ) := by exact_mod_cast h2
    _ ≤ _ := by push_cast; gcongr

/-- The shares of all windows add up to the share of S₀. -/
theorem block_shares {K μ : ℝ} {S₀ : Finset ℕ} (hS : (S₀.card:ℝ) ≤ μ*(K*2^m)) (j : ℕ) :
    ∑ i : Fin (2^(e+j)), nodeShare e m j i S₀ ≤ K*2^j*μ := by
  have h1 := nodeShare_sum (d := e) (m := m) j S₀ (μ := S₀.card/2^(e+m))
    (by rw [div_mul_cancel₀ _ (by positivity)])
  refine h1.trans ?_
  push_cast
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc (2:ℝ)^(e+j)*S₀.card ≤ 2^(e+j)*(μ*(K*2^m)) := by gcongr
    _ = _ := by rw [pow_add, pow_add]; ring

end OracleCount.GridH1
