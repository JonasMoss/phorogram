module

public import PhiFinite.CellsDefs
public import PhiFinite.LawBeta
import Mathlib.Tactic

/-! # A chain on a finer mesh

Stage 6, part A, in `oracle/notes/phi-law-finite.md`. The chain of the mesh pd becomes a partition
of the mesh d by k ↦ pk. The kinks stay the same (`spread_kink`, `spread_short`), the cost is at
most the least cost with penalties (`spread_cost`), and β is a mean over the paths on the finer
mesh (`beta_group`). -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path cst tot best lo hi wid Slp cellSlope stepOf stepOf_cst tot_add tot_bin
  tot_self tot_congr)

theorem chain_part (δ e : ℝ) (S : Set ℕ) {M : ℕ} (hM : 0 < M) (g : ℕ → ℝ) :
    Part (chain δ e S M g) M :=
  ⟨zero_mem_pts _ _, by rw [chain, pts_pos _ hM]; exact Finset.mem_insert_self _ _,
    fun _ hk => pts_le hk⟩

section
variable {d : ℝ} {p : ℕ} {P : Finset ℕ} {i j k M : ℕ}

theorem mem_spread (hp : 0 < p) : p * k ∈ spread p P ↔ k ∈ P := by
  rw [spread, Finset.mem_image]
  exact ⟨fun ⟨l, h, e⟩ => Nat.eq_of_mul_eq_mul_left hp e ▸ h, fun h => ⟨k, h, rfl⟩⟩

theorem spread_part (hp : 0 < p) (h : Part P M) : Part (spread p P) (p*M) := by
  refine ⟨?_, (mem_spread hp).2 h.2.1, fun k hk => ?_⟩
  · have := (mem_spread hp).2 h.1
    rwa [mul_zero] at this
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk
    exact Nat.mul_le_mul_left p (h.2.2 l hl)

theorem spread_next (hp : 0 < p) : Next (spread p P) (p*i) (p*j) ↔ Next P i j := by
  unfold Next
  rw [mem_spread hp, mem_spread hp, Nat.mul_lt_mul_left hp]
  simp only [spread, Finset.forall_mem_image, Nat.mul_le_mul_left_iff hp]

theorem psum_group (p : ℕ) (g : ℕ → ℝ) (i : ℕ) :
    psum (groupSum p g) i = (√p)⁻¹ * psum g (p*i) := by
  induction i with
  | zero => simp [psum]
  | succ i ih =>
    rw [psum_succ, ih, groupSum, ← mul_add, mul_add_one, psum, psum, Finset.sum_range_add,
      Finset.sum_range]
    congr 2
    exact (Finset.sum_range fun r => g (p*i+r)).symm ▸ rfl

/-- The slopes in the units of the mesh. -/
theorem slope_group (hp : 0 < p) (g : ℕ → ℝ) (i j : ℕ) :
    MeshExcess.slope g (p*i) (p*j) = MeshExcess.slope (groupSum p g) i j / √p := by
  have h1 : (0:ℝ) < p := Nat.cast_pos.2 hp
  have h2 := Real.sqrt_pos.2 h1
  have h3 := Real.mul_self_sqrt h1.le
  rw [MeshExcess.slope, MeshExcess.slope, psum_group p, psum_group p]
  push_cast
  rw [← mul_sub, ← mul_sub, inv_mul_eq_div, div_div, div_div]
  have h4 : √(p:ℝ) * (((j:ℝ) - i) * √p) = p * ((j:ℝ) - i) := by linear_combination ((j:ℝ)-i) * h3
  rw [h4]

open scoped Classical in
theorem spread_sum (hp : 0 < p) (g : ℕ → ℝ) (P : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop) :
    kinkSum d g (spread p P) Q =
      kinkSum (p*d) (groupSum p g) P fun i q j => Q (p*i) (p*q) (p*j) := by
  unfold kinkSum
  symm
  refine Finset.sum_bij (fun x _ => (p*x.1, p*x.2.1, p*x.2.2)) (fun x hx => ?_)
    (fun x _ y _ h => ?_) (fun y hy => ?_) fun x _ => ?_
  · rw [Finset.mem_filter] at hx ⊢
    obtain ⟨-, h1, h2, h3⟩ := hx
    have h1' := (spread_next hp).2 h1
    have h2' := (spread_next hp).2 h2
    exact ⟨Finset.mem_product.2 ⟨h1'.1, Finset.mem_product.2 ⟨h1'.2.1, h2'.2.1⟩⟩, h1', h2', h3⟩
  · obtain ⟨x1, x2, x3⟩ := x
    obtain ⟨y1, y2, y3⟩ := y
    simp only [Prod.mk.injEq, Nat.mul_right_inj hp.ne'] at h ⊢
    exact h
  · rw [Finset.mem_filter] at hy
    obtain ⟨y1, y2, y3⟩ := y
    obtain ⟨-, h1, h2, h3⟩ := hy
    dsimp only at h1 h2 h3
    obtain ⟨x1, -, rfl⟩ := Finset.mem_image.1 h1.1
    obtain ⟨x2, -, rfl⟩ := Finset.mem_image.1 h1.2.1
    obtain ⟨x3, -, rfl⟩ := Finset.mem_image.1 h2.2.1
    have h1' := (spread_next hp).1 h1
    have h2' := (spread_next hp).1 h2
    refine ⟨(x1, x2, x3), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.2 ⟨h1'.1, Finset.mem_product.2 ⟨h1'.2.1, h2'.2.1⟩⟩, h1', h2', h3⟩
  · dsimp only
    have h1 : (0:ℝ) < p := Nat.cast_pos.2 hp
    rw [slope_group hp, slope_group hp, ← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.2 h1),
      Real.sqrt_mul h1.le, div_div]

/-- The kinks do not change if the chain is seen on the finer mesh. -/
theorem spread_kink (hd : 0 < d) (hp : 0 < p) (g : ℕ → ℝ) (P : Finset ℕ) :
    kinkSum d g (spread p P) (fun _ _ _ => True) =
      kinkSum (p*d) (groupSum p g) P (fun _ _ _ => True) :=
  have _ := hd
  spread_sum hp g P _

theorem spread_short (hd : 0 < d) (hp : 0 < p) (ρ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) :
    shortKink d ρ g (spread p P) = shortKink (p*d) ρ (groupSum p g) P := by
  have _ := hd
  unfold shortKink
  rw [spread_sum hp]
  congr 1
  funext i q j
  push_cast
  rw [show d * ((p:ℝ)*q - p*i) = p*d*((q:ℝ) - i) by ring,
    show d * ((p:ℝ)*j - p*q) = p*d*((j:ℝ) - q) by ring]

/-- One bin. -/
theorem spread_step (hd : 0 < d) (hp : 0 < p) (g : ℕ → ℝ) (h : i < j) :
    stepOf (cst d (path d g)) (p*i) (p*j) =
      baseCost (p*d * √(p*d)) (groupSum p g) i j := by
  have h1 : (0:ℝ) < p := Nat.cast_pos.2 hp
  have h2 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  rw [stepOf_cst hd ((Nat.mul_lt_mul_left hp).2 h), baseCost, psum_group p, psum_group p, wid,
    ← mul_sub, mul_pow (√(p:ℝ))⁻¹, inv_pow, Real.sq_sqrt h1.le, mul_pow _ √(p*d),
    Real.sq_sqrt (by positivity)]
  have h3 : path d g (p*j) - path d g (p*i) = √d * (psum g (p*j) - psum g (p*i)) := by
    rw [path, path, psum, psum]; ring
  rw [h3, mul_pow, Real.sq_sqrt hd.le]
  push_cast
  rw [← mul_sub]
  field_simp
  ring

theorem spread_opt (hd : 0 < d) (hp : 0 < p) (g : ℕ → ℝ) {c : ℕ → ℕ → ℝ}
    (hc : ∀ i j, i < j → baseCost (p*d * √(p*d)) (groupSum p g) i j ≤ c i j) (m : ℕ) :
    tot (cst d (path d g)) (spread p (pts c m)) 0 (p*m) ≤ opt c m := by
  induction m using chain_ind c with
  | h0 => rw [mul_zero, tot_self, opt_zero]
  | hs m hm ih =>
    have h1 := prev_lt c hm
    have m0 : p*0 ∈ spread p (pts c m) := (mem_spread hp).2 (zero_mem_pts c m)
    have m0' : p*0 ∈ spread p (pts c (prev c m)) := (mem_spread hp).2 (zero_mem_pts c _)
    have m1 : p*prev c m ∈ spread p (pts c m) :=
      (mem_spread hp).2 (prev_mem (pts_self c m) hm)
    have m2 : p*m ∈ spread p (pts c m) :=
      (mem_spread hp).2 (by rw [pts_pos c hm]; exact Finset.mem_insert_self _ _)
    have h2 : ∀ k ∈ pts c m, prev c m < k → m ≤ k := fun k hk h => by
      rw [pts_pos c hm, Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exact le_rfl
      · exact absurd (pts_le hk) (not_le.2 h)
    rw [mul_zero] at m0 m0'
    rw [tot_add _ _ (Nat.zero_le _) (Nat.mul_le_mul_left p h1.le), opt_prev c hm]
    refine add_le_add (le_trans (le_of_eq ?_) ih) ?_
    · refine tot_congr m0 m1 (fun k _ hk => ?_) (Nat.zero_le _)
      constructor
      · intro h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
        refine (mem_spread hp).2 ?_
        rw [pts_pos c hm, Finset.mem_insert] at hl
        refine hl.resolve_left fun h => ?_
        exact absurd (Nat.le_of_mul_le_mul_left hk hp) (by omega)
      · intro h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
        exact (mem_spread hp).2 (by rw [pts_pos c hm]; exact Finset.mem_insert_of_mem hl)
    · rw [tot_bin m1 m2 fun k hk h => ?_, spread_step hd hp g h1]
      · exact hc _ _ h1
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk
        exact Nat.mul_le_mul_left p (h2 l hl (Nat.lt_of_mul_lt_mul_left h))

/-- The cost of the optimal chain, without penalty, tax and site costs. -/
theorem spread_cost {e : ℝ} (hd : 0 < d) (he : 0 < e) (hp : 0 < p) (S : Set ℕ) (hM : 0 < M)
    (g : ℕ → ℝ) :
    tot (cst d (path d g)) (spread p (chain (p*d) e S M (groupSum p g))) 0 (p*M) ≤
      opt (finCost (p*d) e (wall (p*d) e S M (groupSum p g)) (groupSum p g)) M := by
  have _ := hM
  have hpd : 0 < p*d := mul_pos (Nat.cast_pos.2 hp) hd
  refine spread_opt hd hp g (fun i j h => ?_) M
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  have h2 := wall_nonneg (S := S) (M := M) hpd he (groupSum p g) j
  have h3 (k : ℕ) : 0 ≤ flagF (groupSum p g) k := by unfold flagF; split_ifs <;> norm_num
  have h4 := h3 i
  have h5 := h3 j
  have h6 : 0 ≤ e / ((j:ℝ) - i) := by positivity
  have h7 : 0 ≤ √e * (p*d * √(p*d)) * ((j:ℝ) - i) *
      (flagF (groupSum p g) i + flagF (groupSum p g) j) := by positivity
  unfold finCost
  linarith

/-- β as a mean over the paths on the finer mesh. -/
theorem beta_group (hd : 0 < d) (hp : 0 < p) (e : ℝ) (S : Set ℕ) (M : ℕ) :
    beta (p*d) e S M =
      (∫ g, kinkSum d g (spread p (chain (p*d) e S M (groupSum p g))) (fun _ _ _ => True)
        ∂gaussLaw) / (d * (p*M : ℕ)) := by
  have _ := hd
  have h1 : ∫ g, kinkSum (p*d) g (chain (p*d) e S M g) (fun _ _ _ => True) ∂gaussLaw =
      ∫ g, kinkSum (p*d) (groupSum p g) (chain (p*d) e S M (groupSum p g)) (fun _ _ _ => True)
        ∂gaussLaw := by
    conv_lhs => rw [← gaussLaw_group hp]
    exact integral_map (groupSum_measurable p).aemeasurable
      (chain_kink_measurable (p*d) e S M).aestronglyMeasurable
  rw [beta, h1]
  simp only [spread_sum hp]
  push_cast
  congr 1
  ring

end
end OracleCount.PhiFinite
