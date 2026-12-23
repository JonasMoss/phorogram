module

public import PhiFinite.CellsSpread
import Mathlib.Tactic

/-! # The kinks and the mean slopes on cells

Stage 6, part A, in `oracle/notes/phi-law-finite.md`: Step 1 of section 8. J intervals of H cells
are laid over the partition π.

* `cells_le_kink`: the variation of the mean slopes is at most the sum of the kinks.
* `kink_le_cells`: a knot between two bins of at least 3H cells is seen by the mean slopes. So the
  difference is at most the sum over the knots with a shorter bin.
* `cellVar_near`: two partitions with similar mean slopes have a similar variation. -/

open Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (path slp lo hi wid Slp cellSlope path_sub lo_le lo_mem le_lo hi_spec hi_mem
  lt_hi hi_le lo_eq hi_eq same_bin)
variable {δ : ℝ} {g : ℕ → ℝ} {π : Finset ℕ} {m H J : ℕ}

theorem slp_slope (hδ : 0 < δ) (g : ℕ → ℝ) (i j : ℕ) :
    slp δ (path δ g) i j = MeshExcess.slope g i j / √δ := by
  have h1 := Real.sqrt_pos.2 hδ
  have h2 : path δ g j - path δ g i = √δ * (psum g j - psum g i) := by
    rw [path, path, psum, psum]; ring
  have h3 : ((j:ℝ) - i) * δ = √δ * (((j:ℝ) - i) * √δ) := by
    linear_combination -((j:ℝ) - i) * Real.mul_self_sqrt hδ.le
  rw [slp, wid, h2, MeshExcess.slope, div_div, h3, mul_div_mul_left _ _ h1.ne']

/-- The left bin of a knot p, seen from its last cell. -/
theorem Next.left_lo {i p : ℕ} (h : Next π i p) : lo π (p-1) = i ∧ hi π (p-1) = p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : ∀ k ∈ π, i < k → p ≤ k := fun k hk h => (h4 k hk).resolve_left (by omega)
  exact ⟨lo_eq h1 (by omega) (by omega) h5, hi_eq h2 (by omega) (by omega) h5⟩

/-- The right bin of a knot p, seen from its first cell. -/
theorem Next.right_lo {p j : ℕ} (h : Next π p j) : lo π p = p ∧ hi π p = j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : ∀ k ∈ π, p < k → j ≤ k := fun k hk h => (h4 k hk).resolve_left (by omega)
  exact ⟨lo_eq h1 le_rfl h3 h5, hi_eq h2 le_rfl h3 h5⟩

/-- The slope is constant on a bin. -/
theorem Next.slope_at {i j x : ℕ} (hδ : 0 < δ) (h : Next π i j) (h1 : i ≤ x) (h2 : x < j) :
    Slp δ (path δ g) π x = MeshExcess.slope g i j / √δ := by
  have h5 : ∀ k ∈ π, i < k → j ≤ k := fun k hk h' => (h.2.2.2 k hk).resolve_left (by omega)
  rw [Slp, lo_eq h.1 h1 h2 h5, hi_eq h.2.1 h1 h2 h5, slp_slope hδ]

/-- The knots with their neighbours. -/
def knots (P : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop) : Finset (ℕ × ℕ × ℕ) :=
  open scoped Classical in
  (P ×ˢ P ×ˢ P).filter fun x => Next P x.1 x.2.1 ∧ Next P x.2.1 x.2.2 ∧ Q x.1 x.2.1 x.2.2

open scoped Classical in
theorem mem_knots {Q : ℕ → ℕ → ℕ → Prop} {x : ℕ × ℕ × ℕ} :
    x ∈ knots π Q ↔ Next π x.1 x.2.1 ∧ Next π x.2.1 x.2.2 ∧ Q x.1 x.2.1 x.2.2 := by
  rw [knots, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun ⟨h1, h2, _⟩ => Finset.mem_product.2 ⟨h1.1, Finset.mem_product.2 ⟨h1.2.1, h2.2.1⟩⟩

theorem kinkSum_knots (δ : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) (Q : ℕ → ℕ → ℕ → Prop) :
    kinkSum δ g P Q = ∑ x ∈ knots P Q,
      |MeshExcess.slope g x.2.1 x.2.2 - MeshExcess.slope g x.1 x.2.1| / √δ := rfl

theorem sum_steps (F : ℕ → ℝ) (r H n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ x ∈ Finset.Ico (r + k*H) (r + (k+1)*H), F x =
      ∑ x ∈ Finset.Ico r (r + n*H), F x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right H n.le_succ) r)]

/-- The kinks as jumps of the slope from cell to cell. -/
theorem kink_jumps (hδ : 0 < δ) (g : ℕ → ℝ) (h : Part π m) :
    kinkSum δ g π (fun _ _ _ => True) = ∑ x ∈ Finset.range (m-1),
      |Slp δ (path δ g) π (x+1) - Slp δ (path δ g) π x| := by
  classical
  obtain ⟨h0, hm, hle⟩ := h
  have h1 : ∑ x ∈ (Finset.range (m-1)).filter (fun x => x+1 ∈ π),
      |Slp δ (path δ g) π (x+1) - Slp δ (path δ g) π x| = ∑ x ∈ Finset.range (m-1),
        |Slp δ (path δ g) π (x+1) - Slp δ (path δ g) π x| := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => ?_
    have h2 : x+1 ∉ π := fun h => hn (Finset.mem_filter.2 ⟨hx, h⟩)
    have h3 := same_bin (π := π) (x := x) (y := x+1) (by omega) fun k hk h => by
      rcases (Nat.succ_le_of_lt h).eq_or_lt with h' | h'
      · exact absurd hk (h' ▸ h2)
      · exact h'
    rw [Slp, Slp, h3.1, h3.2, sub_self, abs_zero]
  rw [← h1]
  rw [kinkSum_knots]
  refine Finset.sum_bij (fun x _ => x.2.1 - 1) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun p hp => ?_) fun x hx => ?_
  · obtain ⟨h2, h3, -⟩ := mem_knots.1 hx
    have a1 := h2.2.2.1
    have a2 := h3.2.2.1
    have a3 := hle _ h3.2.1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    rw [Nat.sub_add_cancel (by omega)]; exact h2.2.1
  · obtain ⟨h2, h3, -⟩ := mem_knots.1 hx
    obtain ⟨h2', h3', -⟩ := mem_knots.1 hy
    obtain ⟨x1, x2, x3⟩ := x
    obtain ⟨y1, y2, y3⟩ := y
    dsimp only at hxy h2 h3 h2' h3'
    have a1 := h2.2.2.1
    have a2 := h2'.2.2.1
    obtain rfl : x2 = y2 := by omega
    rw [h2.left_eq h2', h3.right_eq h3']
  · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hp
    rw [Finset.mem_range] at h2
    obtain ⟨i, -, hi⟩ := exists_left h3 h0 (by omega)
    obtain ⟨j, -, hj⟩ := exists_right h3 hm (by omega)
    exact ⟨(i, p+1, j), mem_knots.2 ⟨hi, hj, trivial⟩, rfl⟩
  · obtain ⟨h2, h3, -⟩ := mem_knots.1 hx
    have a1 := h2.2.2.1
    rw [Nat.sub_add_cancel (by omega), h3.slope_at hδ le_rfl h3.2.2.1,
      h2.slope_at hδ (by omega) (by omega), ← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.2 hδ)]

/-- **Step 1, first half.** Averages have less variation. -/
theorem cells_le_kink (hδ : 0 < δ) (g : ℕ → ℝ) (hH : 0 < H) (h : Part π m) (hJ : J*H ≤ m) :
    cellVar δ (path δ g) π H J ≤ kinkSum δ g π (fun _ _ _ => True) := by
  rw [kink_jumps hδ g h]
  set s := Slp δ (path δ g) π
  set V := ∑ x ∈ Finset.range (m-1), |s (x+1) - s x|
  have hH' : (0:ℝ) < H := Nat.cast_pos.2 hH
  have h1 (k : ℕ) : cellSlope δ (path δ g) π (k*H) H = δ * ∑ r ∈ Finset.range H, s (k*H + r) := by
    rw [cellSlope, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h2 (k : ℕ) : |cellSlope δ (path δ g) π ((k+1)*H) H - cellSlope δ (path δ g) π (k*H) H| ≤
      δ * ∑ r ∈ Finset.range H, ∑ x ∈ Finset.Ico (r + k*H) (r + (k+1)*H), |s (x+1) - s x| := by
    rw [h1, h1, ← mul_sub, abs_mul, abs_of_pos hδ, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun r _ => ?_)) hδ.le
    rw [add_comm _ r, add_comm _ r, ← Finset.sum_Ico_sub s (Nat.add_le_add_left
      (Nat.mul_le_mul_right H k.le_succ) r)]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [cellVar, ← Finset.sum_div, div_le_iff₀ (mul_pos hH' hδ)]
  refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∀ r ∈ Finset.range H, ∑ k ∈ Finset.range (J-1),
      ∑ x ∈ Finset.Ico (r + k*H) (r + (k+1)*H), |s (x+1) - s x| ≤ V := fun r hr => by
    rw [Finset.mem_range] at hr
    rw [sum_steps]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    rcases Nat.eq_zero_or_pos J with rfl | hJ0
    · simp at hx; omega
    · have : (J-1)*H + H = J*H := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hJ0]
      omega
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  calc _ ≤ δ * (H * V) := mul_le_mul_of_nonneg_left h4 hδ.le
    _ = V * (H * δ) := by ring

/-- The mean slope on cells inside one bin. -/
theorem Next.cell {i j y : ℕ} (hδ : 0 < δ) (hH : 0 < H) (h : Next π i j) (h1 : i ≤ y)
    (h2 : y + H ≤ j) :
    cellSlope δ (path δ g) π y H / (H*δ) = MeshExcess.slope g i j / √δ := by
  have hH' : (0:ℝ) < H := Nat.cast_pos.2 hH
  have h3 : cellSlope δ (path δ g) π y H =
      ∑ _x ∈ Finset.Ico y (y+H), δ * (MeshExcess.slope g i j / √δ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_Ico] at hx
    rw [h.slope_at hδ (by omega) (by omega)]
  rw [h3, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  field_simp

/-- **Step 1, second half.** A knot with two bins of at least 3H cells is seen by the cells. -/
theorem kink_le_cells (hδ : 0 < δ) (g : ℕ → ℝ) (hH : 0 < H) (h : Part π m) (hJ : m < J*H + H) :
    kinkSum δ g π (fun _ _ _ => True) ≤
      cellVar δ (path δ g) π H J + shortKink δ (3 * (H * δ)) g π := by
  classical
  refine (kinkSum_or (Q₁ := fun i p j => 3*H ≤ p - i ∧ 3*H ≤ j - p)
    (Q₂ := fun i p j => δ * ((p:ℝ) - i) < 3*(H*δ) ∨ δ * ((j:ℝ) - p) < 3*(H*δ))
    fun i p j h1 h2 _ => ?_).trans (add_le_add ?_ le_rfl)
  · have key {i j : ℕ} (hij : i < j) (hs : ¬ 3*H ≤ j - i) : δ * ((j:ℝ) - i) < 3*(H*δ) := by
      have a : j < i + 3*H := by omega
      have b : (j:ℝ) < i + 3*H := by exact_mod_cast a
      have c := mul_lt_mul_of_pos_left (show (j:ℝ) - i < 3*H by linarith) hδ
      linarith
    by_cases a : 3*H ≤ p - i
    · by_cases b : 3*H ≤ j - p
      · exact .inl ⟨a, b⟩
      · exact .inr (.inr (key h2.2.2.1 b))
    · exact .inr (.inl (key h1.2.2.1 a))
  set D : ℕ → ℝ := fun k => |cellSlope δ (path δ g) π ((k+1)*H) H -
    cellSlope δ (path δ g) π (k*H) H| / (H * δ)
  have hD (k : ℕ) : 0 ≤ D k := by positivity
  have hDe (k : ℕ) : D k = |cellSlope δ (path δ g) π ((k+1)*H) H / (H*δ) -
      cellSlope δ (path δ g) π (k*H) H / (H*δ)| := by
    rw [← sub_div, abs_div, abs_of_nonneg (show (0:ℝ) ≤ H*δ by positivity)]
  rw [kinkSum_knots]
  set T := knots π fun i p j => 3*H ≤ p - i ∧ 3*H ≤ j - p
  -- the interval that contains the knot
  have hT {x : ℕ × ℕ × ℕ} (hx : x ∈ T) : ∃ k, x.2.1 / H = k+1 ∧ k+2 < J ∧ (k+1)*H ≤ x.2.1 ∧
      x.2.1 < (k+2)*H ∧ Next π x.1 x.2.1 ∧ Next π x.2.1 x.2.2 ∧
      3*H ≤ x.2.1 - x.1 ∧ 3*H ≤ x.2.2 - x.2.1 := by
    obtain ⟨h1, h2, h3, h4⟩ := mem_knots.1 hx
    have a1 := h1.2.2.1
    have a2 := h2.2.2.1
    have a3 := h.2.2 _ h2.2.1
    have a4 : 1 ≤ x.2.1 / H := (Nat.one_le_div_iff hH).2 (by omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' a4
    have a5 := Nat.div_mul_le_self x.2.1 H
    have a6 := Nat.lt_div_mul_add (a := x.2.1) hH
    rw [hk] at a5 a6
    refine ⟨k, hk, ?_, a5, by linarith, h1, h2, h3, h4⟩
    refine Nat.lt_of_mul_lt_mul_right (a := H) ?_
    have : (k+2)*H = (k+1)*H + H := by ring
    omega
  have inj {x y : ℕ × ℕ × ℕ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x.2.1 / H ≤ y.2.1 / H + 1)
      (hyx : y.2.1 / H ≤ x.2.1 / H + 1) : x = y := by
    obtain ⟨k, e1, -, b1, b2, h1, h2, h3, h4⟩ := hT hx
    obtain ⟨l, e2, -, c1, c2, h1', h2', h3', h4'⟩ := hT hy
    obtain ⟨x1, x2, x3⟩ := x
    obtain ⟨y1, y2, y3⟩ := y
    dsimp only at *
    have n1 := h1.2.2.2 y2 h1'.2.1
    have n2 := h2.2.2.2 y2 h1'.2.1
    have n3 : (k+2)*H ≤ (l+1)*H + 2*H := by
      rw [← add_mul]; exact Nat.mul_le_mul_right H (by omega)
    have n4 : (l+2)*H ≤ (k+1)*H + 2*H := by
      rw [← add_mul]; exact Nat.mul_le_mul_right H (by omega)
    obtain rfl : x2 = y2 := by omega
    rw [h1.left_eq h1', h2.right_eq h2']
  have h1 : ∀ x ∈ T, |MeshExcess.slope g x.2.1 x.2.2 - MeshExcess.slope g x.1 x.2.1| / √δ ≤
      D (x.2.1/H - 1) + D (x.2.1/H) := fun x hx => by
    obtain ⟨k, e1, -, b1, b2, h1, h2, h3, h4⟩ := hT hx
    have a1 := h1.2.2.1
    have a2 := h2.2.2.1
    have m1 : (k+2)*H = (k+1)*H + H := by ring
    have m2 : (k+1)*H = k*H + H := by ring
    have c1 := h1.cell (g := g) (y := k*H) hδ hH (by omega) (by omega)
    have c2 := h2.cell (g := g) (y := (k+2)*H) hδ hH (by omega) (by omega)
    rw [e1, Nat.add_sub_cancel, hDe, hDe, c1, show k+1+1 = k+2 from rfl, c2,
      ← abs_of_pos (Real.sqrt_pos.2 hδ), ← abs_div, abs_of_pos (Real.sqrt_pos.2 hδ), sub_div]
    rw [add_comm]
    exact abs_sub_le _ _ _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib]
  have i1 : Set.InjOn (fun x : ℕ × ℕ × ℕ => x.2.1/H - 1) T := fun x hx y hy hxy => by
    obtain ⟨k, e1, -⟩ := hT hx
    obtain ⟨l, e2, -⟩ := hT hy
    dsimp only at hxy
    exact inj hx hy (by omega) (by omega)
  have i2 : Set.InjOn (fun x : ℕ × ℕ × ℕ => x.2.1/H) T := fun x hx y hy hxy => by
    dsimp only at hxy
    exact inj hx hy (by omega) (by omega)
  rw [← Finset.sum_image (f := D) i1, ← Finset.sum_image (f := D) i2, ← Finset.sum_union]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hD k
    rw [Finset.mem_range]
    rcases Finset.mem_union.1 hk with hk | hk <;> obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk <;>
      obtain ⟨l, e1, e2, -⟩ := hT hx <;> omega
  · rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hk'
    obtain ⟨l, e1, -⟩ := hT hx
    have := inj hx hy (by omega) (by omega)
    subst this
    omega

theorem cellVar_near (δ : ℝ) (hδ : 0 < δ) (W : ℕ → ℝ) (π π' : Finset ℕ) (H J : ℕ) :
    |cellVar δ W π H J - cellVar δ W π' H J| ≤ 2 * cellDiff δ W π π' H J := by
  have h0 : 0 ≤ H * δ := by positivity
  set a := fun k : ℕ => cellSlope δ W π (k*H) H
  set b := fun k : ℕ => cellSlope δ W π' (k*H) H
  set f := fun k : ℕ => |a k - b k| / (H*δ)
  have hf (k : ℕ) : 0 ≤ f k := by positivity
  have h1 : ∀ k ∈ Finset.range (J-1), |(|a (k+1) - a k| / (H*δ) - |b (k+1) - b k| / (H*δ))| ≤
      f (k+1) + f k := fun k _ => by
    rw [← sub_div, abs_div, abs_of_nonneg h0, ← add_div]
    refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans ?_) h0
    rw [show a (k+1) - a k - (b (k+1) - b k) = (a (k+1) - b (k+1)) - (a k - b k) by ring]
    exact abs_sub _ _
  have h2 : ∑ k ∈ Finset.range (J-1), f k ≤ ∑ k ∈ Finset.range J, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) fun k _ _ => hf k
  have h3 : ∑ k ∈ Finset.range (J-1), f (k+1) ≤ ∑ k ∈ Finset.range J, f k := by
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hJ
      rw [Nat.add_sub_cancel, Finset.sum_range_succ']
      linarith [hf 0]
  unfold cellVar cellDiff
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_add_distrib]
  linarith

end OracleCount.PhiFinite
