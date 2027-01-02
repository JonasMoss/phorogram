module
public import Penalised.FastEventPhase
import Mathlib.Tactic

/-! Finite indices for the physical tile lattice and the two boundary
strips on a slope. The strip bound is independent of the phase and
physical scale, even when no whole tile is eligible. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawLattice
open Real Set EventPhase Classical

def last (h τ : ℝ) : ℤ := ⌈1/(h*τ)⌉

def grid (h τ : ℝ) := Finset.Icc (-1 : ℤ) (last h τ)

def Eligible (h τ s p q B : ℝ) (k : ℤ) : Prop :=
  p+B*h ≤ origin h τ s k ∧ origin h τ s k+h*τ+B*h ≤ q

def Meets (h τ s p q : ℝ) (k : ℤ) : Prop :=
  ∃ x ∈ Icc p q, x ∈ Ioo (origin h τ s k) (origin h τ s k+h*τ)

def eligible (h τ s p q B : ℝ) :=
  (grid h τ).filter (Eligible h τ s p q B)

def boundary (h τ s p q B : ℝ) :=
  (grid h τ).filter fun k => Meets h τ s p q k ∧ ¬ Eligible h τ s p q B k

def edgeCount (B τ : ℝ) : ℕ := ⌈B/τ⌉₊ + 1

variable {h τ s p q B x : ℝ} {k : ℤ} {D : Set ℝ}

theorem last_covers (hh : 0 < h) (ht : 0 < τ) :
    1 ≤ (last h τ : ℝ)*h*τ := by
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos hh ht)).mp (Int.le_ceil _)

theorem grid_card (hh : 0 < h) (ht : 0 < τ) :
    ((grid h τ).card:ℝ) ≤ 1/(h*τ)+3 := by
  have hn : 0 ≤ last h τ := Int.ceil_nonneg (by positivity)
  have he : (((grid h τ).card : ℤ) : ℝ) = (last h τ : ℝ)+2 := by
    rw [grid,Int.card_Icc,Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  push_cast at he
  rw [he]
  unfold last
  linarith only [Int.ceil_lt_add_one (1/(h*τ))]

theorem mem_grid (hh : 0 < h) (ht : 0 < τ) (hD : D ⊆ Ioo 0 τ)
    (hx : x ∈ Icc (0:ℝ) 1) (hs : s ∈ Ico 0 (h*τ))
    (hk : (x-origin h τ s k)/h ∈ D) : k ∈ grid h τ :=
  index_mem hh ht hD (last_covers hh ht) hx hs hk

@[simp] theorem mem_eligible : k ∈ eligible h τ s p q B ↔
    k ∈ grid h τ ∧ Eligible h τ s p q B k :=
  Finset.mem_filter

@[simp] theorem mem_boundary : k ∈ boundary h τ s p q B ↔
    k ∈ grid h τ ∧ Meets h τ s p q k ∧ ¬ Eligible h τ s p q B k :=
  Finset.mem_filter

theorem eligible_card (hh : 0 < h) (ht : 0 < τ) (s p q B : ℝ) :
    ((eligible h τ s p q B).card:ℝ) ≤ 1/(h*τ)+3 :=
  le_trans (Nat.cast_le.mpr (Finset.card_filter_le ..)) (grid_card hh ht)

theorem Eligible.buffer (he : Eligible h τ s p q B k) :
    Icc (origin h τ s k-B*h) (origin h τ s k+h*τ+B*h) ⊆ Icc p q :=
  Icc_subset_Icc (le_sub_iff_add_le.mpr he.1) he.2

theorem Eligible.tile (he : Eligible h τ s p q B k) (hh : 0 < h) (hB : 0 ≤ B) :
    Icc (origin h τ s k) (origin h τ s k+h*τ) ⊆ Icc p q :=
  (Icc_subset_Icc (sub_le_self _ (mul_nonneg hB hh.le))
    (le_add_of_nonneg_right (mul_nonneg hB hh.le))).trans he.buffer

theorem Eligible.unit (he : Eligible h τ s p q B k) (hh : 0 < h) (hB : 0 ≤ B)
    (hp : 0 ≤ p) (hq : q ≤ 1) :
    0 ≤ origin h τ s k ∧ origin h τ s k+h*τ ≤ 1 :=
  ⟨hp.trans ((le_add_of_nonneg_right (mul_nonneg hB hh.le)).trans he.1),
    (le_add_of_nonneg_right (mul_nonneg hB hh.le)).trans (he.2.trans hq)⟩

theorem Eligible.inside (he : Eligible h τ s p q B k) (hh : 0 < h)
    (hD : D ⊆ Ioo 0 τ) (hx : (x-origin h τ s k)/h ∈ D) :
    x ∈ Ioo (p+B*h) (q-B*h) := by
  obtain ⟨hl,hr⟩ := EventPhase.inside hh hD hx
  exact ⟨he.1.trans_lt hl,hr.trans_le (le_sub_iff_add_le.mpr he.2)⟩

/-- The full tile of a point beyond the two boundary strips is eligible. -/
theorem eligible_of_deep (hh : 0 < h) (ht : 0 < τ)
    (hD : D ⊆ Ioo 0 τ) (hs : s ∈ Ico 0 (h*τ)) (hx : x ∈ Icc (0:ℝ) 1)
    (hd : x ∈ Icc (p+(B+τ)*h) (q-(B+τ)*h))
    (hk : (x-origin h τ s k)/h ∈ D) : k ∈ eligible h τ s p q B := by
  obtain ⟨hl,hr⟩ := EventPhase.inside hh hD hk
  exact mem_eligible.mpr ⟨mem_grid hh ht hD hx hs hk,by linarith only [hd.1,hr],
    by linarith only [hd.2,hl]⟩

theorem locate (hh : 0 < h) (ht : 0 < τ) (hD : D ⊆ Ioo 0 τ)
    (hp : 0 ≤ p) (hq : q ≤ 1) (hs : s ∈ Ico 0 (h*τ))
    (hx : x ∈ Icc p q) (hk : (x-origin h τ s k)/h ∈ D) (B : ℝ) :
    k ∈ eligible h τ s p q B ∨ k ∈ boundary h τ s p q B := by
  have hg := mem_grid hh ht hD (Icc_subset_Icc hp hq hx) hs hk
  by_cases he : Eligible h τ s p q B k
  · exact .inl (mem_eligible.mpr ⟨hg,he⟩)
  exact .inr (mem_boundary.mpr ⟨hg,⟨x,hx,EventPhase.inside hh hD hk⟩,he⟩)

/-- A strip of width (B+τ)h contains at most one plus the rounded-up
buffer length in tile units. Starting the count at the smallest index
avoids any rounding of the phase. -/
theorem strip_card {J : Finset ℤ} {a : ℝ} (hh : 0 < h) (ht : 0 < τ)
    (hv : ∀ j ∈ J, origin h τ s j ∈ Ioo a (a+(B+τ)*h)) :
    J.card ≤ edgeCount B τ := by
  rcases J.eq_empty_or_nonempty with rfl|hn
  · exact Nat.zero_le _
  let i := J.min' hn
  have hi := (hv i (J.min'_mem hn)).1
  have hw : B ≤ (⌈B/τ⌉₊:ℝ)*τ := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hspan : (B+τ)*h ≤ (edgeCount B τ:ℝ)*(h*τ) := by
    unfold edgeCount
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hw hh.le]
  have hs : J ⊆ Finset.Ico i (i+(edgeCount B τ:ℤ)) := by
    intro j hj
    refine Finset.mem_Ico.mpr ⟨J.min'_le j hj,?_⟩
    apply (Int.cast_lt (R := ℝ)).mp
    apply lt_of_mul_lt_mul_right _ (mul_pos hh ht).le
    have hj' := (hv j hj).2
    unfold origin at hi hj'
    push_cast
    linarith only [hi,hj',hspan]
  refine (Finset.card_le_card hs).trans_eq ?_
  rw [Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast]

/-- Only origins in the two strips next to the endpoints can witness
an excluded tile meeting the slope. The two strips may overlap. -/
theorem boundary_card (hh : 0 < h) (ht : 0 < τ) (s p q B : ℝ) :
    (boundary h τ s p q B).card ≤ 2*edgeCount B τ := by
  let J := boundary h τ s p q B
  let A := J.filter fun k => origin h τ s k < p+B*h
  let C := J.filter fun k => q < origin h τ s k+h*τ+B*h
  have hs : J ⊆ A ∪ C := by
    intro k hk
    have he := (mem_boundary.mp hk).2.2
    refine Finset.mem_union.mpr ?_
    rcases lt_or_ge (origin h τ s k) (p+B*h) with hl|hl
    · exact .inl (Finset.mem_filter.mpr ⟨hk,hl⟩)
    exact .inr (Finset.mem_filter.mpr ⟨hk,lt_of_not_ge fun hr => he ⟨hl,hr⟩⟩)
  rw [two_mul]
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le A C).trans (add_le_add
    (strip_card (s := s) (a := p-h*τ) hh ht ?_)
    (strip_card (s := s) (a := q-(B+τ)*h) hh ht ?_)))
  · intro k hk
    obtain ⟨hk,hl⟩ := Finset.mem_filter.mp hk
    obtain ⟨x,hx,htile⟩ := (mem_boundary.mp hk).2.1
    exact ⟨by linarith only [hx.1,htile.2],by linarith only [hl]⟩
  intro k hk
  obtain ⟨hk,hr⟩ := Finset.mem_filter.mp hk
  obtain ⟨x,hx,htile⟩ := (mem_boundary.mp hk).2.1
  exact ⟨by linarith only [hr],by linarith only [hx.2,htile.1]⟩

theorem boundary_bound (hh : 0 < h) (ht : 0 < τ) (hB : 0 ≤ B) (s p q : ℝ) :
    ((boundary h τ s p q B).card:ℝ) ≤ 2*(B/τ+2) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (boundary_card hh ht s p q B)
  unfold edgeCount at hc
  push_cast at hc
  linarith only [hc,Nat.ceil_lt_add_one (div_nonneg hB ht.le)]

/-- The physical window for a tile has length (2B+τ)h and is contained
in the slope. In particular, any of the smaller buffers used by the
local estimates can be substituted for B. -/
theorem Eligible.window (he : Eligible h τ s p q B k) (hh : 0 < h)
    {A : ℝ} (hA : A ≤ B) :
    let y := origin h τ s k
    p ≤ y-A*h ∧ y+h*τ+A*h ≤ q ∧ (y+h*τ+A*h)-(y-A*h) = (2*A+τ)*h := by
  have h := mul_le_mul_of_nonneg_right hA hh.le
  exact ⟨le_sub_iff_add_le.mpr ((add_le_add_right h _).trans he.1),
    (add_le_add_right h _).trans he.2,by ring⟩

/-- A point on the slope that is lost by restricting to eligible
tiles must be close to an endpoint of the slope. -/
theorem boundary_point (hk : k ∈ boundary h τ s p q B)
    (hx : x ∈ Icc p q) (hi : x ∈ Ioo (origin h τ s k) (origin h τ s k+h*τ)) :
    x ∈ Ico p (p+(B+τ)*h) ∪ Ioc (q-(B+τ)*h) q := by
  have he := (mem_boundary.mp hk).2.2
  rcases lt_or_ge (origin h τ s k) (p+B*h) with h|h
  · exact .inl ⟨hx.1,by linarith only [h,hi.2]⟩
  have hr := lt_of_not_ge fun hr => he ⟨h,hr⟩
  exact .inr ⟨by linarith only [hi.1,hr],hx.2⟩

end OracleCount.Penalised.Extreme.Fast.RawLattice
