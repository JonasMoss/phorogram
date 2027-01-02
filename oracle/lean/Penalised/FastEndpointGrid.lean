module
public import Penalised.FastRawClip
import Mathlib.Tactic

/-! Closed clips at zero phase cover every point of a slope, including
contact at a single endpoint. The two strips discarded near the ends
have bounded tile counts independently of the scale. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointGrid
open Real Set EventPhase RawLattice Classical

def active (h τ p q : ℝ) :=
  (grid h τ).filter fun k =>
    ∃ x ∈ Icc p q, x ∈ Icc (origin h τ 0 k) (origin h τ 0 k + h*τ)

variable {h τ p q B x : ℝ} {k : ℤ}

@[simp] theorem mem_active : k ∈ active h τ p q ↔
    k ∈ grid h τ ∧ ∃ x ∈ Icc p q, x ∈ Icc (origin h τ 0 k) (origin h τ 0 k + h*τ) :=
  Finset.mem_filter

theorem active_card (hh : 0 < h) (ht : 0 < τ) (p q : ℝ) :
    ((active h τ p q).card:ℝ) ≤ 1/(h*τ)+3 :=
  (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans (grid_card hh ht)

theorem eligible_subset (hh : 0 < h) (ht : 0 < τ) (hB : 0 ≤ B) (p q : ℝ) :
    eligible h τ 0 p q B ⊆ active h τ p q := by
  intro k hk
  obtain ⟨hg,he⟩ := mem_eligible.mp hk
  have hx := left_mem_Icc.mpr (le_add_of_nonneg_right (a := origin h τ 0 k) (mul_pos hh ht).le)
  exact mem_active.mpr ⟨hg,_,he.tile hh hB hx,hx⟩

theorem nonempty (hk : k ∈ active h τ p q) :
    RawClip.a h τ 0 p k ≤ RawClip.b h τ 0 q k := by
  obtain ⟨_,x,hx,hi⟩ := mem_active.mp hk
  exact (max_le hx.1 hi.1).trans (le_min hx.2 hi.2)

theorem covers (hh : 0 < h) (ht : 0 < τ) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hx : x ∈ Icc p q) :
    ∃ k ∈ active h τ p q, x ∈ Icc (RawClip.a h τ 0 p k) (RawClip.b h τ 0 q k) := by
  let k := ⌊x/(h*τ)⌋
  have hw := mul_pos hh ht
  have hk : k ∈ grid h τ := by
    refine Finset.mem_Icc.mpr ⟨le_trans (by norm_num : (-1:ℤ) ≤ 0)
      (Int.floor_nonneg.mpr (div_nonneg (hp.trans hx.1) hw.le)),?_⟩
    exact (Int.floor_le_floor (div_le_div_of_nonneg_right (hx.2.trans hq) hw.le)).trans
      (Int.floor_le_ceil _)
  have hi : x ∈ Icc (origin h τ 0 k) (origin h τ 0 k+h*τ) := by
    have hl := (le_div_iff₀ hw).mp (Int.floor_le (x/(h*τ)))
    have hr := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x/(h*τ)))
    unfold origin k
    exact ⟨by linarith only [hl], by linarith only [hr]⟩
  exact ⟨k,mem_active.mpr ⟨hk,x,hx,hi⟩,max_le hx.1 hi.1,le_min hx.2 hi.2⟩

theorem boundary_card (hh : 0 < h) (ht : 0 < τ) (p q B : ℝ) :
    (active h τ p q \ eligible h τ 0 p q B).card ≤ 2*edgeCount (B+τ) τ := by
  let J := active h τ p q \ eligible h τ 0 p q B
  let A := J.filter fun k => origin h τ 0 k < p+B*h
  let C := J.filter fun k => q < origin h τ 0 k+h*τ+B*h
  have hs : J ⊆ A ∪ C := by
    intro k hk
    obtain ⟨ha,he⟩ := Finset.mem_sdiff.mp hk
    refine Finset.mem_union.mpr ?_
    rcases lt_or_ge (origin h τ 0 k) (p+B*h) with hl|hl
    · exact .inl (Finset.mem_filter.mpr ⟨hk,hl⟩)
    exact .inr (Finset.mem_filter.mpr ⟨hk,lt_of_not_ge fun hr =>
      he (mem_eligible.mpr ⟨(mem_active.mp ha).1,hl,hr⟩)⟩)
  rw [two_mul]
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le A C).trans (add_le_add
    (strip_card (s := 0) (a := p-2*h*τ) hh ht ?_)
    (strip_card (s := 0) (a := q-(B+τ)*h) hh ht ?_)))
  · intro k hk
    obtain ⟨hk,hl⟩ := Finset.mem_filter.mp hk
    obtain ⟨_,x,hx,hi⟩ := mem_active.mp (Finset.mem_sdiff.mp hk).1
    exact ⟨by linarith only [hx.1,hi.2,mul_pos hh ht],by linarith only [hl]⟩
  intro k hk
  obtain ⟨hk,hr⟩ := Finset.mem_filter.mp hk
  obtain ⟨_,x,hx,hi⟩ := mem_active.mp (Finset.mem_sdiff.mp hk).1
  exact ⟨by linarith only [hr],by linarith only [hx.2,hi.1,mul_pos hh ht]⟩

theorem boundary_bound (hh : 0 < h) (ht : 0 < τ) (hB : 0 ≤ B) (p q : ℝ) :
    ((active h τ p q \ eligible h τ 0 p q B).card:ℝ) ≤ 2*(B/τ+3) := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (boundary_card hh ht p q B)
  unfold edgeCount at hc
  push_cast at hc
  have hh' := Nat.ceil_lt_add_one (div_nonneg (add_nonneg hB ht.le) ht.le)
  rw [add_div,div_self ht.ne'] at hh' hc
  linarith only [hc,hh']

end OracleCount.Penalised.Extreme.Fast.EndpointGrid
