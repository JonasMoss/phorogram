module

public import GridFine.Heights
public import Count.Histogram

/-! The cells near which a bin could have a bad height. The height of a bin
that is within M/T of the density is bad only if the density is close to one of
the numbers p/(ν r). There are few such cells. -/

open Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- Cells that contain x with n/G (density x + σ) bad for some |σ| ≤ M/T. -/
def badCells (n G Q : ℕ) (h M T : ℝ) : Finset ℕ :=
  (Finset.range G).filter fun k => ∃ x σ : ℝ, (k:ℝ)/G ≤ x ∧ x < ((k:ℝ)+1)/G ∧ |σ| ≤ M/T ∧
    BadHeight h Q ((n:ℝ)/G*(density x+σ))

/-- Cells that meet an open interval of radius ρ. -/
theorem near_cells {G : ℕ} (hG : 0 < G) (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (((Finset.range G).filter fun k : ℕ => ∃ x : ℝ, (k:ℝ)/G ≤ x ∧ x < ((k:ℝ)+1)/G ∧
      |x-c| < ρ).card:ℝ) ≤ 2*ρ*G+2 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let S := (Finset.range G).filter fun k : ℕ => ∃ x : ℝ, (k:ℝ)/G ≤ x ∧ x < ((k:ℝ)+1)/G ∧ |x-c| < ρ
  change (S.card:ℝ) ≤ _
  let a := ⌊G*(c-ρ)-1⌋
  let b := ⌈G*(c+ρ)⌉
  have hk (k : ℕ) (hk : k ∈ S) : a < (k:ℤ) ∧ (k:ℤ) < b := by
    obtain ⟨x,h1,h2,h3⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨h4,h5⟩ := abs_lt.mp h3
    rw [div_le_iff₀ hG'] at h1
    rw [lt_div_iff₀ hG'] at h2
    constructor
    · refine Int.floor_lt.mpr ?_
      push_cast; nlinarith
    · refine Int.lt_ceil.mpr ?_
      push_cast; nlinarith
  have h1 : S.card ≤ (Finset.Ioo a b).card :=
    Finset.card_le_card_of_injOn (fun k : ℕ => (k:ℤ))
      (fun k h => Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (hk k h)))
      (fun _ _ _ _ h => Int.ofNat_inj.mp h)
  rw [Int.card_Ioo] at h1
  rcases le_or_gt (b-a-1) 0 with h|h
  · rw [Int.toNat_of_nonpos h] at h1
    have : (S.card:ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h1
    rw [this]; positivity
  · have h2 : (S.card:ℤ) ≤ b-a-1 := by omega
    have h3 : (S.card:ℝ) ≤ b-a-1 := by exact_mod_cast h2
    have h4 := Int.ceil_lt_add_one (G*(c+ρ))
    have h5 := Int.lt_floor_add_one (G*(c-ρ)-1)
    change (b:ℝ) < _ at h4
    change _ < (a:ℝ)+1 at h5
    have : (S.card:ℝ) < 2*ρ*G+3 - 0 := by nlinarith
    nlinarith

theorem badCells_sum {n G Q : ℕ} {h M T : ℝ} (hn : 0 < n) (hG : 0 < G) (hh0 : 0 < h)
    (hW : 64 ≤ h*Q) (hM : 0 ≤ M) (hT : 0 < T) (hMT : M/T ≤ 1/2) :
    ((badCells n G Q h M T).card:ℝ) ≤
      ∑ r ∈ Finset.Icc 1 ⌊4/h⌋₊, (256*G/(r*(h*Q)) + r*(8*((n:ℝ)/G)*(M/T)*G+8*((n:ℝ)/G))) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set ν := (n:ℝ)/G with hν
  have hν0 : 0 < ν := by positivity
  have hQ : (0:ℝ) < Q := by
    by_contra! hc
    nlinarith
  have hMT0 : 0 ≤ M/T := by positivity
  let ρ (r : ℕ) := 32/(ν*(r:ℝ)^2*(h*Q)) + M/T
  let c (r p : ℕ) := (p:ℝ)/(ν*r) - 1/2
  let N (r p : ℕ) := (Finset.range G).filter fun k : ℕ => ∃ x : ℝ, (k:ℝ)/G ≤ x ∧
    x < ((k:ℝ)+1)/G ∧ |x-c r p| < ρ r
  let U := (Finset.Icc 1 ⌊4/h⌋₊).biUnion fun r => (Finset.Icc 1 ⌊4*ν*r⌋₊).biUnion fun p => N r p
  have hsub : badCells n G Q h M T ⊆ U := by
    intro k hk
    obtain ⟨hkG,x,σ,h1,h2,h3,r,p,hr,hrh,hp,hrp⟩ := Finset.mem_filter.mp hk
    have hx1 : x < 1 := by
      refine h2.trans_le ((div_le_one hG').mpr ?_)
      exact_mod_cast Finset.mem_range.mp hkG
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    obtain ⟨h4,h5⟩ := abs_lt.mp hrp
    obtain ⟨h6,h7⟩ := abs_le.mp h3
    have hνr : 0 < ν*r := by positivity
    have h8 : 32/((r:ℝ)*(h*Q)) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    unfold density at h4 h5
    have h9 : ν*r*σ ≤ ν*r*(M/T) := by gcongr
    have h10 : -(ν*r*(M/T)) ≤ ν*r*σ := by nlinarith
    have hp4 : (p:ℝ) ≤ 4*ν*r := by nlinarith
    refine Finset.mem_biUnion.mpr ⟨r,Finset.mem_Icc.mpr ⟨hr,Nat.le_floor hrh⟩,
      Finset.mem_biUnion.mpr ⟨p,Finset.mem_Icc.mpr ⟨hp,Nat.le_floor hp4⟩,
        Finset.mem_filter.mpr ⟨hkG,x,h1,h2,?_⟩⟩⟩
    have e1 : ν*r*ρ r = 32/((r:ℝ)*(h*Q)) + ν*r*(M/T) := by unfold ρ; field_simp
    have e2 : ν*r*(x-c r p) = ν*r*(1/2+x) - p := by unfold c; field_simp; ring
    refine lt_of_mul_lt_mul_left ?_ hνr.le
    rw [← abs_of_pos hνr,← abs_mul,abs_of_pos hνr,e1,e2,abs_lt]
    constructor <;> nlinarith
  have h1 := Finset.card_le_card hsub
  have h2 : (U.card:ℝ) ≤ ∑ r ∈ Finset.Icc 1 ⌊4/h⌋₊, ∑ p ∈ Finset.Icc 1 ⌊4*ν*r⌋₊,
      ((N r p).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
        Finset.card_biUnion_le)
  refine ((Nat.cast_le (α := ℝ)).mpr h1).trans (h2.trans (Finset.sum_le_sum ?_))
  intro r hr
  obtain ⟨h4,h5⟩ := Finset.mem_Icc.mp hr
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast h4
  have hr0 : (0:ℝ) < r := by linarith
  have hρ : 0 ≤ ρ r := by unfold ρ; positivity
  calc _ ≤ ∑ _ ∈ Finset.Icc 1 ⌊4*ν*r⌋₊, (2*ρ r*G+2) :=
        Finset.sum_le_sum fun p _ => near_cells hG _ hρ
    _ = (⌊4*ν*r⌋₊:ℝ)*(2*ρ r*G+2) := by
      rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    _ ≤ (4*ν*r)*(2*ρ r*G+2) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = 256*G/(r*(h*Q)) + r*(8*ν*(M/T)*G+8*ν) := by unfold ρ; field_simp; ring

theorem badCells_card {n G Q : ℕ} {h M T : ℝ} (hn : 0 < n) (hG : 0 < G) (hh0 : 0 < h)
    (hW : 64 ≤ h*Q) (hM : 0 ≤ M) (hT : 0 < T) (hMT : M/T ≤ 1/2) :
    ((badCells n G Q h M T).card:ℝ) ≤
      1024*G/(h^2*Q) + 128*((n:ℝ)/G)*(M/T)*G/h^2 + 128*((n:ℝ)/G)/h^2 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ : (0:ℝ) < Q := by by_contra! hc; nlinarith
  set ν := (n:ℝ)/G
  have hν0 : 0 < ν := by positivity
  have hMT0 : 0 ≤ M/T := by positivity
  have h3 (r : ℕ) (hr : r ∈ Finset.Icc 1 ⌊4/h⌋₊) :
      256*G/(r*(h*Q)) + r*(8*ν*(M/T)*G+8*ν) ≤
        256*G/(h*Q) + 4/h*(8*ν*(M/T)*G+8*ν) := by
    obtain ⟨h4,h5⟩ := Finset.mem_Icc.mp hr
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast h4
    have h6 : (r:ℝ) ≤ 4/h := (Nat.cast_le.mpr h5).trans (Nat.floor_le (by positivity))
    calc _ ≤ 256*G/(1*(h*Q)) + 4/h*(8*ν*(M/T)*G+8*ν) := by gcongr
         _ = _ := by rw [one_mul]
  have h4 := (badCells_sum hn hG hh0 hW hM hT hMT).trans (Finset.sum_le_sum h3)
  rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at h4
  refine h4.trans ?_
  have h5 : (⌊4/h⌋₊:ℝ) ≤ 4/h := Nat.floor_le (by positivity)
  calc _ ≤ 4/h*(256*G/(h*Q) + 4/h*(8*ν*(M/T)*G+8*ν)) := by gcongr
    _ = _ := by field_simp; ring

end OracleCount.GridFine
