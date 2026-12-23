module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! Multiples of v modulo one, when v r is close to an integer p. The points
v i for r consecutive i form a comb of spacing 1/r, and the comb moves by
θ = v r - p after r steps. We count the i with v i mod 1 in (0,h). -/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- The integers i in [a, a+N) with v i mod 1 in (0,h). -/
def hits (h v : ℝ) (a N : ℤ) : Finset ℤ :=
  (Ico a (a+N)).filter fun i => 0 < Int.fract (v*i) ∧ Int.fract (v*i) < h

theorem hits_mono {h v : ℝ} {a N N' : ℤ} (hN : N ≤ N') : hits h v a N ⊆ hits h v a N' :=
  filter_subset_filter _ (Ico_subset_Ico le_rfl (by omega))

/-- At least half of the length, once the length is at least one. -/
theorem card_ints {a x : ℝ} (hx : 1 ≤ x) : x/2 ≤ ((Ico ⌈a⌉ ⌈a+x⌉).card:ℝ) := by
  have h1 : ⌈a⌉ + ⌊x⌋ ≤ ⌈a+x⌉ := by
    rw [← Int.ceil_add_intCast]
    exact Int.ceil_le_ceil (by linarith [Int.floor_le x])
  have h2 : (1:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx)
  have h3 : (x:ℝ) < ⌊x⌋+1 := Int.lt_floor_add_one x
  have h4 : ((Ico ⌈a⌉ ⌈a+x⌉).card:ℤ) = ⌈a+x⌉-⌈a⌉ := by
    rw [Int.card_Ico]; omega
  have h5 : (⌊x⌋:ℝ) ≤ ((Ico ⌈a⌉ ⌈a+x⌉).card:ℝ) := by
    have : ⌊x⌋ ≤ ((Ico ⌈a⌉ ⌈a+x⌉).card:ℤ) := by omega
    exact_mod_cast this
  have h6 : (1:ℝ) ≤ ⌊x⌋ := by exact_mod_cast h2
  linarith

theorem mem_ints {a x : ℝ} {m : ℤ} (h : m ∈ Ico ⌈a⌉ ⌈a+x⌉) : a ≤ m ∧ (m:ℝ) < a+x := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp h
  exact ⟨Int.ceil_le.mp h1,Int.lt_ceil.mp h2⟩

/-- A tooth m of the comb that stays in (0,h) during the round k gives a hit.
Different pairs (m,k) give different hits. -/
theorem card_pairs_le {v h θ : ℝ} {p r a K : ℤ} (hr : 0 < r) (hpr : IsCoprime p r)
    (hv : v*r = p+θ) (hh : h ≤ 1) (S : Finset (ℤ × ℤ))
    (hS : ∀ s ∈ S, 0 ≤ s.2 ∧ s.2 < K ∧ ∀ t : ℝ, s.2 ≤ t → t < s.2+1 →
      0 < v*a + s.1/r + θ*t ∧ v*a + s.1/r + θ*t < h) :
    S.card ≤ (hits h v a (r*K)).card := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨b,c,hbc⟩ := hpr
  -- the residue j with p j = m mod r
  let j (m : ℤ) : ℤ := (b*m) % r
  have hj0 (m) : 0 ≤ j m := Int.emod_nonneg _ hr.ne'
  have hj1 (m) : j m < r := Int.emod_lt_of_pos _ hr
  have hjm (m : ℤ) : ∃ l : ℤ, p*j m = m + r*l := by
    refine ⟨-c*m-p*(b*m/r),?_⟩
    have h1 : j m = b*m - r*(b*m/r) := Int.emod_def _ _
    rw [h1]
    linear_combination m*hbc
  have hval (s : ℤ × ℤ) : ∃ l : ℤ, v*((a+j s.1+r*s.2 : ℤ):ℝ) =
      (v*a + s.1/r + θ*(j s.1/r+s.2)) + (l:ℝ) := by
    obtain ⟨l,hl⟩ := hjm s.1
    refine ⟨l+p*s.2,?_⟩
    have hl' : (p:ℝ)*j s.1 = s.1+r*l := by exact_mod_cast hl
    have hv' : v = (p+θ)/r := by rw [← hv]; field_simp
    have h2 : v*(j s.1) = s.1/r + l + θ*(j s.1/r) := by
      rw [hv']; field_simp; linarith
    push_cast
    linear_combination h2 + (s.2:ℝ)*hv
  have htime (s : ℤ × ℤ) : (s.2:ℝ) ≤ j s.1/r+s.2 ∧ (j s.1:ℝ)/r+s.2 < s.2+1 := by
    have h1 : (0:ℝ) ≤ j s.1 := by exact_mod_cast hj0 _
    have h2 : (j s.1:ℝ) < r := by exact_mod_cast hj1 _
    have h3 : (j s.1:ℝ)/r < 1 := (div_lt_one hr').mpr h2
    have h4 : 0 ≤ (j s.1:ℝ)/r := by positivity
    exact ⟨by linarith,by linarith⟩
  have hfr (s) (hs : s ∈ S) : Int.fract (v*((a+j s.1+r*s.2 : ℤ):ℝ)) =
      v*a + s.1/r + θ*(j s.1/r+s.2) := by
    obtain ⟨l,hl⟩ := hval s
    obtain ⟨h1,h2⟩ := (hS s hs).2.2 _ (htime s).1 (htime s).2
    rw [hl,Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨h1.le,h2.trans_le hh⟩
  refine card_le_card_of_injOn (fun s => a+j s.1+r*s.2) ?_ ?_
  · intro s hs
    obtain ⟨h0,h1,h2⟩ := hS s hs
    have h3 := h2 _ (htime s).1 (htime s).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,?_⟩)
    · have := mul_nonneg hr.le h0
      have := hj0 s.1
      simp only
      omega
    · have h4 : r*(s.2+1) ≤ r*K := Int.mul_le_mul_of_nonneg_left (by omega) hr.le
      have := hj1 s.1
      rw [mul_add,mul_one] at h4
      simp only
      omega
    · rw [hfr s hs]; exact h3
  · intro s hs s' hs' he
    simp only at he
    have hmod : j s.1 = j s'.1 := by
      have h1 : (a+j s.1+r*s.2-a) % r = (a+j s'.1+r*s'.2-a) % r := by rw [he]
      rw [show a+j s.1+r*s.2-a = j s.1+r*s.2 by ring,show a+j s'.1+r*s'.2-a = j s'.1+r*s'.2 by ring,
        Int.add_mul_emod_self_left,Int.add_mul_emod_self_left] at h1
      rwa [Int.emod_eq_of_lt (hj0 _) (hj1 _),Int.emod_eq_of_lt (hj0 _) (hj1 _)] at h1
    have hk : s.2 = s'.2 := by
      have : r*s.2 = r*s'.2 := by omega
      exact Int.eq_of_mul_eq_mul_left hr.ne' this
    have h1 := hfr s hs
    rw [he,hfr s' hs',hmod,hk] at h1
    have h2 : (s'.1:ℝ)/r = s.1/r := by linarith
    have h3 : (s'.1:ℝ) = s.1 := (div_left_inj₀ hr'.ne').mp h2
    have h4 : s'.1 = s.1 := by exact_mod_cast h3
    exact Prod.ext h4.symm hk

end OracleCount.GridFine
