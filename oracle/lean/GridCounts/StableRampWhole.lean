module
public import GridCounts.StableRampLimit
import Mathlib.Tactic

/-! # A height bound without intermediate returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Partition the entire window into a bounded number of cells. For a sufficiently large multiple of the square root of the excess even one exceptional cell is unlikely. Propagate from the common left endpoint.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r γ H d : ℝ} {x y : ℕ → ℝ} {j m n : ℕ} {W : ℝ → ℝ}

theorem turnNear.rampWhole (hx : turnNear S 0 r γ W x j)
    (hy : turnNear S 0 r γ W y m) (hd : 0 < d) (hH : 0 < H)
    (hn : rampCells S r γ H d n W = ∅)
    {p : ℝ} (hp : p ∈ Icc 0 (n*d)) :
    |rampHeight W x j p - rampHeight W y m p| ≤ n*(512*H) := by
  let g := fun v => rampHeight W x j v - rampHeight W y m v
  have h₀ : g 0 = 0 := by
    have h₁ := hx.1.rampHeight_knot W (Nat.zero_le j)
    have h₂ := hy.1.rampHeight_knot W (Nat.zero_le m)
    rw [hx.1.left] at h₁
    rw [hy.1.left] at h₂
    unfold g
    rw [h₁,h₂,sub_self]
  suffices h : ∀ k ≤ n, ∀ z ∈ Icc (0:ℝ) (k*d), |g z| ≤ k*(512*H) from h n le_rfl p hp
  intro k
  induction k with
  | zero =>
    intro _ z hz
    simp only [Nat.cast_zero,zero_mul] at hz ⊢
    rw [show z = 0 from le_antisymm hz.2 hz.1,h₀,abs_zero]
  | succ k ih =>
    intro hk z hz
    rw [Nat.cast_succ,add_mul,one_mul]
    have hkn : k ≤ n := by omega
    rcases le_total z (k*d) with h|h
    · exact (ih hkn z ⟨hz.1,h⟩).trans (le_add_of_nonneg_right (by positivity))
    have h₁ : |g z - g (k*d)| ≤ 512*H := by
      by_contra! h'
      have hm : k ∈ rampCells S r γ H d n W := mem_filter.mpr
        ⟨mem_range.mpr hk,x,j,y,m,hx,hy,z,⟨h,by simpa only [Nat.cast_succ] using hz.2⟩,h'⟩
      simp [hn] at hm
    have h₂ := ih hkn (k*d) ⟨by positivity,le_rfl⟩
    simpa [add_comm] using (abs_sub_le (g z) (g (k*d)) 0).trans
      (add_le_add h₁ (show |g (k*d)-0| ≤ k*(512*H) by simpa using h₂))

theorem stable_ramp_whole {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
        let S := latticeSites 0 u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄, turnNear S 0 (u*k) γ (linePath p) x j →
            turnNear S 0 (u*k) γ (linePath p) y m → ∀ z ∈ Icc 0 (u*k),
              |rampHeight (linePath p) x j z - rampHeight (linePath p) y m z| ≤ C*√γ := by
  obtain ⟨K,hK,h⟩ := stable_ramp hR hq
  obtain ⟨n,hn⟩ := exists_nat_gt R
  have hn' := (zero_lt_one.trans_le hR).trans hn
  let B := K+10
  have hB : 0 < B := by unfold B; positivity
  have hB' : 8 ≤ B^2 := by unfold B; nlinarith
  have hB'' : K < B^2 := by unfold B; nlinarith
  refine ⟨n*(512*B),by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with u h hu k hk hl hr γ hγ hγ'
  change 0 < u at hu
  intro S
  let d := u*k/n
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one hn').mpr (by rw [mul_comm]; exact hr.trans hn.le)
  have hd'' : (n:ℝ)*d = u*k := by unfold d; field_simp
  have hs : γ ≤ √γ := by
    have h₁ : √γ ≤ 1 := by simpa using sqrt_le_sqrt hγ'
    nlinarith only [sq_sqrt hγ.le,sqrt_nonneg γ,h₁]
  have hH : 0 < B*√γ := by positivity
  have h₁ : 2*γ ≤ B*√γ := mul_le_mul (by unfold B; linarith) hs hγ.le hB.le
  have h₂ : 8*γ*d ≤ (B*√γ)^2 := by
    rw [mul_pow,sq_sqrt hγ.le]
    exact (mul_le_of_le_one_right (by positivity) hd').trans
      (mul_le_mul_of_nonneg_right hB' hγ.le)
  obtain ⟨E,hE,he⟩ := h k hk hl hr hd hd' hd''.le hγ h₁ h₂
  refine ⟨E,hE,?_⟩
  intro p hp x y j m hx hy z hz
  have hlow : K*γ*√d/(B*√γ)^2 < 1 := by
    rw [div_lt_one (by positivity),mul_pow,sq_sqrt hγ.le]
    exact (mul_le_of_le_one_right (by positivity) (by simpa using sqrt_le_sqrt hd')).trans_lt
      (mul_lt_mul_of_pos_right hB'' hγ)
  have hv : (rampCells S (u*k) γ (B*√γ) d n (linePath p)).card < 1 := by
    exact_mod_cast (he p hp).trans_lt hlow
  have hnone := card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hv))
  rw [← hd''] at hz
  exact (hx.rampWhole hy hd hH hnone hz).trans_eq (by ring)

end OracleCount.GridCone
