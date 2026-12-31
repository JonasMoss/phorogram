module
public import GridCounts.StableThickBlock
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # Uniformly small counts at a fixed spatial resolution

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
First choose the depth of the test blocks. Then let the mesh tend
to zero. Even the busiest block has few bins wider than a²/t².
-/

open Set MeasureTheory Real Filter OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

variable {R L a t q ε c : ℝ} {d m : ℕ}

theorem thick_depth (hR : 1 ≤ R) (ha : 0 < a) (ht : 0 < t) (hd : √((2:ℝ)^d*a^2) ≤ t) :
    ∃ m : ℕ, width (d+1+m) ≤ a^2/t^2/R ∧ (2:ℝ)^d*2^m ≤ R/(a^2/t^2) := by
  have hb : 0 < (2:ℝ)^d*(a^2/t^2) := by positivity
  have hb' : (2:ℝ)^d*(a^2/t^2) ≤ R := by
    rw [← mul_div_assoc]
    exact ((div_le_one (by positivity)).mpr ((sqrt_le_iff.mp hd).2)).trans hR
  obtain ⟨m,hm,hm'⟩ := stable_width_depth hb hb'
  refine ⟨m,?_,?_⟩
  · rw [Nat.add_assoc,width,pow_add,one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
    rw [← mul_div_assoc]
    simpa only [width,one_div] using hm
  · rw [← le_div_iff₀' (by positivity : 0 < (2:ℝ)^d)]
    exact hm'.trans_eq (by field_simp)

private theorem block_scale (hR : 0 < R) (ha : 0 < a) (ht : 0 < t) (hε : 0 < ε)
    {D : ℝ} (hD : 0 < D) (hm : (2:ℝ)^d*2^m ≤ R/(a^2/t^2)) :
    D*(ε*a/(D*√R)*√((2:ℝ)^d))*√((2:ℝ)^m) ≤ ε*t := by
  rw [mul_assoc,mul_assoc _ (√_),← sqrt_mul (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm)
    (by positivity)) hD.le).trans_eq ?_
  rw [sqrt_div hR.le,sqrt_div (sq_nonneg _),sqrt_sq ha.le,sqrt_sq ht.le]
  field_simp

private theorem block_tail (A : ℝ) (hq : 0 < q) (hc : 0 < c)
    (hd : (2*A/c^4)/(q/2) ≤ 2^d) :
    q/2 + 2^(d+1)*(A/(c*√((2:ℝ)^d))^4) ≤ q := by
  have h : (2:ℝ)^(d+1)*(A/(c*√((2:ℝ)^d))^4) = (2*A/c^4)/2^d := by
    rw [mul_pow,show 4 = 2*2 from rfl,pow_mul (√_),sq_sqrt (by positivity),pow_succ]
    field_simp
  rw [h]
  have he : (2*A/c^4)/2^d ≤ q/2 := by
    rw [div_le_iff₀' (by positivity : 0 < (2:ℝ)^d)]
    exact (div_le_iff₀ (half_pos hq)).mp hd
  linarith

theorem stable_thick_local (hR : 1 ≤ R) (ha : 0 < a) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ L : ℝ, 0 < L → L ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 L (1/4) (linePath p) x j →
          ∀ k < 2^(d+1), ((thickBins L (a^2/t^2) (d+1) k x j).card:ℝ) ≤ ε*t := by
  obtain ⟨A,_,h⟩ := stable_thick_block
  have hR' := zero_lt_one.trans_le hR
  let D := 1+(2*(R^3/12+1/4)+2)
  have hD : 0 < D := by unfold D; positivity
  let c := ε*a/(D*√R)
  have hc : 0 < c := by unfold c; positivity
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [hpow.eventually_ge_atTop ((2*A/c^4)/(q/2))] with d hd
  filter_upwards [self_mem_nhdsWithin,stable_large_scale.eventually_ge_atTop √((2:ℝ)^d*a^2)]
    with u hu ht L hL hLR t
  change 0 < u at hu
  have ht' : 0 < t := by unfold t; positivity
  obtain ⟨m,hm,hm'⟩ := thick_depth hR ha ht' ht
  have hb := hm.trans (div_le_div_of_nonneg_left (by positivity) hL hLR)
  obtain ⟨E,hE,he⟩ := h (d:=d+1) (by omega) hu hL hLR hb
    (show 0 < c*√((2:ℝ)^d) by positivity) (half_pos hq)
  refine ⟨E,hE.trans (block_tail A hq hc hd),?_⟩
  intro p hp x j hx k hk
  exact (he p hp hx k hk).trans (block_scale hR' ha ht' hε hD hm')

end OracleCount.GridCone
