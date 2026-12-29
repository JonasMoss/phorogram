module
public import GridCounts.StableRampRoom
import Mathlib.Tactic

/-! # Matching long bins between returns on the Gaussian lattice

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At most a small fraction of starting knots fail the test. Each of the others has height control and long bin matching on every bounded portion of the rival enclosed by returns, simultaneously for every optimum.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


set_option maxRecDepth 4096 in
theorem stable_ramp_return {R A s ε q : ℝ}
    (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s) (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let B := (2:ℝ)^d
        let S := latticeSites 0 u
        let L := (k:ℝ)*u
        let H := A/t^4+4096*(B^72/t^4)
        let D := B^120/t^2
        let b := 1/(B*t^2)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear S 0 (u*k) (1/B^70*L*u) (linePath p) y m →
            ((rampFailures S (u*k) (linePath p) (A/t^4) (s/t^2) H D b (2^(69*d)) y m).card:ℝ)
              ≤ ε*L*t := by
  let G := 1+4*A^2/s
  have hG : 0 < G := by unfold G; positivity
  obtain ⟨g,hg,h⟩ := stable_ramp_starts hR hG (half_pos hε) hq
  have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [h,htend.eventually_ge_atTop 4,htend.eventually_ge_atTop (8*(A+4096)),
    htend.eventually_gt_atTop (32*G),htend.eventually_ge_atTop (4/ε),
    htend.eventually_ge_atTop (1/g)] with d hd h₁ h₂ h₃ h₄ h₅
  filter_upwards [hd,self_mem_nhdsWithin] with u hd hu k hk hl hr
  change 0 < u at hu
  intro t B S L H D b
  have ht : 0 < t := by unfold t; positivity
  have hB : 0 < B := by unfold B; positivity
  have hL := zero_lt_one.trans_le hl
  obtain ⟨hD,hH,hγ,hγ'⟩ := ramp_match_scale hA hs ht h₁ h₂ h₃
  obtain ⟨E,hE,he⟩ := hd k hk hl hr
  refine ⟨E,hE,?_⟩
  intro p hp y m hy
  have hd' : 1/B^70 ≤ g := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hg).mp (h₅.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)))
  have hruns := he p hp (hy.mono (show 1/B^70*L*u ≤ g*L*u by gcongr))
  have hM : ((2^(69*d):ℕ):ℝ) = B^69 := by
    unfold B
    push_cast
    rw [← pow_mul,mul_comm d]
  have hε' : 4 ≤ ε*B := by rw [mul_comm]; exact (div_le_iff₀ hε).mp h₄
  have he' := ramp_match_budget ht (jump_units hu rfl).1 hL hB hM hε'
    (show pathCost (fee (linePath p) id 0) y 0 m - segmentValue S 0 (u*k)
      (fee (linePath p) id 0) ≤ 1/B^70*L*u from sub_le_iff_le_add'.mpr hy.2)
  have hcount := hy.1.rampFailures_le (M:=2^(69*d)) (W:=linePath p)
    (sampleSites_finite 0 0 (u*k) hu) (by positivity) hD hH hγ
    (show 0 < B^140/t^2 by positivity) (show 0 < s/t^2 by positivity) (by positivity)
    (by positivity) hγ'.le
  exact hcount.trans ((add_le_add hruns he').trans_eq (by ring))

end OracleCount.GridCone
