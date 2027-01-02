module
public import GridCounts.StableSparseScale
public import GridCounts.StableSparseSelect
import Mathlib.Tactic

/-! # Sparsity near the left endpoints of long bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep just the extremes in each interval. The visits on this subsequence account for every omitted knot in the intervals.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_sparse_cluster {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
          BestPath S (fee (linePath p) id 0) x j →
          ((sparseSel (2^(126*d)/t^2) (1/t^2) (routeEdges x j)).card:ℝ) ≤ 6*t/2^(62*d) := by
  obtain ⟨K,hK,h⟩ := stable_sparse_pool hR (half_pos hq)
  obtain ⟨C,hC,hc⟩ := stable_wide_starts hR (half_pos hq)
  let J := 2*C+3
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨P,hp⟩ := exists_nat_gt ((exp 3-1)*(32*1*√1))
  have he := sub_nonneg.mpr (one_le_exp (by norm_num : (0:ℝ) ≤ 3))
  have hP : 0 < (P:ℝ) := lt_of_le_of_lt (by positivity) hp
  filter_upwards [sparse_cost_step hK hJ hP 63,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop J]
    with d hd hj
  filter_upwards [h (63*d) J hJ,hc,stable_large_scale.eventually_ge_atTop (2^(63*d)),
    self_mem_nhdsWithin] with u h hc ht hu k hk hl hr
  change 0 < u at hu
  intro t S
  change 2^(63*d) ≤ t at ht
  have ht' : 0 < t := by unfold t; positivity
  let Z := (2:ℝ)^(126*d)/t^2
  have hz : Z ≤ 1 := by
    unfold Z
    rw [div_le_one (by positivity), show (2:ℝ)^(126*d) = (2^(63*d))^2 by
      rw [← pow_mul]; congr 1; omega]
    gcongr
  obtain ⟨E,hE,hw⟩ := hc k hk hl hr Z (by unfold Z; positivity) hz
  obtain ⟨F,hF,hf⟩ := h hu k hk hl hr 1 1 zero_lt_one zero_lt_one P (by exact_mod_cast hP) hp.le
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hne x j hx hb
  have hw' := hw p (fun h => hne (Or.inl h)) 1 Nat.one_pos
    (hx.turnNear_of_best (sampleSites_finite _ _ _ hu) hb (by positivity))
  have hs : √Z = 2^(63*d)/t := by
    unfold Z
    rw [sqrt_div (by positivity),sqrt_sq ht'.le,show (2:ℝ)^(126*d) = (2^(63*d))^2 by
      rw [← pow_mul]; congr 1; omega, sqrt_sq (by positivity)]
  rw [hs,Nat.cast_one,mul_one,div_div_eq_mul_div] at hw'
  obtain ⟨y,m,hy,hxy,hm,hcount⟩ := hx.sparse_select hb hu Z (show 0 < 1/t^2 by positivity)
  have hm' : (m:ℝ) ≤ J*t/2^(63*d) := by
    have h₁ : (1:ℝ) ≤ t/2^(63*d) := (one_le_div (by positivity)).mpr ht
    have h₂ : (m:ℝ) ≤ 2*(wideStarts Z 1 x j).card+3 := by exact_mod_cast hm
    rw [mul_div_assoc] at hw' ⊢
    unfold J
    linarith only [h₁,h₂,hw']
  have hpool := hf p (fun h => hne (Or.inr h)) hx hb hy hxy hm'
  rw [show (1:ℝ)/t^4 = (1/t^2)^2 by ring] at hpool
  have hstep (a : ℝ) (ha : a ≤ 2^d) : a*t/2^(63*d) ≤ t/2^(62*d) := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha ht'.le)
      (by positivity)) ?_
    rw [show 63*d = d+62*d by omega,pow_add,mul_div_mul_left _ _ (by positivity : (2:ℝ)^d ≠ 0)]
  have h₁ : (1:ℝ) ≤ t/2^(62*d) :=
    (one_le_div (by positivity)).mpr ((pow_le_pow_right₀ (by norm_num) (by omega)).trans ht)
  refine (Nat.cast_le.mpr hcount).trans ?_
  push_cast
  rw [mul_div_assoc]
  linarith only [hpool.trans (hstep _ hd),hm'.trans (hstep _ hj),h₁]

end OracleCount.GridCone
