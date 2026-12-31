module
public import GridCounts.PriceMeanBound
public import GridCounts.PriceUnit
import Mathlib.Tactic

/-! # A boundary estimate for the half-open stationary count

For oracle/notes/ratio-one-general.md §§1 and 3, hypothesis (J).
Keep the absolute value inside the expectation in (3.2). Omitting
the final site costs at most one and makes adjacent counts additive.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def jumpHalf (k : ℕ) (u β a : ℝ) (p : Path × Path) : ℝ :=
  ∑ i ∈ Finset.range k, (priceKnot u β (a+u*i)).indicator (fun _ => (1:ℝ)) p

theorem integrable_jumpHalf {u : ℝ} (hu : 0 < u) (k : ℕ) (β a : ℝ) :
    Integrable (jumpHalf k u β a) lineLaw :=
  integrable_finsetSum _ fun _ _ =>
    (integrable_const (1:ℝ)).indicator (measurableSet_priceKnot hu _ _)

private theorem half_error {k : ℕ} {u β : ℝ} (hu : 0 < u) (p : Path × Path) :
    |(lineBins k u β p:ℝ) - jumpHalf k u β 0 p| ≤
      |((lineBins k u β p:ℝ)+1) - lineTotal k u β p| + 1 := by
  rw [lineTotal_eq hu]
  simp only [jumpHalf,zero_add,Finset.sum_range_succ]
  have ht : (priceKnot u β (u*k)).indicator (fun _ => (1:ℝ)) p ∈ Icc (0:ℝ) 1 := by
    by_cases h : p ∈ priceKnot u β (u*k) <;> simp [h]
  have h (x y z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : |x-y| ≤ |x+1-(y+z)|+1 := by
    rw [abs_le]
    constructor <;> linarith only [hz.1,hz.2,le_abs_self (x+1-(y+z)),neg_le_abs (x+1-(y+z))]
  exact h _ _ _ ht

theorem jump_half_boundary :
    ∃ B > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 → ∀ k : ℕ, 0 < k →
      (∫ p, |(lineBins k u β p:ℝ) - jumpHalf k u β 0 p| ∂lineLaw) ≤
        B * (1/u)^((1:ℝ)/5) := by
  obtain ⟨C,c,u₀,_,hc,hu₀,h⟩ := wiener_line_rate
  obtain ⟨v,hv,hp⟩ := lattice_prices 1
  obtain ⟨B,hB,hm⟩ := price_unit
  let K := windowConstant (max 1 (2*C)) c 4
  have hK : 0 ≤ K := windowConstant_nonneg ..
  refine ⟨K*√B+1,by positivity,?_⟩
  filter_upwards [hm,priceKnots_optimal 1,Ioo_mem_nhdsGT (lt_min one_pos (lt_min hu₀ hv))]
    with u hunit hopt hsmall β hβ k hk
  obtain ⟨hu,h₁⟩ := hsmall
  obtain ⟨hu1,hu',hv'⟩ := (show u ≤ 1 ∧ u ≤ u₀ ∧ u ≤ v by simpa only [le_min_iff] using h₁.le)
  let s := (1/u)^((1:ℝ)/5)
  have hs : 1 ≤ s := one_le_rpow ((one_le_div hu).mpr hu1) (by norm_num)
  have hs' := zero_lt_one.trans_le hs
  have hen (L : ℝ) : ∃ V : Path × Path → ℝ, MemLp V 2 lineLaw ∧
      (∫ p, V p ^ 2 ∂lineLaw) ≤ (s*√B)^2 ∧ ∀ᵐ p ∂lineLaw, LineEnvelope u β L (V p) p := by
    obtain ⟨V,hme,hi,hv,hg⟩ := hunit 0 L β hβ
    have hmem := (memLp_two_iff_integrable_sq hme.aestronglyMeasurable).mpr hi
    refine ⟨fun p => s * V p,hmem.const_mul s,?_,?_⟩
    · simp only [mul_pow,integral_const_mul,sq_sqrt hB.le]
      exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    · filter_upwards [hg] with p hp'
      exact ⟨mul_nonneg hs'.le hp'.1,hp'.2⟩
  have he := line_boundary hu hk hc (show 0 ≤ s*√B by positivity) (hp hu hv' hβ)
    (fun L d => h 0 u L d hu hu') (hopt 0 β hβ) hen
  have hi := integrable_lineBins hk hu β
  have hm := ((hi.add (integrable_const (1:ℝ))).sub (lineTotal_mean hu k β).1).abs
  refine (integral_mono (hi.sub (integrable_jumpHalf hu k β 0)).abs
    (hm.add (integrable_const 1)) (half_error hu)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hm (integrable_const 1),integral_const,probReal_univ,one_smul]
  exact (add_le_add_left he _).trans (show K*(s*√B)+1 ≤ (K*√B+1)*s by
    linarith only [hs])

end OracleCount.GridCone
