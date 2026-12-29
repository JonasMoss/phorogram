module
public import GridCounts.StableRimMany
public import GridCounts.StableCharge
public import GridCounts.StableScale
import Mathlib.Tactic

/-! # Endpoint contacts in the first bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The left endpoint is fixed at zero. The exponential tail for a prescribed
right endpoint absorbs the polynomial number of possible choices, so no
slope test or optimality assumption is needed for the first bin.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem stable_rim_first {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) (hsmall : (exp 3-1)*(32*A*√s) ≤ 1) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ hu : 0 < u, ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route (latticeSites 0 u) 0 (u*k) x j → 0 < j →
        ((rimPoints hu (s/t^2) (A/t^4) (linePath p) (x 0) (x 1)).card:ℝ) ≤ ε*t := by
  have hR' := zero_lt_one.trans_le hR
  have hlim := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp
    (stable_large_scale.const_mul_atTop hε)).const_mul (4*R/ε^5)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (ge_mem_nhds hq)] with u hlim hu k hk _ hr
  intro t
  have ht : 0 < t := by unfold t; positivity
  have hut : u*t^5 = 1 := (jump_units hu rfl).1
  let n := ⌊ε*t⌋₊+1
  let F (c : ℝ) := {p | 0 < c ∧ rimMany hu (s/t^2) (A/t^4) n (linePath p) 0 c}
  have htest := rimMany_rule ht hu hut hs hA hsmall n
  have hc (c : ℝ) (_ : c ∈ stableGrid k hu) : lineLaw.real (F c) ≤ 2/(exp 3)^n := by
    by_cases h : 0 < c
    · have hbound := htest.bound (l:=0) le_rfl h univ MeasurableSet.univ
      simpa [F,h] using hbound
    · simp [F,h]
      positivity
  refine ⟨⋃ c ∈ stableGrid k hu, F c,?_,?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hc).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hk'' : (k:ℝ) ≤ R*t^5 := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ t^5))
      rw [mul_assoc,hut,mul_one]
    have hcard : ((stableGrid k hu).card:ℝ) ≤ 2*R*t^5 :=
      (stableGrid_card k hu).trans (by linarith only [hk',hk''])
    have hn : ε*t ≤ (n:ℝ) := by
      unfold n
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hexp : exp (ε*t) ≤ (exp 3)^n := by
      rw [← exp_natCast_mul]
      exact exp_le_exp.mpr (by linarith only [hn,Nat.cast_nonneg (α:=ℝ) n])
    calc
      _ ≤ 2*R*t^5*(2/exp (ε*t)) := by gcongr
      _ = 4*R/ε^5*((ε*t)^5*exp (-(ε*t))) := by rw [exp_neg]; field_simp; ring
      _ ≤ q := hlim
  intro p hp x j hx hj
  rw [hx.left]
  by_contra! h
  have h₁ : 0 < x 1 := hx.left ▸ hx.inc 0 hj
  have h₂ : x 1 ∈ stableGrid k hu := (sampleSites_finite _ _ _ hu).mem_toFinset.mpr (hx.site hj)
  exact hp (mem_biUnion h₂ ⟨h₁,(Nat.floor_lt (by positivity)).mpr h⟩)

end OracleCount.GridCone
