module
public import GridCounts.JumpMoment
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Fluctuations of independent Gaussian block counts

For oracle/notes/ratio-one-general.md §1, hypothesis (J). Add the
variances of the blocks, then use the one-block second moment estimate
with a constant independent of the window length, price and mesh.
-/

open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem iid_sum_deviation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hi : iIndepFun X P) (hl : ∀ i, IdentDistrib (X i) Y P P)
    (hy : MemLp Y 2 P) (m : ℕ) :
    (∫ p, |(∑ i ∈ Finset.range m, X i p) - (m:ℝ)*(∫ q, Y q ∂P)| ∂P) ≤
      √((m:ℝ)*(∫ q, Y q ^ 2 ∂P)) := by
  let Z := fun p => ∑ i ∈ Finset.range m, X i p
  have hx (i) : MemLp (X i) 2 P := (hl i).memLp_iff.mpr hy
  have hz : MemLp Z 2 P := memLp_finsetSum _ fun i _ => hx i
  have he : (∫ p, Z p ∂P) = (m:ℝ)*(∫ q, Y q ∂P) := by
    unfold Z
    rw [integral_finsetSum _ (fun i _ => (hx i).integrable one_le_two)]
    simp only [fun i => (hl i).integral_eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hv : variance Z P ≤ (m:ℝ)*(∫ q, Y q ^ 2 ∂P) := by
    have hz' : Z = ∑ i ∈ Finset.range m, X i := by ext p; simp [Z]
    rw [hz',IndepFun.variance_sum (fun i _ => hx i) fun _ _ _ _ h => hi.indepFun h]
    simp only [fun i => (hl i).variance_eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (variance_le_expectation_sq hy.aestronglyMeasurable)
      (Nat.cast_nonneg _)
  rw [variance_eq_integral hz.aemeasurable,he] at hv
  have hd := (hz.sub (memLp_const ((m:ℝ)*(∫ q, Y q ∂P)))).abs
  have h0 := variance_nonneg |Z - fun _ => (m:ℝ)*(∫ q, Y q ∂P)| P
  rw [variance_eq_sub hd] at h0
  simp only [Pi.pow_apply,Pi.abs_apply,Pi.sub_apply,sq_abs] at h0
  exact le_sqrt_of_sq_le ((sub_nonneg.mp h0).trans hv)

open OracleCount.Penalised.Local

theorem jump_sum_bound :
    ∃ C > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 → ∀ m k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → ∀ X : ℕ → Path × Path → ℝ, iIndepFun X lineLaw →
      (∀ i, IdentDistrib (X i) (fun p => (lineBins k u β p:ℝ)) lineLaw lineLaw) →
      (∫ p, |(∑ i ∈ Finset.range m, X i p) - (m:ℝ)*(∫ q, (lineBins k u β q:ℝ) ∂lineLaw)|
        ∂lineLaw) ≤ C * √(m:ℝ) * ((k:ℝ)*u) * (1/u)^((1:ℝ)/5) := by
  obtain ⟨B,hB,hm⟩ := jump_second_cells
  refine ⟨2*√B,by positivity,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with u hm hu β hβ m k hk hku X hi hl
  change 0 < u at hu
  obtain ⟨hs,he⟩ := hm β hβ k ⌈(k:ℝ)*u⌉₊ hk (Nat.le_ceil _)
  have hy := (memLp_two_iff_integrable_sq (integrable_lineBins hk hu β).aestronglyMeasurable).mpr hs
  have hr : (⌈(k:ℝ)*u⌉₊:ℝ) ≤ 2*((k:ℝ)*u) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (k:ℝ)*u)).le.trans (by linarith only [hku])
  refine (iid_sum_deviation hi hl hy m).trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)).trans ?_
  calc
    _ ≤ (m:ℝ)*((2*((k:ℝ)*u))^2*B*((1/u)^((1:ℝ)/5))^2) := by gcongr
    _ = _ := by
      simp only [mul_pow,sq_sqrt hB.le,sq_sqrt (Nat.cast_nonneg m)]
      ring

end OracleCount.GridCone
