module
public import GridCounts.StableRegionalBudget
import Mathlib.Tactic

/-! # Integrating the occupation bounds over the two root cells

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Weight the contact counts at all coarser scales geometrically. The
mean of the resulting budget tends to zero uniformly in the depth.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset

theorem regionalBudget.mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : ℕ} {B : ℝ} {V : ℕ → Ω → ℝ} (hB : 0 ≤ B)
    (hi : ∀ j ≤ h, Integrable (V j) μ) (hv : ∀ j ≤ h, (∫ ω, V j ω ∂μ) ≤ B*√((2:ℝ)^j))
    (L : ℕ) :
    Integrable (fun ω => regionalBudget L h (fun j => V j ω)) μ ∧
    (∫ ω, regionalBudget L h (fun j => V j ω) ∂μ) ≤ 80*B*√((2:ℝ)^h)*(7/8:ℝ)^L := by
  have h₁ (p : ℕ) : Integrable (fun ω => regionalRatio^p *
      ∑ j ∈ range (h+1-2*p), V j ω) μ :=
    (integrable_finsetSum _ fun j hj => hi j (by have := mem_range.mp hj; omega)).const_mul _
  refine ⟨integrable_finsetSum _ fun p _ => h₁ p,?_⟩
  refine le_trans ?_ (regionalBudget.le (V:=fun j => ∫ ω, V j ω ∂μ) hB hv L)
  unfold regionalBudget
  rw [integral_finsetSum _ (fun p _ => h₁ p)]
  exact sum_le_sum fun p _ => by
    rw [integral_const_mul,integral_finsetSum _ (fun j hj => hi j (by have := mem_range.mp hj; omega))]

theorem regional_root (D : ℝ) (hD : 0 < D) :
    ∃ B > (0:ℝ), ∀ {n h k : ℕ}, 1 ≤ n → k < 2 → 1 ≤ (n:ℝ)*width (1+h) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Fin n → ℝ},
        MeasurePreserving Z μ (iidLaw linearLaw n) →
        ∃ V : ℕ → Ω → ℝ, (∀ j ≤ h, Integrable (V j) μ) ∧
          (∀ j ≤ h, (∫ ω, V j ω ∂μ) ≤ B*√((2:ℝ)^j)) ∧
          (∀ j ≤ h, ∀ ω, 0 ≤ V j ω) ∧
          ∀ᵐ ω ∂μ, ∀ j ≤ h, ∀ (P : Finset ℝ) (v : ℝ → ℝ) (E : ℝ), HasEnergyOn v 0 1 E →
            1+E ≤ D → (∀ y ∈ P, y ∈ Ioc (left 1 k) (right 1 k)) →
            (∀ y ∈ P, VisitContact (sampleTimes n (Z ω)) v y) →
            ((P.image (cellOf (1+j))).card:ℝ) ≤ V j ω := by
  obtain ⟨A,hA,hr⟩ := stable_width_root
  refine ⟨D*A,by positivity,?_⟩
  intro n h k hn hk hh Ω _ μ Z hZ
  have hcount (j) (hj : j ≤ h) : 1 ≤ (n:ℝ)*width (1+j) :=
    hh.trans (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) (Nat.cast_nonneg n))
  choose! U hi hm hu ha using fun j hj => hr hn hk (hcount j hj) hZ
  refine ⟨fun j ω => D*U j ω*√((2:ℝ)^j),fun j hj => ((hi j hj).const_mul _).mul_const _,?_,?_,?_⟩
  · intro j hj
    rw [integral_mul_const,integral_const_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm j hj) hD.le) (sqrt_nonneg _)
  · intro j hj ω
    have := hu j hj ω
    positivity
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ha j hj]
    with ω hv j hj P v E he hd hp hc
  exact (hv j hj P v E he hp hc).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (hu j hj ω)) (sqrt_nonneg _))

theorem regional_bills {D η q : ℝ} (hD : 0 < D) (hη : 0 < η) (hq : 0 < q) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {n h k : ℕ}, 1 ≤ n → k < 2 → 1 ≤ (n:ℝ)*width (1+h) →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {Z : Ω → Fin n → ℝ}, MeasurePreserving Z μ (iidLaw linearLaw n) →
        ∃ G : Set Ω, μ.real G ≤ q ∧
          ∀ᵐ ω ∂μ, ω ∉ G → ∃ V : ℕ → ℝ, regionalBudget L h V ≤ η*√((2:ℝ)^h) ∧
            ∀ j ≤ h, ∀ (P : Finset ℝ) (v : ℝ → ℝ) (E : ℝ), HasEnergyOn v 0 1 E →
              1+E ≤ D → (∀ y ∈ P, y ∈ Ioc (left 1 k) (right 1 k)) →
              (∀ y ∈ P, VisitContact (sampleTimes n (Z ω)) v y) →
              ((P.image (cellOf (1+j))).card:ℝ) ≤ V j := by
  obtain ⟨B,hB,hv⟩ := regional_root D hD
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (7/8:ℝ)) (by norm_num)
  obtain ⟨L,hL,hL'⟩ := ((eventually_ge_atTop (1:ℕ)).and (ht.eventually
    (ge_mem_nhds (by positivity : 0 < η*q/(80*B))))).exists
  refine ⟨L,hL,?_⟩
  intro n h k hn hk hh Ω _ μ _ Z hZ
  obtain ⟨V,hi,hm,hv,ha⟩ := hv hn hk hh hZ
  let U ω := regionalBudget L h (fun j => V j ω)
  obtain ⟨hu,hb⟩ := regionalBudget.mean hB.le hi hm L
  have h₀ : 0 ≤ᵐ[μ] U := by
    refine ae_of_all _ fun ω => sum_nonneg fun p _ => mul_nonneg
      (pow_nonneg regionalRatio_pos.le _) (sum_nonneg fun j hj => hv j ?_ ω)
    have := mem_range.mp hj
    omega
  have hpos : 0 < η*√((2:ℝ)^h) := by positivity
  refine ⟨{ω | η*√((2:ℝ)^h) ≤ U ω},?_,?_⟩
  · apply le_of_mul_le_mul_left _ hpos
    refine (mul_meas_ge_le_integral_of_nonneg h₀ hu _).trans (hb.trans ?_)
    have h₁ := (le_div_iff₀' (by positivity : 0 < 80*B)).mp hL'
    linarith only [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg ((2:ℝ)^h))]
  filter_upwards [ha] with ω hω hg
  exact ⟨fun j => V j ω,(not_le.mp hg).le,hω⟩

end OracleCount.GridCone
