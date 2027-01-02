module
public import GridCounts.PriceMean
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # Square-integrable finite-window counts at bounded prices

For oracle/notes/ratio-one-general.md §1, (J), and §3, (3.2). Cover
the interval by a fixed number of natural unit cells and apply the
unit-interval estimate on each. The constants do not depend on the
tilt or the mesh.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


private theorem jump_cell_sum {r k : ℕ} {u β : ℝ} {p : Path × Path}
    {V : Fin r → ℝ} (hu : 0 < u) (hk : 0 < k)
    (hr : 0 < r) (hlen : u*k ≤ r) (hv : ∀ i, LineEnvelope u β i.val (V i) p) :
    (lineBins k u β p:ℝ)^2 ≤ (r:ℝ) * ∑ i, V i ^ 2 := by
  obtain ⟨x,h₀,hn,h⟩ := lineBins_attained hk hu β p
  have hcov := windowCell_cover (T := 1) (L := 0) (U := u*k) one_pos hr (by simpa using hlen)
  have hsub (i : Fin r) : windowCell 1 0 (u*k) i ⊆ Icc i.val ((i.val:ℝ)+1) := by
    simp only [windowCell,zero_add,div_one]
    exact Icc_subset_Icc le_rfl (min_le_right _ _)
  have hc := ncard_le_ncard (inter_subset_inter (Subset.refl (x '' Iic (lineBins k u β p))) hcov)
    (((finite_Iic _).image x).inter_of_left _)
  have hs : x '' Iic (lineBins k u β p) ⊆ Icc 0 (u*k) :=
    (h.knots_subset h₀ hn).trans inter_subset_right
  rw [inter_eq_self_of_subset_left hs,(h.route h₀ hn).mono.injOn.ncard_image,
    ncard_Iic_nat,inter_iUnion] at hc
  have hsum := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := V)
  rw [Finset.card_univ,Fintype.card_fin] at hsum
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _).trans hsum
  refine (Nat.cast_le.mpr ((Nat.le_succ _).trans (hc.trans (ncard_iUnion_le_of_fintype _)))).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => h.unit_subset inter_subset_left
    (inter_subset_right.trans (hsub i)) (hv i).1 (hv i).2

/-- The constant in the second moment bound grows at most quadratically
with the number of unit cells. -/
theorem jump_second_cells :
    ∃ B > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 →
      ∀ k r : ℕ, 0 < k → (k:ℝ)*u ≤ r →
        Integrable (fun p => (lineBins k u β p : ℝ)^2) lineLaw ∧
        (∫ p, (lineBins k u β p : ℝ)^2 ∂lineLaw) ≤
          (r:ℝ)^2*B*((1/u)^((1:ℝ)/5))^2 := by
  obtain ⟨B,hB,hm⟩ := price_unit
  refine ⟨B,hB,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with u hunit hu β hβ k r hk hk'
  change 0 < u at hu
  have hr : 0 < r := Nat.cast_pos.mp ((show 0 < (k:ℝ)*u by positivity).trans_le hk')
  have hlen : u*k ≤ r := by rw [mul_comm]; exact hk'
  let s := (1/u)^((1:ℝ)/5)
  have hs : 0 < s := by unfold s; positivity
  have hex (i : Fin r) : ∃ V : Path × Path → ℝ, Integrable (fun p => V p ^ 2) lineLaw ∧
      (∫ p, V p ^ 2 ∂lineLaw) ≤ B*s^2 ∧ ∀ᵐ p ∂lineLaw, LineEnvelope u β i.val (V p) p := by
    obtain ⟨V,_,hi,hv,hg⟩ := hunit 0 i.val β hβ
    refine ⟨fun p => s*V p,?_,?_,?_⟩
    · simp only [mul_pow]
      exact hi.const_mul _
    · simp only [mul_pow,integral_const_mul]
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    filter_upwards [hg] with p hp
    exact ⟨mul_nonneg hs.le hp.1,hp.2⟩
  choose V hi hv he using hex
  have hsum : ∀ᵐ p ∂lineLaw, (lineBins k u β p:ℝ)^2 ≤ (r:ℝ) * ∑ i, V i p ^ 2 := by
    filter_upwards [ae_all_iff.mpr he] with p hp
    exact jump_cell_sum hu hk hr hlen hp
  have hint := (integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul (r:ℝ)
  have hme := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_lineBins hk hu β)
  have hfi : Integrable (fun p => (lineBins k u β p : ℝ)^2) lineLaw := by
    refine hint.mono' (hme.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hsum] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp
  refine ⟨hfi,(integral_mono_ae hfi hint hsum).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hv i) (Nat.cast_nonneg r)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold s
  exact le_of_eq (by ring)

theorem jump_second (R : ℝ) (hR : 0 < R) :
    ∃ B > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 →
      ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
        Integrable (fun p => (lineBins k u β p : ℝ)^2) lineLaw ∧
        (∫ p, (lineBins k u β p : ℝ)^2 ∂lineLaw) ≤ B*((1/u)^((1:ℝ)/5))^2 := by
  obtain ⟨B,hB,hm⟩ := jump_second_cells
  refine ⟨(⌈R⌉₊:ℝ)^2*B,by have : 0 < ⌈R⌉₊ := Nat.ceil_pos.mpr hR; positivity,?_⟩
  filter_upwards [hm] with u hunit β hβ k hk hk'
  exact hunit β hβ k ⌈R⌉₊ hk (hk'.trans (Nat.le_ceil _))

end OracleCount.GridCone
