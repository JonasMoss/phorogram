module
public import GridCounts.StableTollSegment
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-! # Uniform count bound on a short end interval

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The unit envelope works on every subpath in a fixed interval,
even when its endpoints are chosen by the path itself.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {u h ε q L t : ℝ} {k K : ℕ} {p : Path × Path}

theorem toll_cells {N : ℕ} {β d : ℝ} {V : Fin N → ℝ}
    (hx : Route (latticeSites 0 u) l r x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j)
    (hn : 0 < N) (hl : d ≤ l) (hr : r ≤ d + N)
    (hv : ∀ i, LineEnvelope u β (d+i.val) (V i) p) :
    (j:ℝ)^2 ≤ (N:ℝ) * ∑ i, V i ^ 2 := by
  have hcov := windowCell_cover (T := 1) (L := d) (U := r) one_pos hn (by simpa [add_comm] using hr)
  have hsub (i : Fin N) : windowCell 1 d r i ⊆ Icc (d+i.val) (d+i.val+1) := by
    simp only [windowCell,div_one]
    apply Set.Icc_subset_Icc le_rfl
    exact (min_le_right _ _).trans_eq (by ring)
  have hc := Set.ncard_le_ncard (Set.inter_subset_inter (Set.Subset.refl (x '' Set.Iic j)) hcov)
    (((Set.finite_Iic _).image x).inter_of_left _)
  have hs : x '' Set.Iic j ⊆ Icc d r :=
    ((ox.knots_subset hx.left hx.right).trans Set.inter_subset_right).trans
      (Set.Icc_subset_Icc hl le_rfl)
  rw [Set.inter_eq_self_of_subset_left hs,hx.mono.injOn.ncard_image,
    Set.ncard_Iic_nat,Set.inter_iUnion] at hc
  have hsum := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := V)
  rw [Finset.card_univ,Fintype.card_fin] at hsum
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _).trans hsum
  refine (Nat.cast_le.mpr ((Nat.le_succ _).trans
    (hc.trans (Set.ncard_iUnion_le_of_fintype _)))).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => ox.unit_subset Set.inter_subset_left
    (Set.inter_subset_right.trans (hsub i)) (hv i).1 (hv i).2

theorem stable_toll_cells {N : ℕ} (hn : 0 < N) (hq : 0 < q) :
    ∃ D > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 → ∀ d : ℝ,
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃l r : ℝ⦄ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
          Route (latticeSites 0 u) l r x j →
          BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j →
          d ≤ l → r ≤ d + N → (j:ℝ) ≤ D*t := by
  obtain ⟨B,hB,hm⟩ := price_unit
  let D := √((N:ℝ)^2*B/q)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with u hm hu β hβ d t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hex (i : Fin N) : ∃ V : Path × Path → ℝ, Integrable (fun p => V p ^ 2) lineLaw ∧
      (∫ p, V p ^ 2 ∂lineLaw) ≤ B*t^2 ∧ ∀ᵐ p ∂lineLaw, LineEnvelope u β (d+i.val) (V p) p := by
    obtain ⟨V,_,hi,hv,hg⟩ := hm 0 (d+i.val) β hβ
    refine ⟨fun p => t*V p,?_,?_,?_⟩
    · simp only [mul_pow]
      exact hi.const_mul _
    · simp only [mul_pow,integral_const_mul]
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    filter_upwards [hg] with p hp
    exact ⟨mul_nonneg ht.le hp.1,hp.2⟩
  choose V hi hv he using hex
  let Z := fun p => (N:ℝ)*∑ i, V i p ^ 2
  have hi' : Integrable Z lineLaw :=
    (integrable_finsetSum _ (fun i _ => hi i)).const_mul _
  have htail : lineLaw.real {p | (D*t)^2 ≤ Z p} ≤ q := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos (mul_pos hD ht))
    refine (mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun p => by unfold Z; positivity) hi' _).trans ?_
    unfold Z
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hv i) (Nat.cast_nonneg N)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,
      show D^2 = (N:ℝ)^2*B/q from sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  let F := {p | ¬ ∀ i, LineEnvelope u β (d+i.val) (V i p) p}
  have hF : lineLaw.real F = 0 := by
    rw [measureReal_def,show lineLaw F = 0 from ae_iff.mp (ae_all_iff.mpr he),ENNReal.toReal_zero]
  refine ⟨{p | (D*t)^2 ≤ Z p} ∪ F,(measureReal_union_le _ _).trans
    (by rw [hF,add_zero]; exact htail),?_⟩
  intro p hp l r x j hx ox hl hr
  have h := toll_cells hx ox hn hl hr (of_not_not fun h => hp (.inr h))
  exact le_of_sq_le_sq (h.trans (le_of_not_ge fun hh => hp (.inl hh))) (by positivity)

end OracleCount.GridCone
