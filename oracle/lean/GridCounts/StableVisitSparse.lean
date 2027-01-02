module
public import GridCounts.StableCellBudget
public import GridCounts.StableSignedHitBudget
import Mathlib.Tactic

/-! # Knots with few nearby starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
In a cell containing a sparse start, every other start contributes
to its local count. The right endpoint costs at most one additional
exception over the whole window.
-/

open Finset Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def sparseVisitStarts (Z r : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range (j+1)).filter fun i => (((range j).filter fun s => |x s-x i| ≤ Z).card : ℝ) < r

theorem Route.sparseVisit_card {S : Set ℝ} {L Z r : ℝ} {x : ℕ → ℝ} {j : ℕ}
    (hx : Route S 0 L x j) (hZ : 0 < Z) (hr : 0 ≤ r) :
    ((sparseVisitStarts Z r x j).card:ℝ) ≤ r*(occupiedCells Z x j).card+1 := by
  let I := (sparseVisitStarts Z r x j).erase j
  let f (i : ℕ) := ⌊x i/Z⌋₊
  have hfj (i) (hi : i ∈ I) : i < j := by
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)) hn
  have hf (i) (hi : i ∈ I) : f i ∈ occupiedCells Z x j :=
    mem_image_of_mem _ (mem_filter.mp (mem_of_mem_erase hi)).1
  have hv (i) (hi : i ∈ I) : (f i:ℝ)*Z ≤ x i ∧ x i < (f i+1:ℝ)*Z :=
    ⟨(le_div_iff₀ hZ).mp (Nat.floor_le (div_nonneg (hx.site (hfj i hi).le).2.1 hZ.le)),
      (div_lt_iff₀ hZ).mp (Nat.lt_floor_add_one _)⟩
  have h : (I.card:ℝ) ≤ r*(occupiedCells Z x j).card := by
    rw [show (I.card:ℝ) = ∑ _i ∈ I, (1:ℝ) by simp,← sum_fiberwise_of_maps_to hf,
      mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun a _ => ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    rcases (I.filter fun i => f i = a).eq_empty_or_nonempty with he|⟨i,hi⟩
    · rw [he,card_empty,Nat.cast_zero]
      exact hr
    obtain ⟨hi,hfi⟩ := mem_filter.mp hi
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (mem_filter.mp (mem_of_mem_erase hi)).2.le
    intro s hs
    obtain ⟨hs,hfs⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_range.mpr (hfj s hs),?_⟩
    have h₁ := hv i hi
    have h₂ := hv s hs
    rw [hfi] at h₁
    rw [hfs] at h₂
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  have he : (sparseVisitStarts Z r x j).card ≤ I.card+1 := by
    unfold I
    rw [card_erase_eq_ite]
    split <;> omega
  exact (Nat.cast_le (α:=ℝ) |>.mpr he).trans
    (by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add h le_rfl)

theorem stable_visit_sparse {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ Z : ℝ, 0 < Z → Z ≤ 1 →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
            ((sparseVisitStarts Z (c*t*√Z) x j).card:ℝ) ≤ ε*t := by
  obtain ⟨K,hK,h⟩ := stable_cell_mean hR
  let c := ε*q/(2*K)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [h,stable_large_scale.eventually_ge_atTop (2/ε),self_mem_nhdsWithin]
    with u h ht hu k hk hl hr Z hZ hZ' t
  change 0 < u at hu
  have ht' : 0 < t := by unfold t; positivity
  obtain ⟨V,hi,he,ha⟩ := h k hk hl hr Z hZ (by linarith only [hR,hZ'])
  let B := K/√Z/q
  have hB : 0 < B := by unfold B; positivity
  let good (p : Path × Path) := ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
    turnNear (latticeSites 0 u) 0 (u*k) (1/4) (linePath p) x j →
      ((occupiedCells Z x j).card:ℝ) ≤ V p
  refine ⟨{p | ¬ good p ∨ B ≤ V p},?_,?_⟩
  · have hg : lineLaw.real {p | ¬ good p ∨ B ≤ V p} = lineLaw.real {p | B ≤ V p} := by
      apply measureReal_congr
      filter_upwards [ha] with p hp
      simp only [show good p from hp.2,not_true_eq_false,false_or]
    rw [hg]
    apply le_of_mul_le_mul_left _ hB
    refine (mul_meas_ge_le_integral_of_nonneg (ha.mono fun _ hv => hv.1) hi B).trans
      (he.trans_eq ?_)
    unfold B
    rw [div_mul_cancel₀ _ hq.ne']
  intro p hp x j hx
  have hg : good p := by_contra fun h => hp (.inl h)
  have hv : V p ≤ B := (not_le.mp fun h => hp (.inr h)).le
  refine (hx.1.sparseVisit_card hZ (by positivity : 0 ≤ c*t*√Z)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left ((hg hx).trans hv) (by positivity)) le_rfl).trans ?_
  have hb : c*t*√Z*B = ε*t/2 := by unfold c B; field_simp
  rw [hb]
  have ht₀ : 2 ≤ ε*t := (div_le_iff₀' hε).mp ht
  linarith only [ht₀]

end OracleCount.GridCone
