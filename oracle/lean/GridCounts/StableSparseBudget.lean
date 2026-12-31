module
public import GridCounts.StableBudgetLog
public import GridCounts.StableCellBudget
import GridCounts.StableScale
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

/-! # Logarithmic width budget for a subsequence of knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the cells of the left endpoints of the retained bins as leaves.
At any dyadic scale, retained bins longer than that scale start in
distinct ancestors. The occupied tree bound then applies uniformly
over all choices of retained knots.
-/

open Finset Real MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {L D t R q : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

private def leftCells (D : ℝ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).image fun i => ⌊y i / D⌋₊

private theorem longBins_le_leftCells (hy : Route S 0 L y m) (hD : 0 < D) :
    (longBins y m D).card ≤ (leftCells D y m).card := by
  have hs : StrictMonoOn (fun i => ⌊y i / D⌋₊) (longBins y m D) := by
    intro i hi l hl hil
    obtain ⟨hi,hw⟩ := mem_filter.mp hi
    have him := mem_range.mp hi
    have hlm := mem_range.mp (mem_filter.mp hl).1
    have hle := hy.mono.monotoneOn him hlm.le hil
    have ha := Nat.floor_le (div_nonneg (hy.site him.le).2.1 hD.le)
    have hb : y i / D + 1 ≤ y l / D := by
      rw [← le_sub_iff_add_le',← sub_div,le_div_iff₀ hD]
      linarith only [hw,hle]
    exact_mod_cast (show (⌊y i / D⌋₊ : ℝ) < ⌊y l / D⌋₊ by
      linarith only [ha,hb,Nat.lt_floor_add_one (y l / D)])
  exact card_le_card_of_injOn _ (fun _ hi => mem_image_of_mem _ (mem_filter.mp hi).1) hs.injOn

private theorem longBins_le_level (hy : Route S 0 L y m) (ht : 0 < t) (v : ℕ) :
    (longBins y m (2^v/t^2)).card ≤
      ((leftCells (1/t^2) y m).image fun l => l/2^v).card := by
  refine (longBins_le_leftCells hy (by positivity)).trans_eq ?_
  rw [leftCells,leftCells,image_image]
  congr 1
  apply image_congr
  intro i _
  simp only [Function.comp_apply,← Nat.floor_div_natCast,Nat.cast_pow,Nat.cast_ofNat,div_div]
  rw [mul_comm (1/t^2),mul_one_div]

private theorem leftCells_subset (h : ∀ i ≤ m, y i ∈ x '' Set.Iic j) :
    leftCells D y m ⊆ occupiedCells D x j := by
  intro l hl
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
  obtain ⟨r,hr,he⟩ := h i (mem_range.mp hi).le
  exact mem_image.mpr ⟨r,mem_range.mpr (Nat.lt_succ_of_le hr),by rw [he]⟩

/-- The same exceptional set works for every subsequence of every
near optimizer. The per-bin charge may be increased to make the
remaining charge an arbitrarily small fraction of the large scale. -/
theorem stable_sparse_budget (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ K > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ d : ℕ,
      let t := (1/u)^((1:ℝ)/5)
      let S := latticeSites 0 u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ ⦃x y : ℕ → ℝ⦄ ⦃j m : ℕ⦄,
          turnNear S 0 (u*k) (1/4) (linePath p) x j →
          Route S 0 (u*k) y m → (∀ i ≤ m, y i ∈ x '' Set.Iic j) →
          markBudget t y m ≤ (2+2*(d:ℝ))*m + K*t/2^d := by
  obtain ⟨K,hK,hw⟩ := stable_cells hR hq
  refine ⟨K,hK,?_⟩
  filter_upwards [hw,stable_large_scale.eventually_ge_atTop 1] with u hw ht k hk hl hr d
  let t := (1/u)^((1:ℝ)/5)
  change 1 ≤ t at ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hD : 0 < 1/t^2 := by positivity
  have hD' : 1/t^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ht)
  obtain ⟨n,hn,hn'⟩ := visit_last_scale hD R
  rw [mul_one_div] at hn
  have hL : u*k ≤ R := by rwa [mul_comm]
  by_cases hd : 2*d ≤ n
  · have hn'' : 1/t^2*2^n ≤ 2*R := by
      cases n with
      | zero => rw [pow_zero,mul_one]; linarith only [hD',hR]
      | succ n =>
        rw [pow_succ (2:ℝ) n]
        linarith only [hn' n (Nat.lt_succ_self n)]
    obtain ⟨E,hE,hp⟩ := hw k hk hl hr _ hD hD' n d hn'' hd
    refine ⟨E,hE,?_⟩
    intro p hpe x y j m hx hy hsub
    have hc := hp p hpe hx _ (leftCells_subset hsub)
    have hm : ((leftCells (1/t^2) y m).card:ℝ) ≤ m :=
      Nat.cast_le.mpr (card_image_le.trans_eq (card_range m))
    have he : K/(2^d*√(1/t^2)) = K*t/2^d := by
      rw [sqrt_div (by norm_num),sqrt_one,sqrt_sq ht'.le]
      field_simp
    rw [he,nodes,Nat.cast_sum,sum_range_succ] at hc
    refine (markBudget_dyadic hy ht' hL hn).trans ?_
    have hs := sum_le_sum (s := range n) fun v _ =>
      Nat.cast_le (α := ℝ) |>.mpr (longBins_le_level hy ht' v)
    linarith only [hs,hc,mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 2*d),
      Nat.cast_nonneg (α := ℝ) (((leftCells (1/t^2) y m).image fun l => l/2^n).card)]
  refine ⟨∅,by simpa using hq.le,?_⟩
  intro p _ x y j m _ hy _
  refine (markBudget_dyadic hy ht' hL hn).trans ?_
  have hm (v : ℕ) : ((longBins y m (2^v/t^2)).card:ℝ) ≤ m :=
    Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range m))
  have hs := sum_le_sum (s := range n) fun v _ => hm v
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  have hn'' : (n:ℝ) ≤ 2*d := by exact_mod_cast (le_of_not_ge hd)
  linarith only [hs,mul_le_mul_of_nonneg_right hn'' (Nat.cast_nonneg m),
    show 0 ≤ K*t/2^d by positivity]

end OracleCount.GridCone
