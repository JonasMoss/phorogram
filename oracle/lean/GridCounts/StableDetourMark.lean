module
public import GridCounts.StableDetourDef
public import GridCounts.StableMarkRare
public import GridCounts.StableCrossExchange
import Mathlib.Tactic

/-! # Unrestricted disputes between nearby common ends

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Long incoming bins are bounded by the log-width budget. A small
chord error requires a small change of slope or a tiny adjacent bin.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

open Finset

variable {a B t K ε : ℝ} {M j m : ℕ} {x y : ℕ → ℝ} {W : ℝ → ℝ}

theorem mark_long (ht : 0 < t) (hK : 0 < K) (hε : 0 < ε) (hx : ∀ i < j, x i < x (i+1))
    (hb : markBudget t x j ≤ K*t) :
    ((longBins x j (exp (K/ε)/t^2)).card:ℝ) ≤ ε*t := by
  let I := longBins x j (exp (K/ε)/t^2)
  let f := fun i => log (1+markWidth t x i)
  have h (i : ℕ) (hi : i ∈ I) : K/ε ≤ f i := by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hi
    have := markWidth_pos ht (hx i (mem_range.mp h₀))
    apply (le_log_iff_exp_le (by positivity : 0 < 1+markWidth t x i)).mpr
    exact ((div_lt_iff₀ (by positivity)).mp h₁).le.trans (le_add_of_nonneg_left zero_le_one)
  have hs : (I.card:ℝ)*(K/ε) ≤ K*t := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg (show I ⊆ range j from
      filter_subset _ _) (fun i hi _ => log_nonneg (le_add_of_nonneg_right
      (markWidth_pos ht (hx i (mem_range.mp hi))).le))).trans ?_)
    exact (le_add_of_nonneg_left (Nat.cast_nonneg j)).trans hb
  rw [← mul_div_assoc,div_le_iff₀ hε] at hs
  apply le_of_mul_le_mul_left _ hK
  change K*(I.card:ℝ) ≤ _
  linarith only [hs]

theorem mark_chord (ht : 0 < t) (ha : 0 < a) {l p r : ℝ} (hl : l < p) (hr : p < r)
    (h₁ : a^2 < (p-l)*t^2) (h₂ : a^2 < (r-p)*t^2)
    (h₃ : a/t^2 < |edgeTurn W l p r|) :
    (a^3/2)/t^4 ≤ |W p - splitChord W p l r| := by
  have hm : (a^2/2)/t^2 ≤ (p-l)*(r-p)/(r-l) := by
    rw [div_le_div_iff₀ (by positivity) (sub_pos.mpr (hl.trans hr))]
    linarith only [mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hr),
      mul_lt_mul_of_pos_right h₂ (sub_pos.mpr hl)]
  rw [edgeTurn_chord W hl hr,abs_mul,abs_neg,abs_of_pos
    (div_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)) (sub_pos.mpr (hl.trans hr)))]
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul hm h₃.le (by positivity)
    ((show 0 ≤ a^2/2/t^2 by positivity).trans hm))

def badTriple (W : ℝ → ℝ) (s R : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  (range (j-1)).filter fun i => ¬(x (i+1)-x i ≤ s ∧
    R ≤ |W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))|)

theorem nearKnots_bound (W : ℝ → ℝ) (s R : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) :
    (nearKnots M x j y m).card ≤
      (localDisputed W s R M x j y m).card + (badTriple W s R x j).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i hi
  obtain ⟨hi',hne⟩ := mem_filter.mp hi
  obtain ⟨_,hi₂,hmiss⟩ := mem_filter.mp hi'
  by_cases h : x (i+1)-x i ≤ s ∧ R ≤ |W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))|
  · exact mem_union_left _ (mem_localDisputed.mpr ⟨hi₂,hmiss,h.1,h.2,hne⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)

theorem badTriple_bound (ht : 0 < t) (ha : 0 < a) (hx : ∀ i < j, x i < x (i+1))
    (W : ℝ → ℝ) (B : ℝ) :
    (badTriple W (B/t^2) ((a^3/2)/t^4) x j).card ≤ (longBins x j (B/t^2)).card +
        (markFlat W t a x j).card + 2*(markTiny t a x j).card := by
  let T := markTiny t a x j
  let L := longBins x j (B/t^2)
  let F := markFlat W t a x j
  have hs : badTriple W (B/t^2) ((a^3/2)/t^4) x j ⊆ L ∪ F ∪ (T ∪ T.image Nat.pred) := by
    intro i hi
    obtain ⟨hij,hbad⟩ := mem_filter.mp hi
    have hi₂ := mem_range.mp hij
    have hj : i ∈ range j := mem_range.mpr (by omega)
    by_cases hl : B/t^2 < x (i+1)-x i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,hl⟩))
    by_cases hf : |edgeTurn W (x i) (x (i+1)) (x (i+2))| ≤ a/t^2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hij,hf⟩))
    by_cases hs : markWidth t x i ≤ a^2
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hj,hs⟩))
    by_cases hs' : markWidth t x (i+1) ≤ a^2
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨i+1,mem_filter.mpr ⟨mem_range.mpr (by omega),hs'⟩,rfl⟩))
    exact (hbad ⟨le_of_not_gt hl,mark_chord ht ha (hx i (by omega)) (hx (i+1) (by omega))
      (lt_of_not_ge hs) (lt_of_not_ge hs') (lt_of_not_ge hf)⟩).elim
  rw [two_mul]
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_union_le _ _)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))))

theorem badTriple_mark (ht : 0 < t) (ha : 0 < a) (hK : 0 < K) (hε : 0 < ε)
    (hx : ∀ i < j, x i < x (i+1)) (hb : markBudget t x j ≤ K*t)
    (hf : (((markFlat W t a x j).card+(markTiny t a x j).card:ℕ):ℝ) < ε*t) :
    ((badTriple W (exp (K/ε)/t^2) ((a^3/2)/t^4) x j).card:ℝ) ≤ 3*ε*t := by
  have hc := badTriple_bound ht ha hx W (exp (K/ε))
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hc' hf
  linarith only [hc',hf,mark_long ht hK hε hx hb,
    Nat.cast_nonneg (α:=ℝ) (markFlat W t a x j).card]

end OracleCount.GridCone
