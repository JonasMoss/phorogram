module

public import PseudoRegular.MergeGrid
import Mathlib.Tactic

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure PriceLimit

variable {B : Bins} {W : ℝ → ℝ} {u : ℝ → ℝ}
variable {K k b : ℕ} {s d τ δ L : ℝ}

open Classical in
/-- Blocks where the rescaled interpolant fails the slope bound δ. -/
def lipBad (K : ℕ) (τ δ : ℝ) (u : ℝ → ℝ) : Finset ℕ :=
  (Finset.range K).filter (fun k => ∃ x ∈ Icc (k*τ) (k*τ+τ),
    ∃ y ∈ Icc (k*τ) (k*τ+τ), (δ/√τ)*|x-y| < |u x-u y|)

theorem mem_lipBad :
    k ∈ lipBad K τ δ u ↔ k < K ∧ ∃ x ∈ Icc (k*τ) (k*τ+τ),
      ∃ y ∈ Icc (k*τ) (k*τ+τ), (δ/√τ)*|x-y| < |u x-u y| := by
  simp [lipBad]

/-- At most two reciprocal block widths of grid starts fit inside one
unit interval, including both endpoints. -/
theorem unit_starts_card {A : Finset ℕ} {x : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1)
    (ha : ∀ i ∈ A, i*τ ∈ Icc x (x+1)) : (A.card : ℝ) ≤ 2/τ := by
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp; positivity
  obtain ⟨l,hl,hmin⟩ := Finset.exists_min_image A id hne
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image A id hne
  have hs : A ⊆ Finset.Icc l r := fun i hi => Finset.mem_Icc.mpr ⟨hmin i hi,hmax i hi⟩
  have hlr : l ≤ r := hmin r hr
  have hcard := Finset.card_le_card hs
  rw [Nat.card_Icc] at hcard
  have hcard' : (A.card:ℝ) ≤ (r:ℝ)+1-l := by
    rw [← Nat.cast_add_one, ← Nat.cast_sub (hlr.trans (Nat.le_succ _))]
    exact_mod_cast hcard
  rw [le_div_iff₀ ht]
  refine (mul_le_mul_of_nonneg_right hcard' ht.le).trans ?_
  linarith [(ha l hl).1,(ha r hr).2]

private def straddlers (K : ℕ) (τ : ℝ) : Finset ℕ :=
  (Finset.range K).filter fun k => (⌊k*τ⌋₊:ℝ)+1 < k*τ+τ

private theorem straddlers_card (ht : 0 < τ) (hl : 1 ≤ K*τ) :
    ((straddlers K τ).card : ℝ) ≤ 2*(K*τ) := by
  let f (k : ℕ) := ⌊k*τ⌋₊
  have hi (i j : ℕ) (hij : i < j) (hi : i ∈ straddlers K τ) : f i ≠ f j := by
    intro he
    have hi' : (f i:ℝ)+1 < i*τ+τ := (Finset.mem_filter.mp hi).2
    have hc : i*τ+τ ≤ j*τ := by
      have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      simpa [add_mul] using mul_le_mul_of_nonneg_right hij' ht.le
    rw [he] at hi'
    linarith [show j*τ < (f j:ℝ)+1 from Nat.lt_floor_add_one _]
  have hf : Set.InjOn f (straddlers K τ) := by
    intro i hi' j hj' he
    rcases lt_trichotomy i j with h|h|h
    · exact (hi _ _ h hi' he).elim
    · exact h
    · exact (hi _ _ h hj' he.symm).elim
  have hm : ∀ i ∈ straddlers K τ, f i ∈ Finset.range (⌊K*τ⌋₊+1) := by
    intro i hi
    have hle := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by gcongr)))
  have hc := Finset.card_le_card_of_injOn f hm hf
  rw [Finset.card_range] at hc
  have hc' : ((straddlers K τ).card : ℝ) ≤ (⌊K*τ⌋₊:ℝ)+1 := by exact_mod_cast hc
  linarith [Nat.floor_le (show 0 ≤ K*τ by positivity)]

private def heavyUnits (K : ℕ) (τ δ : ℝ) (B : Bins) (W : ℝ → ℝ) : Finset ℕ :=
  (Finset.range (⌊K*τ⌋₊ + 1)).filter fun j => δ/√τ < mergeLip B W j

private theorem heavyUnits_card {r : Bool} (hb : PartOn 0 (K*τ) B) (ht : 0 < τ) (hl : 1 ≤ K*τ)
    (hδ : 0 < δ) (hs : 0 ≤ s) (hc : pathPay r s W B ≤ 5*(K*τ)) :
    ((heavyUnits K τ δ B W).card : ℝ) * (δ^2/τ) ≤ 198*(K*τ) := by
  have h := mergeLip_sum_le_pay r hs W hb (⌊K*τ⌋₊+1)
  rw [Nat.cast_add_one] at h
  have ha : heavyUnits K τ δ B W ⊆ Finset.range (⌊K*τ⌋₊+1) := Finset.filter_subset _ _
  have hf (i : ℕ) (hi : i ∈ heavyUnits K τ δ B W) : δ^2/τ ≤ mergeLip B W i ^ 2 := by
    have hv : δ/√τ < mergeLip B W i := (Finset.mem_filter.mp hi).2
    simpa only [div_pow,sq_sqrt ht.le] using pow_le_pow_left₀ (by positivity) hv.le 2
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine (Finset.sum_le_sum hf).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)).trans ?_)
  linarith [Nat.floor_le (show 0 ≤ K*τ by positivity)]

private def startsIn (K : ℕ) (τ x : ℝ) : Finset ℕ :=
  (Finset.range K).filter (fun k => k*τ ∈ Icc x (x+1))

private theorem startsIn_card (K : ℕ) (ht : 0 < τ) (ht' : τ ≤ 1) (x : ℝ) :
    ((startsIn K τ x).card : ℝ) ≤ 2/τ :=
  unit_starts_card ht ht' (x := x) (fun _ h => (Finset.mem_filter.mp h).2)

private theorem startsIn_union_card (K : ℕ) (ht : 0 < τ) (ht' : τ ≤ 1) (A : Finset ℕ) :
    ((A.biUnion (fun i => startsIn K τ i)).card : ℝ) ≤ A.card * (2/τ) := by
  refine (Nat.cast_le.mpr (Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => startsIn_card K ht ht' i

private theorem lipBad_sub (hm : MergeStable s W B) (hb : PartOn 0 (K*τ) B)
    (ht : 0 < τ) (hs : 0 ≤ s) :
    lipBad K τ δ (mergeCurve B W) ⊆ straddlers K τ ∪ startsIn K τ (K*τ-1) ∪
      (heavyUnits K τ δ B W).biUnion (fun i => startsIn K τ i) := by
  intro k hk
  obtain ⟨hk,x,hx,y,hy,hxy⟩ := mem_lipBad.mp hk
  let j := ⌊k*τ⌋₊
  have hj : (j:ℝ) ≤ k*τ := Nat.floor_le (by positivity)
  have hj' : k*τ < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hk' : k*τ ≤ K*τ := by gcongr
  rw [Finset.mem_union,Finset.mem_union]
  by_cases hv : (j:ℝ)+1 < k*τ+τ
  · exact .inl (.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hv⟩))
  by_cases hw : K*τ < (j:ℝ)+1
  · exact .inl (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hk,by constructor <;> linarith⟩))
  have hu := hm.lip hs hb (Nat.cast_nonneg j) (le_of_not_gt hw)
    (show x ∈ Icc (j:ℝ) (j+1) from ⟨hj.trans hx.1,hx.2.trans (le_of_not_gt hv)⟩)
    (show y ∈ Icc (j:ℝ) (j+1) from ⟨hj.trans hy.1,hy.2.trans (le_of_not_gt hv)⟩)
  have hp : δ/√τ < mergeLip B W j :=
    lt_of_mul_lt_mul_right (hxy.trans_le hu) (abs_nonneg _)
  have hj₀ : j ∈ Finset.range (⌊K*τ⌋₊+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hk'))
  exact .inr (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hj₀,hp⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hj,hj'.le⟩⟩)

/-- Merge stability controls short-scale slopes. Count separately the
blocks crossing a unit boundary, the final partial unit, and the starts
in units with a large Lipschitz bound. -/
theorem lipBad_card {r : Bool} (hm : MergeStable s W B) (hb : PartOn 0 (K*τ) B)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hl : 1 ≤ K*τ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hs : 0 ≤ s) (hc : pathPay r s W B ≤ 5*(K*τ)) :
    ((lipBad K τ δ (mergeCurve B W)).card : ℝ) ≤ 400*((K*τ)/δ^2 + 1/τ) := by
  let A := heavyUnits K τ δ B W
  have hh : (A.card : ℝ) * (δ^2/τ) ≤ 198*(K*τ) := heavyUnits_card hb ht hl hδ hs hc
  have hh' : (A.card : ℝ) * (2/τ) ≤ 396*((K*τ)/δ^2) := by
    calc
      _ = 2*((A.card:ℝ)*(δ^2/τ))/δ^2 := by field_simp
      _ ≤ 2*(198*(K*τ))/δ^2 := by gcongr
      _ = _ := by ring
  have he : K*τ ≤ (K*τ)/δ^2 :=
    le_div_self (by positivity) (by positivity) (pow_le_one₀ hδ.le hδ')
  have hu := (Finset.card_le_card (lipBad_sub (δ := δ) hm hb ht hs)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
      (Finset.card_union_le _ _) _))
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hu'
  have h1 := straddlers_card ht hl
  have h2 := startsIn_card K ht ht' (K*τ-1)
  have h3 := (startsIn_union_card K ht ht' A).trans hh'
  unfold A at h3
  rw [show (2:ℝ)/τ = 2*(1/τ) by ring] at h2
  linarith [div_nonneg (show (0:ℝ) ≤ 1 by norm_num) ht.le]

end OracleCount.PseudoRegular
