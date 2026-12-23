module

public import MeshExcess.UpperLevels

/-! # The four cases of a knot

`oracle/notes/wip/mesh-upper.md`, section 6, the cases. `weight_le` bounds the sum of λ g(k-1)^2
over the knots by the length M, the cost F, the bad points and the level terms, for every path.
The mean of the bad points is `bad_mean`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {η δ : ℝ} {k L M : ℕ} {g : ℕ → ℝ}

/-- Base cost of the taxed partition. -/
def taxedBase (η : ℝ) (g : ℕ → ℝ) (M : ℕ) : ℝ := binSum (taxCost η g) (baseCost η g) M

theorem taxedBase_nonneg (η : ℝ) (g : ℕ → ℝ) (M : ℕ) : 0 ≤ taxedBase η g M :=
  binSum_nonneg fun _ _ h _ => baseCost_nonneg η g h

/-- Sum of a function of the knots over all points. -/
theorem knot_total (c : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, knotSum c (fun i q j => if q = k then h i q j else 0) M =
      knotSum c h M := by
  rw [← knotSum_sum (Finset.Icc 1 M) c (fun k i q j => if q = k then h i q j else 0) M]
  refine knotSum_congr fun i q j h1 h2 h3 => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]

/-- Sum of the cubes. -/
theorem cube_sum (η : ℝ) (g : ℕ → ℝ) (M : ℕ) :
    η^2 * knotSum (taxCost η g) (fun i _ j => ((j:ℝ) - i)^3) M ≤ 96 * taxedBase η g M := by
  have h1 : knotSum (taxCost η g) (fun i _ j => ((j:ℝ) - i)^3) M ≤
      knotSum (taxCost η g) (fun i k j => 4*((k:ℝ) - i)^3 + 4*((j:ℝ) - k)^3) M := by
    refine knotSum_mono fun i k j h1 h2 _ => ?_
    have ha := len_pos h1
    have hb := len_pos h2
    set a := (k:ℝ) - i
    set b := (j:ℝ) - k
    have e : (j:ℝ) - i = a + b := by ring
    rw [e]
    nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b))]
  have h2 := knotSum_pair_le (c := taxCost η g) (f := fun i j => 4*((j:ℝ) - i)^3) (m := M)
    fun i j h _ => by have := len_pos h; positivity
  have h3 : binSum (taxCost η g) (fun i j => η^2/48 * (4*((j:ℝ) - i)^3)) M ≤
      taxedBase η g M := by
    refine binSum_mono fun i j h _ => ?_
    have := len_pos h
    have h4 : 0 ≤ (psum g j - psum g i)^2 / ((j:ℝ) - i) := by positivity
    unfold baseCost; linarith
  rw [binSum_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg η)
  linarith

/-- Large noise next to k, or a wild window of level L. -/
def badSet (k L : ℕ) : Set (ℕ → ℝ) := {g | 2^L ≤ |g (k-1)|} ∪ (calmAt k L)ᶜ

theorem badSet_measurable (k L : ℕ) : MeasurableSet (badSet k L) := by
  have h : Measurable fun g : ℕ → ℝ => |g (k-1)| := by fun_prop
  exact (measurableSet_le measurable_const h).union (calm_measurable _ _ _).compl

/-- The scale of the tax: η = δ^(3/2) is at most δ 2^(-8L). -/
theorem eta_le (hδ : 0 < δ) (hη2 : η^2 = δ^3) (hL : 2^(16*L) ≤ 1/δ) :
    η * 2^(8*L) ≤ δ := by
  refine abs_le_of_sq_le_sq' ?_ hδ.le |>.2
  have h1 : δ * 2^(16*L) ≤ 1 := by rwa [le_div_iff₀ hδ, mul_comm] at hL
  have e : (η * 2^(8*L))^2 = δ^2 * (δ * 2^(16*L)) := by
    rw [mul_pow, hη2, ← pow_mul, show 8*L*2 = 16*L by ring]; ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) h1

theorem room_le (hη : 0 < η) (hδ : 0 < δ) (hη2 : η^2 = δ^3) (hL1 : 1 ≤ L)
    (hL : 2^(16*L) ≤ 1/δ) {m : ℕ} (hm : m ≤ L) : 2*η*(2^L/δ)*(16^m+1) ≤ 1 := by
  have h1 := eta_le hδ hη2 hL
  have hx : (2:ℝ) ≤ 2^L := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hL1
  have h2 : (16:ℝ)^m ≤ (2^L)^4 := by
    calc (16:ℝ)^m ≤ 16^L := pow_le_pow_right₀ (by norm_num) hm
      _ = _ := by rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  have h3 : (2:ℝ)^(8*L) = (2^L)^8 := by rw [← pow_mul]; ring_nf
  rw [h3] at h1
  set x : ℝ := 2^L
  have hx0 : 0 < x := by linarith
  have h4 : 2*x*(16^m+1) ≤ x^8 := by
    have h5 : 2*x*((16:ℝ)^m+1) ≤ 2*x*(x^4+1) := by gcongr
    have h6 : 1 ≤ x^4 := one_le_pow₀ (by linarith)
    have h7 : 2*x*(x^4+1) ≤ 4*x^5 := by nlinarith
    have h8 : (4:ℝ) ≤ x^3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hx 3]
    have h9 : 4*x^5 ≤ x^3*x^5 := by gcongr
    calc _ ≤ _ := h5
      _ ≤ _ := h7
      _ ≤ _ := h9
      _ = _ := by ring
  have h5 : 2*η*(x/δ)*(16^m+1) = η*(2*x*(16^m+1))/δ := by ring
  rw [h5, div_le_one hδ]
  exact (mul_le_mul_of_nonneg_left h4 hη.le).trans h1

theorem levelTerm_nonneg (η Λ : ℝ) (M k m : ℕ) (g : ℕ → ℝ) : 0 ≤ levelTerm η Λ M k m g := by
  unfold levelTerm; split_ifs
  · exact mul_nonneg (knotLen_nonneg _ _ _ _) (sq_nonneg _)
  · exact le_rfl

open scoped Classical in
/-- The four cases for one point. -/
theorem point_le (hη : 0 < η) (hδ : 0 < δ) (hη2 : η^2 = δ^3) (hL1 : 1 ≤ L)
    (hL : 2^(16*L) ≤ 1/δ) (g : ℕ → ℝ) (k M : ℕ) :
    knotLen η k M g * g (k-1) ^ 2 ≤ 65 * knotLen η k M g +
      δ^2 * knotSum (taxCost η g) (fun i q j => if q = k then ((j:ℝ) - i)^3 else 0) M +
      1/δ * (badSet k L).indicator (fun g => g (k-1) ^ 4) g +
      ∑ m ∈ Finset.Icc 1 L, if 16^m ≤ k then levelTerm η (2^L/δ) M k m g else 0 := by
  have hb0 : 0 ≤ (badSet k L).indicator (fun g => g (k-1) ^ 4) g :=
    indicator_nonneg (fun _ _ => by positivity) _
  have hb1 : 0 ≤ 1/δ * (badSet k L).indicator (fun g => g (k-1) ^ 4) g := by positivity
  have ht (m : ℕ) : 0 ≤ if 16^m ≤ k then levelTerm η (2^L/δ) M k m g else 0 := by
    split_ifs
    · exact levelTerm_nonneg _ _ _ _ _ _
    · exact le_rfl
  have hs : 0 ≤ ∑ m ∈ Finset.Icc 1 L, if 16^m ≤ k then levelTerm η (2^L/δ) M k m g else 0 :=
    Finset.sum_nonneg fun m _ => ht m
  rcases knot_cases (taxCost η g) k M with h2 | ⟨i, j, h2, h3, h4, h5, h6, -⟩
  · have e : knotLen η k M g = 0 := h2 fun i _ j => (j:ℝ) - i
    rw [e, h2 fun i _ j => ((j:ℝ) - i)^3]
    simp only [zero_mul, mul_zero, zero_add]
    linarith
  have e : knotLen η k M g = (j:ℝ) - i := h6 fun i _ j => (j:ℝ) - i
  rw [e, h6 fun i _ j => ((j:ℝ) - i)^3]
  have hl0 := len_pos (h2.trans h3)
  have hk0 : k ≠ 0 := by omega
  set l := (j:ℝ) - i with hl
  set x := g (k-1) with hx
  have hl3 : 0 ≤ δ^2*l^3 := by positivity
  by_cases c1 : |x| ≤ 8
  · have h7 : x^2 ≤ 64 := by have := abs_le.1 c1; nlinarith
    have := mul_le_mul_of_nonneg_left h7 hl0.le
    linarith
  push Not at c1
  by_cases c3 : g ∈ badSet k L
  · rw [indicator_of_mem c3]
    have h7 : l * x^2 ≤ δ*l^2 + 1/δ*x^4 := by
      have h8 : 0 ≤ 1/δ * (δ*l - x^2)^2 := by positivity
      have h9 : 1/δ * (δ*l - x^2)^2 = δ*l^2 - 2*(l*x^2) + 1/δ*x^4 := by field_simp; ring
      have : 0 ≤ l*x^2 := by positivity
      linarith
    have h8 : δ*l^2 ≤ l + δ^2*l^3 := by
      have : 0 ≤ l*(δ*l-1)^2 := by positivity
      have : 0 ≤ δ*l^2 := by positivity
      nlinarith
    change l * x^2 ≤ 65*l + δ^2*l^3 + 1/δ*x^4 + _
    linarith
  simp only [badSet, mem_union, mem_ofPred_eq, not_or, not_le, mem_compl_iff, not_not] at c3
  obtain ⟨c4, c5⟩ := c3
  by_cases c2 : 2^L < δ*l
  · have h7 : x^2 ≤ (δ*l)^2 := sq_le_sq' (by linarith [(abs_lt.1 c4).1])
      ((abs_lt.1 c4).2.le.trans c2.le)
    have := mul_le_mul_of_nonneg_left h7 hl0.le
    have e2 : l*(δ*l)^2 = δ^2*l^3 := by ring
    linarith
  push Not at c2
  have c6 : l ≤ 2^L/δ := by rw [le_div_iff₀ hδ]; linarith
  -- the first calm level
  have hex : ∃ m, 1 ≤ m ∧ g ∈ calmAt k m := ⟨L, hL1, c5⟩
  obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm
  have hmL : m ≤ L := Nat.find_min' hex ⟨hL1, c5⟩
  have hroom := knot_room (R := 16^m) (Λ := 2^L/δ) hη
    (by push_cast; exact room_le hη hδ hη2 hL1 hL hmL) g h2 h3 c6 h5
  have hrare : g ∈ rareSet k m := by
    unfold rareSet
    split_ifs with h7
    · exact mem_univ g
    · have h8 := Nat.find_min hex (m := m-1) (by omega)
      exact fun h9 => h8 ⟨by omega, h9⟩
  have hflag : flag g k = 1 := by
    unfold flag; rw [ite_eq_right hk0, ite_eq_left c1]
  have hin : g ∈ taxed η (2^L/δ) (4*8^m) k (16^m) M (rareSet k m) :=
    ⟨⟨by rw [e]; exact c6, hflag⟩, hm2, hrare⟩
  have h7 := Finset.single_le_sum
    (f := fun m => if 16^m ≤ k then levelTerm η (2^L/δ) M k m g else 0)
    (fun m _ => ht m) (Finset.mem_Icc.2 ⟨hm1, hmL⟩)
  have h8 : (if 16^m ≤ k then levelTerm η (2^L/δ) M k m g else 0) = l * x^2 := by
    rw [ite_eq_left (by omega), levelTerm, ite_eq_left hin, e]
  rw [h8] at h7
  linarith

/-- The sum of λ g(k-1)^2 over the interior knots. -/
def weight (η : ℝ) (g : ℕ → ℝ) (M : ℕ) : ℝ :=
  knotSum (taxCost η g) (fun i k j => ((j:ℝ) - i) * g (k-1) ^ 2) M

/-- Bound for every path. -/
theorem weight_le (hη : 0 < η) (hδ : 0 < δ) (hη2 : η^2 = δ^3) (hL1 : 1 ≤ L)
    (hL : 2^(16*L) ≤ 1/δ) (g : ℕ → ℝ) (M : ℕ) :
    weight η g M ≤ 130 * M + 96/δ * taxedBase η g M +
      1/δ * ∑ k ∈ Finset.Icc 1 M, (badSet k L).indicator (fun g => g (k-1) ^ 4) g +
      ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
        levelTerm η (2^L/δ) M k m g := by
  have e1 : weight η g M = ∑ k ∈ Finset.Icc 1 M, knotLen η k M g * g (k-1) ^ 2 := by
    rw [weight, ← knot_total]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [knotLen, mul_comm, ← knotSum_mul]
    refine knotSum_congr fun i q j _ _ _ => ?_
    split_ifs with h
    · rw [h]; ring
    · rw [mul_zero]
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc 1 M) =>
    point_le hη hδ hη2 hL1 hL g k M
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (s := Finset.Icc 1 M),
    knot_total (taxCost η g) (fun i _ j => ((j:ℝ) - i)^3) M, ← e1] at h1
  have e2 : ∑ k ∈ Finset.Icc 1 M, knotLen η k M g ≤ 2*M := by
    unfold knotLen
    rw [knot_total (taxCost η g) (fun i _ j => (j:ℝ) - i) M]
    exact knotSum_length _ _
  have h2 := cube_sum η g M
  have h3 : δ^2 * knotSum (taxCost η g) (fun i _ j => ((j:ℝ) - i)^3) M ≤
      96/δ * taxedBase η g M := by
    rw [hη2] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 (one_div_nonneg.2 hδ.le)
    have e3 (y : ℝ) : 1/δ * (δ^3*y) = δ^2*y := by field_simp
    rw [e3] at h4
    refine h4.trans_eq ?_
    ring
  have e4 : ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Icc 1 M,
      (if 16^m ≤ k then levelTerm η (2^L/δ) M k m g else 0) =
      ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
        levelTerm η (2^L/δ) M k m g :=
    Finset.sum_congr rfl fun m _ => (Finset.sum_filter _ _).symm
  rw [e4] at h1
  linarith

/-! ### Bad points -/

/-- Constant for the bad points. -/
def cbad : ℝ := mom 4 + 2^32 * (mom 16 + 2 * mom 32)

theorem cbad_nonneg : 0 ≤ cbad := by
  have := mom_nonneg 4; have := mom_nonneg 16; have := mom_nonneg 32
  unfold cbad; positivity

theorem bad_prob (hδ : 0 < δ) (hL : 1/δ < 2^(16*(L+1))) (k : ℕ) :
    gaussLaw.real (badSet k L) ≤ 2^32 * (mom 16 + 2 * mom 32) * δ^2 := by
  have h16 := mom_nonneg 16
  have h32 := mom_nonneg 32
  set y : ℝ := 1/(2^L)^32 with hy
  have h2 : (0:ℝ) < 2^L := by positivity
  have hy0 : 0 < y := by positivity
  have a1 : gaussLaw.real {g | 2^L ≤ |g (k-1)|} ≤ mom 16 * y := by
    have h := sum_tail {k-1} 16 h2
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_pow, one_mul] at h
    refine h.trans_eq ?_
    rw [hy]; ring
  have hc : (calmAt k L)ᶜ ⊆ {g | (4*8^L:ℝ) ≤ |∑ l ∈ lblock k (16^L), g l|} ∪
      {g | (4*8^L:ℝ) ≤ |∑ l ∈ rblock k (16^L), g l|} := by
    intro g hg
    simp only [calmAt, calm, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hg
    exact hg.imp le_of_lt le_of_lt
  have h8 : (8:ℝ)^L ≤ 4*8^L := by have : (0:ℝ) < 8^L := by positivity
                                  linarith
  have hsq : ((1/2:ℝ)^(32*L))^2 ≤ y := by
    have e : (1/2:ℝ)^(32*L) = y := by
      rw [hy, one_div, inv_pow, one_div, ← pow_mul]; ring_nf
    rw [e]
    have : y ≤ 1 := by rw [← e]; exact pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hcl : (lblock k (16^L)).card ≤ 16^L := by rw [lblock, Nat.card_Ico]; exact tsub_tsub_le
  have a2 := (level_tail hcl h8).trans (mul_le_mul_of_nonneg_left hsq h32)
  have a3 := (level_tail (card_rblock (k := k)).le h8).trans (mul_le_mul_of_nonneg_left hsq h32)
  have a4 := (measureReal_mono hc).trans (measureReal_union_le (μ := gaussLaw) _ _)
  have a5 := measureReal_union_le (μ := gaussLaw) {g | (2:ℝ)^L ≤ |g (k-1)|} (calmAt k L)ᶜ
  have hyδ : y ≤ 2^32*δ^2 := by
    rw [div_lt_iff₀ hδ] at hL
    have e : (2:ℝ)^(16*(L+1)) = 2^16*(2^L)^16 := by rw [← pow_mul, ← pow_add]; ring_nf
    rw [e] at hL
    have h9 := pow_le_pow_left₀ zero_le_one hL.le 2
    rw [hy, div_le_iff₀ (by positivity)]
    refine le_trans ?_ (h9.trans_eq ?_)
    · norm_num
    · ring
  have h9 : gaussLaw.real (badSet k L) ≤ (mom 16 + 2*mom 32)*y := by
    unfold badSet; linarith
  refine h9.trans ?_
  have := mul_le_mul_of_nonneg_left hyδ (show 0 ≤ mom 16 + 2*mom 32 by positivity)
  linarith

theorem bad_integrable (k L : ℕ) :
    Integrable ((badSet k L).indicator fun g => g (k-1) ^ 4) gaussLaw :=
  (cell_pow_integrable (k-1) 2).indicator (badSet_measurable k L)

theorem bad_mean (hδ : 0 < δ) (hL : 1/δ < 2^(16*(L+1))) (k : ℕ) :
    ∫ g, (badSet k L).indicator (fun g => g (k-1) ^ 4) g ∂gaussLaw ≤ cbad * δ := by
  have hi : Integrable (fun g : ℕ → ℝ => δ * g (k-1) ^ (2*4) +
      1/δ * (badSet k L).indicator (fun _ => (1:ℝ)) g) gaussLaw :=
    ((cell_pow_integrable _ 4).const_mul _).add
      (((integrable_const (1:ℝ)).indicator (badSet_measurable k L)).const_mul _)
  refine (integral_mono (bad_integrable k L) hi fun g => ?_).trans ?_
  · have h0 := even_pow_nonneg (g (k-1)) 4
    by_cases h : g ∈ badSet k L
    · rw [indicator_of_mem h]
      simp only [indicator_of_mem h]
      set x := g (k-1)
      have h1 : 0 ≤ 1/δ * (δ*x^4 - 1)^2 := by positivity
      have h2 : 1/δ * (δ*x^4 - 1)^2 = δ*x^(2*4) - 2*x^4 + 1/δ*1 := by field_simp; ring
      have : 0 ≤ x^4 := by positivity
      linarith
    · rw [indicator_of_notMem h]
      simp only [indicator_of_notMem h]
      positivity
  · have e : ∫ g, (badSet k L).indicator (fun _ => (1:ℝ)) g ∂gaussLaw =
        gaussLaw.real (badSet k L) := integral_indicator_one (badSet_measurable k L)
    rw [integral_add ((cell_pow_integrable _ 4).const_mul _)
      (((integrable_const (1:ℝ)).indicator (badSet_measurable k L)).const_mul _),
      integral_const_mul, integral_const_mul, cell_pow, e]
    have h1 := mul_le_mul_of_nonneg_left (bad_prob hδ hL k) (one_div_nonneg.2 hδ.le)
    have h2 (y : ℝ) : 1/δ * (y*δ^2) = y*δ := by field_simp
    rw [h2] at h1
    unfold cbad
    linarith

end OracleCount.MeshExcess
