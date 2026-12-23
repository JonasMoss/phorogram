module

public import PhiFinite.RoundRare
public import PhiFinite.MixGap
import Mathlib.Tactic

/-! # The mass of the knots with large steps

`knot_mass` is Lemma 2 of `oracle/notes/phi-law-finite.md`. It is `MeshExcess.weight_mean` for the
cost F_* with forbidden points, and with g(k-1)^4 for g(k-1)^2. The four cases of a knot are in
`massAt_le`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {S : Set ℕ} {k L M : ℕ}

/-- The cubes are bounded by the cost. -/
theorem cube_cost (hδ : 0 < δ) (he : 0 < e) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (g : ℕ → ℝ) (M : ℕ) :
    δ^3 * MeshExcess.knotSum (finCost δ e b g) (fun i _ j => ((j:ℝ) - i)^3) M ≤
      96 * opt (finCost δ e b g) M := by
  set c := finCost δ e b g with hc
  have h1 : MeshExcess.knotSum c (fun i _ j => ((j:ℝ) - i)^3) M ≤
      MeshExcess.knotSum c (fun i k j => 4*((k:ℝ) - i)^3 + 4*((j:ℝ) - k)^3) M := by
    refine MeshExcess.knotSum_mono fun i k j h1 h2 _ => ?_
    have ha := len_pos h1
    have hb := len_pos h2
    set a := (k:ℝ) - i
    set b := (j:ℝ) - k
    have e' : (j:ℝ) - i = a + b := by ring
    rw [e']
    nlinarith [mul_nonneg (add_pos ha hb).le (sq_nonneg (a-b))]
  have h2 := knotSum_pair_le (c := c) (f := fun i j => 4*((j:ℝ) - i)^3) (m := M)
    fun i j h _ => by have := len_pos h; positivity
  have h3 : binSum c (fun i j => δ^3/48 * (4*((j:ℝ) - i)^3)) M ≤ opt c M := by
    rw [← binSum_self]
    refine binSum_mono fun i j h _ => ?_
    have := len_pos h
    refine le_trans ?_ (base_le_fin hδ he hb g h)
    have h4 : 0 ≤ (psum g j - psum g i)^2 / ((j:ℝ) - i) := by positivity
    unfold baseCost
    rw [unit_sq hδ]; linarith
  rw [binSum_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ δ^3 by positivity)
  linarith

/-! ### Bad points -/

/-- A large step before k, or a wild window of level L. -/
def badF (k L : ℕ) : Set (ℕ → ℝ) := {g | 2^L ≤ g (k-1) ^ 2} ∪ (calmAt k L)ᶜ

theorem badF_measurable (k L : ℕ) : MeasurableSet (badF k L) := by
  have h : Measurable fun g : ℕ → ℝ => g (k-1) ^ 2 := by fun_prop
  exact (measurableSet_le measurable_const h).union (calm_measurable _ _ _).compl

/-- Constant for the bad points. -/
def cbadF : ℝ := mom 8 + 2^32 * (mom 16 + 3 * mom 32)

theorem cbadF_nonneg : 0 ≤ cbadF := by
  have := mom_nonneg 8; have := mom_nonneg 16; have := mom_nonneg 32
  unfold cbadF; positivity

theorem badF_prob (hδ : 0 < δ) (hL : 1/δ < 2^(16*(L+1))) (k : ℕ) :
    gaussLaw.real (badF k L) ≤ 2^32 * (mom 16 + 3 * mom 32) * δ^2 := by
  have h32 := mom_nonneg 32
  have h2 : (0:ℝ) < 2^L := by positivity
  have a1 : gaussLaw.real {g | 2^L ≤ g (k-1) ^ 2} ≤ mom 32 / (2^L)^32 := by
    refine (measureReal_mono fun g hg => ?_).trans (markov (F := fun g => g (k-1) ^ (2*32))
      (fun g => even_pow_nonneg _ 32) (cell_pow_integrable _ 32) (pow_pos h2 32)
      (cell_pow _ 32).le)
    have h3 := pow_le_pow_left₀ h2.le (mem_ofPred.1 hg) 32
    exact h3.trans_eq (pow_mul _ 2 32).symm
  have a2 : gaussLaw.real (calmAt k L)ᶜ ≤ 2^32 * (mom 16 + 2 * mom 32) * δ^2 :=
    (measureReal_mono subset_union_right).trans (MeshExcess.bad_prob hδ hL k)
  have a3 := measureReal_union_le (μ := gaussLaw) {g | (2:ℝ)^L ≤ g (k-1) ^ 2} (calmAt k L)ᶜ
  have hyδ : 1/((2:ℝ)^L)^32 ≤ 2^32*δ^2 := by
    rw [div_lt_iff₀ hδ] at hL
    have e' : (2:ℝ)^(16*(L+1)) = 2^16*(2^L)^16 := by rw [← pow_mul, ← pow_add]; ring_nf
    rw [e'] at hL
    have h9 := pow_le_pow_left₀ zero_le_one hL.le 2
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (h9.trans_eq ?_)
    · norm_num
    · ring
  have h4 := mul_le_mul_of_nonneg_left hyδ h32
  rw [mul_one_div] at h4
  unfold badF
  linarith

theorem badF_integrable (k L : ℕ) :
    Integrable ((badF k L).indicator fun g => g (k-1) ^ 8) gaussLaw :=
  (cell_pow_integrable (k-1) 4).indicator (badF_measurable k L)

theorem badF_mean (hδ : 0 < δ) (hL : 1/δ < 2^(16*(L+1))) (k : ℕ) :
    ∫ g, (badF k L).indicator (fun g => g (k-1) ^ 8) g ∂gaussLaw ≤ cbadF * δ := by
  have hi : Integrable (fun g : ℕ → ℝ => δ * g (k-1) ^ (2*8) +
      1/δ * (badF k L).indicator (fun _ => (1:ℝ)) g) gaussLaw :=
    ((cell_pow_integrable _ 8).const_mul _).add
      (((integrable_const (1:ℝ)).indicator (badF_measurable k L)).const_mul _)
  refine (integral_mono (badF_integrable k L) hi fun g => ?_).trans ?_
  · have h0 := even_pow_nonneg (g (k-1)) 8
    by_cases h : g ∈ badF k L
    · rw [indicator_of_mem h]
      simp only [indicator_of_mem h]
      set x := g (k-1)
      have h1 : 0 ≤ 1/δ * (δ*x^8 - 1)^2 := by positivity
      have h2 : 1/δ * (δ*x^8 - 1)^2 = δ*x^(2*8) - 2*x^8 + 1/δ*1 := by field_simp; ring
      have : 0 ≤ x^8 := by positivity
      linarith
    · rw [indicator_of_notMem h]
      simp only [indicator_of_notMem h]
      positivity
  · have e' : ∫ g, (badF k L).indicator (fun _ => (1:ℝ)) g ∂gaussLaw =
        gaussLaw.real (badF k L) := integral_indicator_one (badF_measurable k L)
    rw [integral_add ((cell_pow_integrable _ 8).const_mul _)
      (((integrable_const (1:ℝ)).indicator (badF_measurable k L)).const_mul _),
      integral_const_mul, integral_const_mul, cell_pow, e']
    have h1 := mul_le_mul_of_nonneg_left (badF_prob hδ hL k) (one_div_nonneg.2 hδ.le)
    have h2 (y : ℝ) : 1/δ * (y*δ^2) = y*δ := by field_simp
    rw [h2] at h1
    unfold cbadF
    linarith

/-! ### The cases -/

/-- The windows up to level L fit. -/
theorem levels_fit (hδ : 0 < δ) (he : 0 < e) (hL1 : 1 ≤ L) (hL : 2^(16*L) ≤ 1/δ)
    (hLe : 4 ≤ √e * 2^L) {m : ℕ} (hm : m ≤ L) : 2*(δ*√δ)*(2^L/δ)*(16^m+2) ≤ √e := by
  have h1 := eta_le hδ (unit_sq hδ) hL
  have hη := unit_pos hδ
  have hw : 0 < √e := Real.sqrt_pos.2 he
  have hx : (2:ℝ) ≤ 2^L := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hL1
  have h2 : (16:ℝ)^m ≤ (2^L)^4 := by
    calc (16:ℝ)^m ≤ 16^L := pow_le_pow_right₀ (by norm_num) hm
      _ = _ := by rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  have h3 : (2:ℝ)^(8*L) = (2^L)^8 := by rw [← pow_mul]; ring_nf
  rw [h3] at h1
  set x : ℝ := 2^L
  set η := δ*√δ
  have hx0 : 0 < x := by linarith
  have h6 : 2 ≤ x^4 := hx.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h4 : 2*x*(16^m+2) ≤ √e*x^8 := by
    calc 2*x*((16:ℝ)^m+2) ≤ 2*x*(x^4+x^4) := by gcongr
      _ = 4*x^5 := by ring
      _ ≤ √e*x*x^5 := by gcongr
      _ = √e*x^6 := by ring
      _ ≤ √e*x^8 := by gcongr <;> [linarith; norm_num]
  have h5 : 2*η*(x/δ)*(16^m+2) = η*(2*x*(16^m+2))/δ := by ring
  rw [h5, div_le_iff₀ hδ]
  calc η*(2*x*(16^m+2)) ≤ η*(√e*x^8) := by gcongr
    _ = √e*(η*x^8) := by ring
    _ ≤ _ := by gcongr

theorem massTerm_nonneg (δ e : ℝ) (S : Set ℕ) (Λ : ℝ) (M k m : ℕ) (g : ℕ → ℝ) :
    0 ≤ massTerm δ e S Λ M k m g := by
  unfold massTerm; split_ifs
  · exact mul_nonneg (lenF_nonneg _ _ _ _ _ _) (by positivity)
  · exact le_rfl

theorem massTerm_integrable (δ e : ℝ) (S : Set ℕ) (Λ : ℝ) (M k m : ℕ) :
    Integrable (massTerm δ e S Λ M k m) gaussLaw := by
  have hm : Measurable (massTerm δ e S Λ M k m) :=
    Measurable.ite (taxedF_measurable (rareSet_measurable k m))
      ((lenF_measurable δ e S k M).mul (by fun_prop)) measurable_const
  refine ((cell_pow_integrable (k-1) 2).const_mul (2*M)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (massTerm_nonneg _ _ _ _ _ _ _ _)]
  unfold massTerm; split_ifs
  · exact mul_le_mul_of_nonneg_right (lenF_le _ _ _ _ _ _) (by positivity)
  · have := even_pow_nonneg (g (k-1)) 2
    positivity

open scoped Classical in
/-- The four cases for one point. -/
theorem massAt_le (hδ : 0 < δ) (he : 0 < e) (hL1 : 1 ≤ L) (hL : 2^(16*L) ≤ 1/δ)
    (hLe : 4 ≤ √e * 2^L) (S : Set ℕ) (g : ℕ → ℝ) (k M : ℕ) :
    lenF δ e S k M g * g (k-1) ^ 4 ≤ 4097 * lenF δ e S k M g +
      δ^2 * MeshExcess.knotSum (wallCost δ e S M g)
        (fun i q j => if q = k then ((j:ℝ) - i)^3 else 0) M +
      1/δ * (badF k L).indicator (fun g => g (k-1) ^ 8) g +
      ∑ m ∈ Finset.Icc 1 L, if 16^m ≤ k then massTerm δ e S (2^L/δ) M k m g else 0 := by
  have hb0 : 0 ≤ (badF k L).indicator (fun g => g (k-1) ^ 8) g :=
    indicator_nonneg (fun _ _ => by positivity) _
  have hb1 : 0 ≤ 1/δ * (badF k L).indicator (fun g => g (k-1) ^ 8) g := by positivity
  have ht (m : ℕ) : 0 ≤ if 16^m ≤ k then massTerm δ e S (2^L/δ) M k m g else 0 := by
    split_ifs
    · exact massTerm_nonneg _ _ _ _ _ _ _ _
    · exact le_rfl
  have hs : 0 ≤ ∑ m ∈ Finset.Icc 1 L, if 16^m ≤ k then massTerm δ e S (2^L/δ) M k m g else 0 :=
    Finset.sum_nonneg fun m _ => ht m
  rcases knot_cases (wallCost δ e S M g) k M with h2 | ⟨i, j, h2, h3, h4, h5, h6, -⟩
  · have e' : lenF δ e S k M g = 0 := h2 fun i _ j => (j:ℝ) - i
    rw [e', h2 fun i _ j => ((j:ℝ) - i)^3]
    simp only [zero_mul, mul_zero, zero_add]
    linarith
  have e' : lenF δ e S k M g = (j:ℝ) - i := h6 fun i _ j => (j:ℝ) - i
  rw [e', h6 fun i _ j => ((j:ℝ) - i)^3]
  have hl0 := len_pos (h2.trans h3)
  have hk0 : 1 ≤ k := by omega
  set l := (j:ℝ) - i with hl
  set x := g (k-1) with hx
  have hl3 : 0 ≤ δ^2*l^3 := by positivity
  by_cases c1 : |x| ≤ 8
  · have h7 : x^4 ≤ 4096 := by
      calc x^4 = |x|^4 := (Even.pow_abs (by decide) x).symm
        _ ≤ 8^4 := pow_le_pow_left₀ (abs_nonneg _) c1 4
        _ = _ := by norm_num
    have := mul_le_mul_of_nonneg_left h7 hl0.le
    linarith
  push Not at c1
  by_cases c3 : g ∈ badF k L
  · rw [indicator_of_mem c3]
    have h7 : l * x^4 ≤ δ*l^2 + 1/δ*x^8 := by
      have h8 : 0 ≤ 1/δ * (δ*l - x^4)^2 := by positivity
      have h9 : 1/δ * (δ*l - x^4)^2 = δ*l^2 - 2*(l*x^4) + 1/δ*x^8 := by field_simp; ring
      have : 0 ≤ l*x^4 := by positivity
      linarith
    have h8 : δ*l^2 ≤ l + δ^2*l^3 := by
      have : 0 ≤ l*(δ*l-1)^2 := by positivity
      have : 0 ≤ δ*l^2 := by positivity
      nlinarith
    change l * x^4 ≤ 4097*l + δ^2*l^3 + 1/δ*x^8 + _
    linarith
  simp only [badF, mem_union, mem_ofPred_eq, not_or, not_le, mem_compl_iff, not_not] at c3
  obtain ⟨c4, c5⟩ := c3
  by_cases c2 : 2^L < δ*l
  · have h7 : x^4 ≤ (δ*l)^2 := by
      calc x^4 = (x^2)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg x) (c4.le.trans c2.le) 2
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
  have hroom := fin_room (S := S) (M := M) (R := 16^m) (Λ := 2^L/δ) hδ he
    (by push_cast; exact levels_fit hδ he hL1 hL hLe hmL) g h2 h3 c6 h5
  have hrare : g ∈ rareSet k m := by
    unfold rareSet
    split_ifs with h7
    · exact mem_univ g
    · have h8 := Nat.find_min hex (m := m-1) (by omega)
      exact fun h9 => h8 ⟨by omega, h9⟩
  have hflag : flagF g k = 1 := by
    unfold flagF; exact ite_eq_left (.inl ⟨hk0, c1⟩)
  have hin : g ∈ taxedF δ e S (2^L/δ) (4*8^m) k (16^m) M (rareSet k m) :=
    ⟨⟨by rw [e']; exact c6, hflag⟩, hm2, hrare⟩
  have h7 := Finset.single_le_sum
    (f := fun m => if 16^m ≤ k then massTerm δ e S (2^L/δ) M k m g else 0)
    (fun m _ => ht m) (Finset.mem_Icc.2 ⟨hm1, hmL⟩)
  have h8 : (if 16^m ≤ k then massTerm δ e S (2^L/δ) M k m g else 0) = l * x^4 := by
    rw [ite_eq_left (by omega), massTerm, ite_eq_left hin, e']
  rw [h8] at h7
  linarith

/-- The sum of λ g(k-1)^4 over the interior knots, in cells. -/
def massF (δ e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) : ℝ :=
  MeshExcess.knotSum (wallCost δ e S M g) (fun i k j => ((j:ℝ) - i) * g (k-1) ^ 4) M

/-- The bound for every path. -/
def massR (δ e : ℝ) (S : Set ℕ) (L M : ℕ) (g : ℕ → ℝ) : ℝ :=
  8194 * M + 96/δ * cost δ e S M g +
    1/δ * ∑ k ∈ Finset.Icc 1 M, (badF k L).indicator (fun g => g (k-1) ^ 8) g +
    ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
      massTerm δ e S (2^L/δ) M k m g

theorem massF_le (hδ : 0 < δ) (he : 0 < e) (hL1 : 1 ≤ L) (hL : 2^(16*L) ≤ 1/δ)
    (hLe : 4 ≤ √e * 2^L) (S : Set ℕ) (g : ℕ → ℝ) (M : ℕ) :
    massF δ e S M g ≤ massR δ e S L M g := by
  have e1 : massF δ e S M g = ∑ k ∈ Finset.Icc 1 M, lenF δ e S k M g * g (k-1) ^ 4 := by
    rw [massF, ← knot_total]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lenF, mul_comm, ← MeshExcess.knotSum_mul]
    refine MeshExcess.knotSum_congr fun i q j _ _ _ => ?_
    split_ifs with h
    · rw [h]; ring
    · rw [mul_zero]
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc 1 M) =>
    massAt_le hδ he hL1 hL hLe S g k M
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (s := Finset.Icc 1 M),
    knot_total (wallCost δ e S M g) (fun i _ j => ((j:ℝ) - i)^3) M, ← e1] at h1
  have e2 : ∑ k ∈ Finset.Icc 1 M, lenF δ e S k M g ≤ 2*M := by
    unfold lenF
    rw [knot_total (wallCost δ e S M g) (fun i _ j => (j:ℝ) - i) M]
    exact knotSum_length _ _
  have h2 := cube_cost hδ he (wall_nonneg (S := S) (M := M) hδ he g) g M
  have h3 : δ^2 * MeshExcess.knotSum (wallCost δ e S M g) (fun i _ j => ((j:ℝ) - i)^3) M ≤
      96/δ * cost δ e S M g := by
    have h4 := mul_le_mul_of_nonneg_left h2 (one_div_nonneg.2 hδ.le)
    have e3 (y : ℝ) : 1/δ * (δ^3*y) = δ^2*y := by field_simp
    rw [e3] at h4
    refine h4.trans_eq ?_
    unfold cost
    ring
  have e4 : ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ Finset.Icc 1 M,
      (if 16^m ≤ k then massTerm δ e S (2^L/δ) M k m g else 0) =
      ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
        massTerm δ e S (2^L/δ) M k m g :=
    Finset.sum_congr rfl fun m _ => (Finset.sum_filter _ _).symm
  rw [e4] at h1
  unfold massR
  linarith

theorem massR_mean (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (he : 0 < e) (he1 : e ≤ 1) (hL1 : 1 ≤ L)
    (hL : 2^(16*L) ≤ 1/δ) (hL' : 1/δ < 2^(16*(L+1))) (hLe : 4 ≤ √e * 2^L)
    (hS : ∀ k ∈ S, Odd k) (hM : Even M) (hl : 1 ≤ δ*M) :
    Integrable (massR δ e S L M) gaussLaw ∧
      ∫ g, massR δ e S L M g ∂gaussLaw ≤ (8578 + cbadF + cmass) / e * M := by
  obtain ⟨hF, hF'⟩ := cost_integrable hδ hδ1 he he1 hS hM hl
  unfold meanCost at hF'
  have hb := integrable_finsetSum (μ := gaussLaw) (Finset.Icc 1 M) fun k _ => badF_integrable k L
  have hl (m : ℕ) := integrable_finsetSum (μ := gaussLaw) ((Finset.Icc 1 M).filter (16^m ≤ ·))
    fun k _ => massTerm_integrable δ e S (2^L/δ) M k m
  have hll := integrable_finsetSum (μ := gaussLaw) (Finset.Icc 1 L) fun m _ => hl m
  have i1 : Integrable (fun g : ℕ → ℝ => 8194 * (M:ℝ) + 96/δ * cost δ e S M g) gaussLaw :=
    (integrable_const _).add (hF.const_mul _)
  have i2 : Integrable (fun g : ℕ → ℝ => 8194 * (M:ℝ) + 96/δ * cost δ e S M g +
      1/δ * ∑ k ∈ Finset.Icc 1 M, (badF k L).indicator (fun g => g (k-1) ^ 8) g) gaussLaw :=
    i1.add (hb.const_mul _)
  refine ⟨i2.add hll, ?_⟩
  have e' : ∫ g, massR δ e S L M g ∂gaussLaw =
      8194*M + 96/δ * ∫ g, cost δ e S M g ∂gaussLaw +
      1/δ * ∑ k ∈ Finset.Icc 1 M,
        ∫ g, (badF k L).indicator (fun g => g (k-1) ^ 8) g ∂gaussLaw +
      ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
        ∫ g, massTerm δ e S (2^L/δ) M k m g ∂gaussLaw := by
    unfold massR
    rw [integral_add i2 hll, integral_add i1 (hb.const_mul _),
      integral_add (integrable_const _) (hF.const_mul _), integral_const_mul (96/δ),
      integral_const_mul (1/δ),
      integral_finsetSum _ fun k _ => badF_integrable k L, integral_finsetSum _ fun m _ => hl m,
      Finset.sum_congr rfl fun m _ => integral_finsetSum _ fun k _ =>
        massTerm_integrable δ e S (2^L/δ) M k m]
    simp
  refine e'.le.trans ?_
  have hc := cmass_pos
  have hc' := cbadF_nonneg
  have b0 : 96/δ * ∫ g, cost δ e S M g ∂gaussLaw ≤ 384 * M := by
    refine (mul_le_mul_of_nonneg_left hF' (by positivity)).trans_eq ?_
    field_simp; ring
  have b1 : 1/δ * ∑ k ∈ Finset.Icc 1 M,
      ∫ g, (badF k L).indicator (fun g => g (k-1) ^ 8) g ∂gaussLaw ≤ cbadF * M := by
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc 1 M) => badF_mean hδ hL' k
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h3
    refine (mul_le_mul_of_nonneg_left h3 (one_div_nonneg.2 hδ.le)).trans_eq ?_
    field_simp
  have b2 : ∑ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
      ∫ g, massTerm δ e S (2^L/δ) M k m g ∂gaussLaw ≤ cmass/e * M := by
    have h3 : ∀ m ∈ Finset.Icc 1 L, ∑ k ∈ (Finset.Icc 1 M).filter (16^m ≤ ·),
        ∫ g, massTerm δ e S (2^L/δ) M k m g ∂gaussLaw ≤ cmass/e * M * (1/2)^m := by
      intro m hm
      have hm := Finset.mem_Icc.1 hm
      refine (mass_level hδ he he1 hm.1 (levels_fit hδ he hL1 hL hLe hm.2) S M _ fun k hk =>
        (Finset.mem_filter.1 hk).2).trans_eq ?_
      ring
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum]
    have h4 (n : ℕ) : ∑ m ∈ Finset.Icc 1 n, (1/2:ℝ)^m = 1 - (1/2)^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]; ring
    rw [h4]
    have : (0:ℝ) < (1/2)^L := by positivity
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have b3 : (8578 + cbadF) * (M:ℝ) ≤ (8578 + cbadF) / e * M :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ he).2 (mul_le_of_le_one_right (by positivity) he1))
      (Nat.cast_nonneg _)
  have e2 : (8578 + cbadF + cmass) / e * M = (8578 + cbadF) / e * M + cmass/e * M := by ring
  linarith

/-- **Lemma 2.** The only place where the tax is needed. -/
theorem knot_mass : ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (δ : ℝ) (M : ℕ) (S : Set ℕ), 0 < δ → δ ≤ δ₀ → Even M → 1 ≤ δ*M → (∀ k ∈ S, Odd k) →
      ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g)
        fun i p j => δ * ((j:ℝ) - i) * (1 + g (p-1)^4)) ∂gaussLaw ≤
          ENNReal.ofReal (K/e * (δ*M)) := by
  have hc := cmass_pos
  have hc' := cbadF_nonneg
  refine ⟨8580 + cbadF + cmass, by positivity, fun e he he1 => ?_⟩
  have hw : 0 < √e := Real.sqrt_pos.2 he
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (4/√e) (one_lt_two (α := ℝ))
  have hw1 : √e ≤ 1 := Real.sqrt_le_one.2 he1
  have hL₀1 : 1 ≤ L₀ := by
    by_contra h
    have : L₀ = 0 := by omega
    rw [this, pow_zero, div_lt_iff₀ hw] at hL₀
    linarith
  refine ⟨1/2^(16*L₀), by positivity, fun δ M S hδ hδ₀ hM hl hS => ?_⟩
  have h1 : (2:ℝ)^(16*L₀) ≤ 1/δ := by
    rw [le_div_iff₀ hδ]; rw [le_div_iff₀ (by positivity)] at hδ₀; linarith
  have h16 : (2:ℝ)^16 ≤ 2^(16*L₀) := pow_le_pow_right₀ one_le_two (by omega)
  have hδ1 : δ ≤ 1/8 := hδ₀.trans (one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num) h16))
  obtain ⟨L, hL, hL'⟩ := exists_nat_pow_near (x := 1/δ) (y := (2:ℝ)^16)
    (le_trans (by norm_num) (h16.trans h1)) (by norm_num)
  rw [← pow_mul] at hL hL'
  have hLL : L₀ ≤ L := by
    have h2 := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (h1.trans_lt hL')
    omega
  have hLe : 4 ≤ √e * 2^L := by
    rw [div_lt_iff₀ hw] at hL₀
    have h3 : (2:ℝ)^L₀ ≤ 2^L := pow_le_pow_right₀ one_le_two hLL
    have := mul_le_mul_of_nonneg_left h3 hw.le
    linarith
  obtain ⟨hi, hm⟩ := massR_mean hδ hδ1 he he1 (hL₀1.trans hLL) hL hL' hLe hS hM hl
  have key (g : ℕ → ℝ) : knotSum (chain δ e S M g)
      (fun i p j => δ * ((j:ℝ) - i) * (1 + g (p-1)^4)) ≤ δ * (2*M + massR δ e S L M g) := by
    rw [chain, knotSum_pts]
    have h2 : MeshExcess.knotSum (wallCost δ e S M g)
        (fun i p j => δ * ((j:ℝ) - i) * (1 + g (p-1)^4)) M =
        δ * (MeshExcess.knotSum (wallCost δ e S M g) (fun i _ j => (j:ℝ) - i) M +
          massF δ e S M g) := by
      rw [massF, ← MeshExcess.knotSum_add, ← MeshExcess.knotSum_mul]
      exact MeshExcess.knotSum_congr fun i p j _ _ _ => by ring
    rw [show finCost δ e (wall δ e S M g) g = wallCost δ e S M g from rfl, h2]
    exact mul_le_mul_of_nonneg_left (add_le_add (knotSum_length _ M)
      (massF_le hδ he (hL₀1.trans hLL) hL hLe S g M)) hδ.le
  have h0 (g : ℕ → ℝ) : 0 ≤ δ * (2*M + massR δ e S L M g) := by
    refine le_trans ?_ (key g)
    refine knotSum_nonneg fun i p j h1 h2 => ?_
    have := len_pos (h1.2.2.1.trans h2.2.2.1)
    positivity
  have hi2 : Integrable (fun g => δ * (2*M + massR δ e S L M g)) gaussLaw :=
    ((integrable_const _).add hi).const_mul _
  calc _ ≤ ∫⁻ g, ENNReal.ofReal (δ * (2*M + massR δ e S L M g)) ∂gaussLaw :=
        lintegral_mono fun g => ENNReal.ofReal_le_ofReal (key g)
    _ = ENNReal.ofReal (∫ g, δ * (2*M + massR δ e S L M g) ∂gaussLaw) :=
        (ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ h0)).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_const_mul, integral_add (integrable_const _) hi]
      have h3 : 2*(M:ℝ) ≤ 2/e*M :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ he).2 (by linarith)) (Nat.cast_nonneg _)
      have h4 : ∫ _ : ℕ → ℝ, 2*(M:ℝ) ∂gaussLaw = 2*M := by simp
      rw [h4]
      calc δ * (2*M + ∫ g, massR δ e S L M g ∂gaussLaw) ≤
            δ * (2/e*M + (8578 + cbadF + cmass) / e * M) := by gcongr
        _ = _ := by ring

end OracleCount.PhiFinite
