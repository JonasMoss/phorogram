module

public import CountGap.Order
public import CountGap.Factor
public import CountGap.Leaf
import Mathlib.Tactic

/-! # One fixed partition

Proposition 4 of `oracle/notes/split-rate.md` on a mesh: a fixed partition with N inner knots is
close to the optimum only with a probability of order (K√ε)^N. -/

open MeasureTheory Finset
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh Mrg

variable {ε δ : ℝ}

private theorem leafMean_le_one (hε : 0 < ε) (δ : ℝ) (p q : ℕ) : leafMean ε δ p q ≤ 1 := by
  have h : ∀ x, ENNReal.ofReal (Real.exp (-(add δ (path δ x) p q)/(2*ε))) ≤ 1 := fun x => by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg (add_nonneg δ _ p q) (by positivity))
  exact (lintegral_mono h).trans (by simp [gaussLaw])

private theorem label_factor (hε : 0 < ε) {β : ℝ} (hβ : 0 < β) :
    2 * √(max ε β) = 2*√ε * Real.exp (lev ε β / 2) := by
  have h : max ε β = ε * Real.exp (lev ε β) := by
    unfold lev
    rw [Real.exp_monotone.map_max, Real.exp_zero, Real.exp_log (by positivity),
      mul_max_of_nonneg _ _ hε.le]
    field_simp
  rw [h, Real.sqrt_mul hε.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
  ring_nf

private theorem labels_pos {T : Mrg} {p q : ℕ} (h : T.Ok δ p q) : ∀ β ∈ T.labels, 0 < β := by
  induction T generalizing p q with
  | leaf => simp [labels]
  | node k β L R ih jh =>
    intro x hx
    simp only [labels, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact h.1
    · exact ih h.2.2.1 x hx
    · exact jh h.2.2.2 x hx

private theorem labels_prod (hε : 0 < ε) (l : List ℝ) (hl : ∀ β ∈ l, 0 < β) :
    (l.map fun β => ENNReal.ofReal (2 * √(max ε β))).prod =
      ENNReal.ofReal ((2*√ε)^l.length * Real.exp (l.map fun β => lev ε β / 2).sum) := by
  induction l with
  | nil => simp
  | cons β l ih =>
    rw [List.map_cons, List.prod_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx),
      ← ENNReal.ofReal_mul (by positivity), label_factor hε (hl β List.mem_cons_self),
      List.map_cons, List.sum_cons, Real.exp_add, List.length_cons, pow_succ]
    ring_nf

/-- The factor of one bin in terms of its level. -/
private theorem bin_factor {K L : ℝ} (hK : 0 < K) (hε : 0 < ε) {p q : ℕ}
    (hw : 0 < wid δ p q) (hL : wid δ p q ≤ L)
    (h : leafMean ε δ p q ≤ ENNReal.ofReal (K*ε/(wid δ p q)^3 + ε/L^3)) (h1 : leafMean ε δ p q ≤ 1) :
    leafMean ε δ p q ≤ ENNReal.ofReal ((K+1) * Real.exp (-lev ε (wid δ p q^3))) := by
  set w := wid δ p q
  unfold lev
  rcases le_total 0 (Real.log (w^3/ε)) with h2 | h2
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [max_eq_right h2, Real.exp_neg, Real.exp_log (by positivity), inv_div, add_mul, one_mul,
      mul_div_assoc]
    gcongr
  · refine h1.trans ?_
    rw [max_eq_left h2, neg_zero, Real.exp_zero, mul_one]
    exact ENNReal.one_le_ofReal.mpr (by linarith)

/-- **One fixed partition.** κ lists the knots, and the partition has n bins. -/
theorem fixed_le : ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ ε L : ℝ, 0 < ε → 0 < L → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ κ : ℕ → ℕ, StrictMono κ → ∀ n : ℕ, 0 < n →
      wid δ (κ 0) (κ n) ≤ L →
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(∑ l ∈ range n, bin δ (path δ x) (κ l) (κ (l+1)) -
        best (cst δ (path δ x)) (κ 0) (κ n))/ε)) ∂gaussLaw ≤
        ENNReal.ofReal ((K₁*√ε)^(n-1)) := by
  obtain ⟨K, hK, hleaf⟩ := leaf_small
  set M := (K+1)*Real.exp 13
  have hM : 1 ≤ M := by
    have := Real.one_le_exp (show (0:ℝ) ≤ 13 by norm_num)
    nlinarith
  refine ⟨2*M^2, by nlinarith, fun ε L hε hL => ?_⟩
  obtain ⟨δ₀, hδ₀, hδ₁⟩ := hleaf ε L (ε/L^3) hε hL (by positivity)
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' κ hκ n hn hw => ?_⟩
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hn1
  · simp only [Nat.succ_eq_add_one, zero_add, Nat.sub_self, pow_zero, ENNReal.ofReal_one]
    refine (lintegral_mono (g := fun _ => 1) fun x => ?_).trans (by simp [gaussLaw])
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
    rw [neg_div, sum_range_one]
    exact neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr
      (best_le_step _ (hκ zero_lt_one))) hε.le)
  obtain ⟨T, hT, mT, bT, lT⟩ := exists_order hε hδ hκ hn
  have hc (W : ℕ → ℝ) : T.cost δ W (κ 0) (κ n) = ∑ l ∈ range n, bin δ W (κ l) (κ (l+1)) := by
    rw [Mrg.cost, bT, blk, List.map_map, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    simp
  have hlen : T.labels.length = n-1 := by
    have := T.length_labels (κ 0) (κ n)
    rw [bT, blk, List.length_map, List.length_range] at this
    omega
  -- the leaves
  have hbins : ((T.bins (κ 0) (κ n)).map fun e => leafMean ε δ e.1 e.2).prod ≤
      ENNReal.ofReal ((K+1)^n * Real.exp (-∑ l ∈ range n, binLev ε δ κ l)) := by
    rw [bT, blk, List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range,
      ← sum_neg_distrib, Real.exp_sum, ← card_range n, ← prod_const, card_range, ← prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine prod_le_prod fun l hl => ?_
    simp only [Function.comp_apply, zero_add]
    have hl' := mem_range.mp hl
    have h1 := hκ (Nat.lt_succ_self l)
    have h2 : wid δ (κ l) (κ (l+1)) ≤ L :=
      (wid_le hδ (hκ.monotone (Nat.zero_le l)) (hκ.monotone hl')).trans hw
    exact bin_factor hK hε (wid_pos hδ h1) h2 (hδ₁ δ hδ hδ' _ _ h1 h2) (leafMean_le_one hε δ _ _)
  have hf := factor_le hε hδ T hT (g := fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ] at hf
  rw [labels_prod hε _ (labels_pos hT), hlen] at hf
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(T.sav ε δ (path δ x) (κ 0) (κ n) +
        T.adds δ (path δ x) (κ 0) (κ n))/(2*ε))) ∂gaussLaw := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have h1 := sav_le (W := path δ x) hε hT mT
        have h2 := adds_le (W := path δ x) hT
        rw [← hc, div_le_div_iff₀ hε (by positivity)]
        nlinarith
    _ ≤ _ := hf.trans (mul_le_mul_right hbins _)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Real.exp (T.load ε) * Real.exp (-∑ l ∈ range n, binLev ε δ κ l) ≤
            Real.exp 13^n := by
          rw [← Real.exp_add, ← Real.exp_natCast_mul]
          exact Real.exp_le_exp.mpr (by linarith)
        have h2 : M^n ≤ (M^2)^(n-1) := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hM (by omega)
        calc _ = (2*√ε)^(n-1) * ((K+1)^n * (Real.exp (T.load ε) *
              Real.exp (-∑ l ∈ range n, binLev ε δ κ l))) := by unfold Mrg.load; ring
          _ ≤ (2*√ε)^(n-1) * ((K+1)^n * Real.exp 13^n) := by gcongr
          _ = (2*√ε)^(n-1) * M^n := by rw [← mul_pow]
          _ ≤ (2*√ε)^(n-1) * (M^2)^(n-1) := by gcongr
          _ = _ := by rw [← mul_pow]; ring

end OracleCount.CountGap
