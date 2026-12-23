module

public import LineRisk.CopyBasic
public import SharpRisk.Window
public import SharpRisk.Squares

/-! # Count errors over short windows on the line

`line_window`: one variable bounds the squared count error of every interval in a window, and its
mean is at most a constant times (mass of the window)/n. There is no extra term 1/n, so the bounds
can be summed over infinitely many windows in the tails. `tail_var` is that sum. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open GeneralPilot SharpRisk
variable {f φ γ : ℝ → ℝ} {n : ℕ}

/-- The bias of one bin on the line. -/
theorem line_bias_le (h : LineH1 f) {l r : ℝ} (hlr : l ≤ r) :
    bias f l r ≤ (r-l)^2 * ∫ x in l..r, deriv f x ^ 2 := by
  have hf := lineH1_cont h
  refine (bias_le hf hlr (f l)).trans ?_
  have h1 : (∫ x in l..r, (f l - f x)^2) ≤ ∫ _ in l..r, (r-l) * ∫ x in l..r, deriv f x ^ 2 := by
    refine intervalIntegral.integral_mono_on hlr
      (((continuous_const.sub hf).pow 2).intervalIntegrable _ _) intervalIntegrable_const
      fun x hx => ?_
    have h0 (a b : ℝ) (hab : a ≤ b) : 0 ≤ ∫ x in a..b, deriv f x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _
    rcases hx.1.eq_or_lt with rfl | hlt
    · rw [sub_self, zero_pow two_ne_zero]; exact mul_nonneg (sub_nonneg.mpr hlr) (h0 _ _ hlr)
    rw [sub_sq_comm, lineH1_ftc h]
    refine (integral_cauchy hlt (lineH1_int h _ _) (lineH1_sq h _ _)).trans ?_
    exact mul_le_mul (by linarith [hx.2])
      (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun _ => sq_nonneg _) (lineH1_sq h _ _)) (h0 _ _ hx.1)
      (sub_nonneg.mpr hlr)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  exact h1.trans_eq (by ring)

/-- The loss of one bin on the line. -/
theorem line_bin_le (h : LineH1 f) (X : Fin n → ℝ) {l r : ℝ} (hlr : l < r) :
    binLossOf f X l r ≤ (r-l)^2 * (∫ x in l..r, deriv f x ^ 2) + massErr f X l r ^ 2/(r-l) := by
  rw [binLossOf_bias (lineH1_cont h) X hlr]
  exact add_le_add (line_bias_le h hlr.le) le_rfl

/-- The window bound on [0,1] without a term 1/n. -/
theorem unit_window : ∃ A : ℝ, 0 < A ∧ ∀ (φ γ : ℝ → ℝ), Dens φ γ → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim φ q - prim φ p ≤ 1/2 →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw φ) n) ∧
      (∫ X, Z X ∂iidLaw (densLaw φ) n) ≤ A * (prim φ q - prim φ p)/n ∧
      ∀ᵐ X ∂iidLaw (densLaw φ) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q → massErr φ X l r ^ 2 ≤ Z X := by
  obtain ⟨M, hM, h⟩ := window_pairs
  refine ⟨M+11, by linarith, fun φ γ hD n hn p q hp hpq hq hP => ?_⟩
  have := hD.prob
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  set m := prim φ q - prim φ p with hmdef
  have hm0 : 0 ≤ m := sub_nonneg.mpr (hD.mono hpq)
  rcases le_total 1 (n*m) with h1 | h1
  · obtain ⟨K, -, -, hKi, hKe, hK⟩ := h φ γ hD n hn p q hp hpq hq hP
    set v := n*m+1
    have hv : 0 < v := by positivity
    refine ⟨fun X => (K X/v + v)/2/n^2, (((hKi.div_const v).add (integrable_const v)).div_const
      2).div_const _, ?_, ?_⟩
    · rw [integral_div, integral_div, integral_add (hKi.div_const v) (integrable_const v),
        integral_div, integral_const, probReal_univ, one_smul]
      have h2 : (∫ X, K X ∂iidLaw (densLaw φ) n)/v ≤ M*v := by
        rw [div_le_iff₀ hv]; exact hKe.trans_eq (by ring)
      have h3 : v ≤ 2*(n*m) := by simp only [v]; linarith
      calc _ ≤ (M*v+v)/2/n^2 := by gcongr
        _ = (M+1)/2/n^2 * v := by ring
        _ ≤ (M+1)/2/n^2 * (2*(n*m)) := by gcongr
        _ = (M+1)*m/n := by field_simp
        _ ≤ (M+11)*m/n := by gcongr; linarith
    · filter_upwards [hK] with X hX l r hl hlr hr
      have h1 := hX l r hl hlr hr
      rw [le_div_iff₀ (by positivity)]
      set e := n * massErr φ X l r
      have h2 : massErr φ X l r ^ 2 * n^2 = e^2 := by simp only [e]; ring
      have h3 : 2*e^2*v ≤ e^4 + v^2 := by nlinarith [sq_nonneg (e^2 - v)]
      rw [h2, le_div_iff₀ two_pos, ← sub_nonneg]
      have h4 : K X/v + v - e^2*2 = (K X + v^2 - 2*e^2*v)/v := by field_simp
      rw [h4]
      exact div_nonneg (by linarith) hv.le
  · -- few points are expected: count them all
    obtain ⟨hvi, hve⟩ := hD.mass_var hn0 hp hpq hq
    refine ⟨fun X => 4*massErr φ X p q ^ 2 + 6*m^2, (hvi.const_mul 4).add (integrable_const _),
      ?_, ae_of_all _ fun X l r hl hlr hr => ?_⟩
    · rw [integral_add (hvi.const_mul 4) (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      have h2 : m^2 ≤ m/n := by
        rw [le_div_iff₀ hn']; nlinarith
      calc _ ≤ 4*(m/n) + 6*(m/n) := by gcongr
        _ = 10*(m/n) := by ring
        _ ≤ (M+11)*(m/n) := by gcongr; linarith
        _ = _ := by ring
    · have h2 : sampleMass X l r ≤ sampleMass X p q := by
        rw [sampleMass_card, sampleMass_card]
        gcongr
      have h3 : 0 ≤ sampleMass X l r := by rw [sampleMass_card]; positivity
      have h4 := hD.mono hl
      have h5 := hD.mono hr
      have h6 := hD.mono hlr
      have h7 : massErr φ X p q = sampleMass X p q - m := rfl
      have h8 : massErr φ X l r = sampleMass X l r - (prim φ r - prim φ l) := rfl
      have h9 : massErr φ X l r ^ 2 ≤ (sampleMass X p q + m)^2 := by
        rw [h8]; apply sq_le_sq'
        · simp only [m]; linarith
        · linarith
      refine h9.trans ?_
      dsimp only
      rw [h7]
      nlinarith [sq_nonneg (3*sampleMass X p q - 5*m), sq_nonneg m]

/-- **One window on the line.** The window is [a,a+w]. -/
theorem line_window : ∃ A : ℝ, 0 < A ∧ ∀ {f : ℝ → ℝ}, LineH1 f → ∀ n : ℕ, 2 ≤ n →
    ∀ a w : ℝ, 0 < w → (∫ x in a..a+w, f x) ≤ 1/2 →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (sampleLaw n (tailLaw f)) ∧
      (∫ X, Z X ∂sampleLaw n (tailLaw f)) ≤ A * (∫ x in a..a+w, f x)/n ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ l r, a ≤ l → l ≤ r → r ≤ a+w →
        massErr f X l r ^ 2 ≤ Z X := by
  obtain ⟨A, hA, hu⟩ := unit_window
  refine ⟨A, hA, fun {f} h n hn a w hw hm => ?_⟩
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  have hf := lineH1_cont h
  have hW : 0 < 4/3*w := by positivity
  set o := a - w/6 with ho
  obtain ⟨φ, γ, hD, hφ, -⟩ := exists_embed h o hW
  have e1 : o + 4/3*w*(1/8) = a := by rw [ho]; ring
  have e2 : o + 4/3*w*(7/8) = a+w := by rw [ho]; ring
  have hmass : prim φ (7/8) - prim φ (1/8) = ∫ x in a..a+w, f x := by
    rw [prim_sub hD.cont, ← e2, ← e1, ← copy_integral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by norm_num)] at hy
    exact hφ y hy
  obtain ⟨Z, hZi, hZe, hZ⟩ := hu φ γ hD n hn (1/8) (7/8) (by norm_num) (by norm_num) (by norm_num)
    (hmass.trans_le hm)
  obtain ⟨Q, _, Φ, hΦ, hc⟩ := exists_couple h hD hW hφ n
  obtain ⟨H, hHi, hHe, hH⟩ := couple_avg hΦ hZi
  refine ⟨H, hHi, by rw [hHe, ← hmass]; exact hZe, ?_⟩
  filter_upwards [hH, couple_ae hΦ hZ] with X h1 h2 l r hl hlr hr
  refine h1 _ ?_
  filter_upwards [h2, hc] with V h3 h4
  have h5 (x : ℝ) : o + 4/3*w*((x-o)/(4/3*w)) = x := by field_simp; ring
  have hl' : 1/8 ≤ (l-o)/(4/3*w) := by
    rw [le_div_iff₀ hW]; linarith
  have hr' : (r-o)/(4/3*w) ≤ 7/8 := by
    rw [div_le_iff₀ hW]; linarith
  have hlr' : (l-o)/(4/3*w) ≤ (r-o)/(4/3*w) := by gcongr
  have h6 := h3 _ _ hl' hlr' hr'
  rwa [copy_massErr (h4 X) hf hD.cont hl' hlr' hr', h5, h5] at h6

/-- Countably many nonnegative variables with bounded sums of means have a common bound for all
partial sums. -/
theorem exists_sum_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {Z : ℕ → α → ℝ}
    (hi : ∀ i, Integrable (Z i) μ) (h0 : ∀ i, ∀ᵐ x ∂μ, 0 ≤ Z i x) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ m, ∑ i ∈ Finset.range m, ∫ x, Z i x ∂μ ≤ c) :
    ∃ T : α → ℝ, Integrable T μ ∧ (∫ x, T x ∂μ) ≤ c ∧
      ∀ᵐ x ∂μ, ∀ m, ∑ i ∈ Finset.range m, Z i x ≤ T x := by
  let S (x : α) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (Z i x)
  have hm (i : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (Z i x)) μ :=
    (hi i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hS : ∫⁻ x, S x ∂μ ≤ ENNReal.ofReal c := by
    rw [lintegral_tsum hm]
    refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
    simp_rw [← fun i => ofReal_integral_eq_lintegral_ofReal (hi i) (h0 i)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg_of_ae (h0 i)]
    exact ENNReal.ofReal_le_ofReal (hs m)
  have hSm : AEMeasurable S μ := AEMeasurable.tsum hm
  have hSt : ∫⁻ x, S x ∂μ ≠ ∞ := (hS.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨fun x => (S x).toReal, integrable_toReal_of_lintegral_ne_top hSm hSt, ?_, ?_⟩
  · rw [integral_toReal hSm (ae_lt_top' hSm hSt)]
    exact ENNReal.toReal_le_of_le_ofReal hc hS
  · filter_upwards [ae_lt_top' hSm hSt, ae_all_iff.mpr h0] with x hx h1 m
    rw [← ENNReal.ofReal_le_iff_le_toReal hx.ne, ENNReal.ofReal_sum_of_nonneg fun i _ => h1 i]
    exact sum_le_tsum _

/-- **The tails.** One variable bounds the sum of the losses of all chains with one bin in each
window [a i, a i + 3w] and bins of length at least w. -/
theorem tail_var : ∃ A : ℝ, 0 < A ∧ ∀ {f : ℝ → ℝ}, LineH1 f → ∀ n : ℕ, 2 ≤ n →
    ∀ (a : ℕ → ℝ) (w e p : ℝ), 0 < w → 0 ≤ e → 0 ≤ p →
    (∀ i, (∫ x in a i..a i+3*w, f x) ≤ 1/2) →
    (∀ m, ∑ i ∈ Finset.range m, ∫ x in a i..a i+3*w, f x ≤ p) →
    (∀ m, ∑ i ∈ Finset.range m, ∫ x in a i..a i+3*w, deriv f x ^ 2 ≤ e) →
    ∃ T : (Fin n → ℝ) → ℝ, Integrable T (sampleLaw n (tailLaw f)) ∧
      (∫ X, T X ∂sampleLaw n (tailLaw f)) ≤ 9*w^2*e + A*p/(n*w) ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw f), ∀ l r : ℕ → ℝ,
        (∀ i, a i ≤ l i ∧ l i + w ≤ r i ∧ r i ≤ a i+3*w) →
          ∀ m, ∑ i ∈ Finset.range m, binLossOf f X (l i) (r i) ≤ T X := by
  obtain ⟨A, hA, hw1⟩ := line_window
  refine ⟨A, hA, fun {f} h n hn a w e p hw he hp h1 h2 h3 => ?_⟩
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw f)) := by unfold sampleLaw; infer_instance
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  choose Z hZi hZe hZ using fun i => hw1 h n hn (a i) (3*w) (by positivity) (h1 i)
  let E (i : ℕ) : ℝ := ∫ x in a i..a i+3*w, deriv f x ^ 2
  have hE (i : ℕ) : 0 ≤ E i :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  have hZ0 (i : ℕ) : ∀ᵐ X ∂sampleLaw n (tailLaw f), 0 ≤ Z i X := by
    filter_upwards [hZ i] with X hX
    exact (sq_nonneg _).trans (hX (a i) (a i) le_rfl le_rfl (by linarith))
  obtain ⟨T, hTi, hTe, hT⟩ := exists_sum_bound (μ := sampleLaw n (tailLaw f))
    (Z := fun i X => 9*w^2*E i + Z i X/w) (c := 9*w^2*e + A*p/(n*w))
    (fun i => (integrable_const _).add ((hZi i).div_const w))
    (fun i => (hZ0 i).mono fun X hX => by have := hE i; positivity) (by positivity) fun m => by
      have h4 (i : ℕ) : ∫ X, (9*w^2*E i + Z i X/w) ∂sampleLaw n (tailLaw f) ≤
          9*w^2*E i + A/(n*w)*(∫ x in a i..a i+3*w, f x) := by
        rw [integral_add (integrable_const _) ((hZi i).div_const w), integral_const,
          probReal_univ, one_smul, integral_div]
        refine add_le_add le_rfl ?_
        rw [div_le_iff₀ hw]
        exact (hZe i).trans_eq (by field_simp)
      refine (Finset.sum_le_sum fun i _ => h4 i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h5 : A*p/(n*w) = A/(n*w)*p := by ring
      rw [h5]
      exact add_le_add (mul_le_mul_of_nonneg_left (h3 m) (by positivity))
        (mul_le_mul_of_nonneg_left (h2 m) (by positivity))
  refine ⟨T, hTi, hTe, ?_⟩
  filter_upwards [hT, ae_all_iff.mpr hZ, ae_all_iff.mpr hZ0] with X h4 h5 h6 l r hlr m
  refine (Finset.sum_le_sum fun i _ => ?_).trans (h4 m)
  obtain ⟨ha, hb, hc⟩ := hlr i
  refine (line_bin_le h X (by linarith)).trans (add_le_add ?_ ?_)
  · have h7 : ∫ x in l i..r i, deriv f x ^ 2 ≤ E i :=
      intervalIntegral.integral_mono_interval ha (by linarith) hc
        (Eventually.of_forall fun _ => sq_nonneg _) (lineH1_sq h _ _)
    have h8 : (r i - l i)^2 ≤ 9*w^2 := by nlinarith
    exact mul_le_mul h8 h7 (intervalIntegral.integral_nonneg_of_forall (by linarith)
      fun _ => sq_nonneg _) (by positivity)
  · exact div_le_div₀ (h6 i) (h5 i _ _ ha (by linarith) hc) hw (by linarith)

end OracleCount.LineRisk
