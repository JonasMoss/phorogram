module

public import GridH1.StepTotal

/-! # The number of bins of a minimizer is at most Z plus three times the sum of its levels

This holds for every density with inf f ≥ lam > 0 and f' in L², with constants that do not depend on
f, and with E Z ≤ A (1 + log n). `levelStep` allows any functional of the bins, so that the same
sum over chains also serves the lower bound. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam c κ : ℝ} {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {k : ℕ → ℕ}

/-- Chains that satisfy the merging condition, with weight κ 16^(-level). -/
def levelStep (f g : ℝ → ℝ) (lam c κ : ℝ) (n G : ℕ) (bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞) :
    ChainStep where
  next P Q := (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
    fun R => Q.1 < R.1 ∧ Mergeable f n G P Q R
  weight P _ R := ENNReal.ofReal (κ*(1/16:ℝ)^(lev g lam c n G P.1 R.1))
  bin := bin

theorem levelStep_bounded (hf : PosDens f g lam) (hn : 0 < n) (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hb : κ*(8*C*√c) ≤ 1) {bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞}
    (hm : ∀ Q R, Measurable[regionField (Ico (gridTime f G Q.1) (gridTime f G R.1))] (bin Q R))
    (hω : ∀ Q R, Q.1 < R.1 → R.1 ≤ G → ∫⁻ w, bin Q R w ∂poissonSample uniformTime n ≤
      min 1 (ENNReal.ofReal (C/(√(n*lam)*√(gridLen G Q.1 R.1))))) :
    BoundedOn (levelStep f g lam c κ n G bin) (gridTime f G) G n
      fun Q R => min 1 (ENNReal.ofReal (C/(√(n*lam)*√(gridLen G Q.1 R.1)))) := by
  have hlam := hf.pos
  refine ⟨fun P Q R hR => ?_, hm, hω, fun P Q hP _ => ?_⟩
  · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hR
    exact ⟨h2, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)⟩
  · have h := mul_le_mul_of_nonneg_left (step_total hf hn hG hC hc P Q hP) hκ
    rw [Finset.mul_sum] at h
    calc _ ≤ ∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
          (fun R => Q.1 < R.1 ∧ Mergeable f n G P Q R),
          ENNReal.ofReal (κ*((1/16:ℝ)^(lev g lam c n G P.1 R.1) *
            (C/(√(n*lam)*√(gridLen G Q.1 R.1))))) := by
          refine Finset.sum_le_sum fun R _ => ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (min_le_right _ _) _
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun R _ => by positivity).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (h.trans hb)
      _ = 1 := ENNReal.ofReal_one

theorem countIn_times (S : Set ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) :
    countIn S (times f X) = ∑ i, if prim f (X i) ∈ S then 1 else 0 := rfl

/-- Counts between two grid points, in space and in probability time. -/
theorem gridTime_count (hf : PosDens f g lam) (X : Fin n → ℝ) (G : ℕ) {a b : ℕ} (hab : a ≤ b) :
    gridCum X G a + countIn (Ico (gridTime f G a) (gridTime f G b)) (times f X) =
      gridCum X G b := by
  have hc : countIn (Ico (gridTime f G a) (gridTime f G b)) (times f X) =
      (Finset.univ.filter fun i => (a:ℝ)/G ≤ X i ∧ X i < (b:ℝ)/G).card := by
    rw [Finset.card_filter]
    rw [countIn_times]
    have e (i) : prim f (X i) ∈ Ico (gridTime f G a) (gridTime f G b) ↔
        (a:ℝ)/G ≤ X i ∧ X i < (b:ℝ)/G :=
      and_congr hf.strict.le_iff_le hf.strict.lt_iff_lt
    simp only [e]
  rw [hc, gridCum, gridCum, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    have h1 := grid_le G hab
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact h.trans_le h1
      · exact h.2
    · intro h
      rcases lt_or_ge (X i) ((a:ℝ)/G) with h' | h'
      · exact .inl h'
      · exact .inr ⟨h', h⟩
  · refine Finset.disjoint_filter.mpr fun i _ h h' => ?_
    exact h.not_ge h'.1

theorem gridCum_origin (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (G : ℕ) : gridCum X G 0 = 0 :=
  gridCum_zero hX G

/-- The chain of a minimizer is one term of the sum. -/
theorem fit_chain (s : GridSeq B G m k) (h : GridFit f X G B) (hf : PosDens f g lam) (hn : 0 < n)
    (hG : 0 < G) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hκ : 0 ≤ κ)
    (bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞) (w : Batch) :
    ENNReal.ofReal
        (κ^(m-1)*(1/16:ℝ)^(∑ j ∈ Finset.range (m-1), lev g lam c n G (k j) (k (j+2)))) *
      ∏ j ∈ Finset.range m, bin (k j, gridCum X G (k j)) (k (j+1), gridCum X G (k (j+1))) w ≤
      chainTotal (levelStep f g lam c κ n G bin) G n w := by
  let p (i : ℕ) : ℕ × ℕ := (k i, gridCum X G (k i))
  have h1 := chain_le_total (c := levelStep f g lam c κ n G bin) (n := n) (p := p) (s.pos hG) s.le
    (by simp only [p]; rw [s.zero, gridCum_zero hX]) s.last (fun i hi => s.lt i hi)
    (gridCum_le X G _) ?_ w
  · refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    change _ = ∏ j ∈ Finset.range (m-1),
      ENNReal.ofReal (κ*(1/16:ℝ)^(lev g lam c n G (k j) (k (j+2))))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, s.lt (i+1) (by omega), ?_⟩
    · have := s.le_of_le hi le_rfl
      rw [s.last] at this
      exact Nat.lt_succ_iff.mpr this
    · exact Nat.lt_succ_iff.mpr (gridCum_le X G _)
    · exact fit_mergeable s h hf.cont hn hG hi

/-- `log_envelope` for a general density: one variable of logarithmic mean for all exponents. -/
theorem dens_envelope : ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ (F : Batch → ℝ≥0∞) (M : ℝ),
    Measurable F → 1 ≤ M → ∫⁻ w, F w ∂poissonSample uniformTime n ≤ ENNReal.ofReal M →
    ∀ {f g : ℝ → ℝ}, Dens f g →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ 1 + log (D*√n*M) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ t : ℝ, ENNReal.ofReal (exp t) ≤ F (times f X) → t ≤ Z X := by
  obtain ⟨D, hD, h⟩ := log_envelope
  refine ⟨D, hD, fun n hn F M hF hM hI {f g} hf => ?_⟩
  obtain ⟨Z, h1, h2, h3, h4⟩ := h n hn F M hF hM hI
  have hp := toLin_preserving hf n
  refine ⟨Z ∘ toLin f, hp.integrable_comp_of_integrable h1, fun X => h2 _, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ h3
    conv_rhs => rw [← hp.map_eq]
    rw [integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ h1.aestronglyMeasurable)]
    rfl
  · filter_upwards [hp.quasiMeasurePreserving.ae h4, hf.reg n] with X hX hR
    rwa [toLin_times hR] at hX

theorem log_sixteen : log 16 ≤ 3 := by
  rw [show (16:ℝ) = 2^4 by norm_num, log_pow]
  have := log_two_lt_d9
  push_cast
  linarith

/-- The constant of the envelope for sums over chains. -/
theorem chain_log {D : ℝ} (hD : 1 ≤ D) (hn : 0 < n) (hGn : G ≤ n) :
    1 + log (D*√n*((G+1)*(n+1) : ℕ)) ≤ (4+log (4*D))*(1+log n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h5 : D*√(n:ℝ)*((G+1)*(n+1) : ℕ) ≤ 4*D*(n:ℝ)^3 := by
    have h6 : √(n:ℝ) ≤ n := by
      rw [sqrt_le_left (by positivity)]; nlinarith
    have h7 : (((G+1)*(n+1) : ℕ):ℝ) ≤ 4*(n:ℝ)^2 := by
      have : (G:ℝ) ≤ n := by exact_mod_cast hGn
      push_cast; nlinarith
    calc _ ≤ D*n*(4*(n:ℝ)^2) := by gcongr
      _ = _ := by ring
  have h8 := log_le_log (by positivity) h5
  have h9 : log (4*D*(n:ℝ)^3) = log (4*D)+3*log n := by
    rw [log_mul (by positivity) (by positivity), log_pow]; norm_num
  have h10 := log_nonneg hn'
  have h11 : 0 ≤ log (4*D) := log_nonneg (by linarith)
  rw [h9] at h8
  nlinarith [mul_nonneg h11 h10]

/-- **C0.** One variable of logarithmic mean bounds the number of bins of every minimizer, up to
three times the sum of the levels of its pairs of adjacent bins. -/
theorem level_bound_dens : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ G n : ℕ, 0 < G → 0 < n → G ≤ n →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ A*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, GridFit f X G B → ∀ m k, GridSeq B G m k →
        (m:ℝ) ≤ Z X + 3*(∑ j ∈ Finset.range (m-1), lev g lam c n G (k j) (k (j+2)) : ℕ) := by
  obtain ⟨C, hC, hatom⟩ := grid_atom
  obtain ⟨D, hD, henv⟩ := dens_envelope
  have he := exp_pos 1
  have hC0 : 0 < C := by linarith
  refine ⟨(1/(exp 1*(8*C)))^2, 5+log (4*D), by positivity, by
    have := log_nonneg (show 1 ≤ 4*D by linarith); positivity, ?_⟩
  intro f g lam hf G n hG hn hGn
  have := hf.prob
  set c := (1/(exp 1*(8*C)))^2
  have hc : 0 < c := by positivity
  have hsc : √c = 1/(exp 1*(8*C)) := sqrt_sq (by positivity)
  let bin (Q R : ℕ × ℕ) (w : Batch) : ℝ≥0∞ :=
    if Q.2 + countIn (Ico (gridTime f G Q.1) (gridTime f G R.1)) w = R.2 then 1 else 0
  have hbd := levelStep_bounded (κ := exp 1) (bin := bin) hf hn hG hC0.le hc he.le
    (by rw [hsc]; exact le_of_eq (by field_simp)) (fun Q R => by
      have h := region_count (measurableSet_Ico (a := gridTime f G Q.1) (b := gridTime f G R.1))
        (measurableSet_Ico (a := gridTime f G Q.1) (b := gridTime f G R.1)) Subset.rfl
      refine Measurable.ite ?_ measurable_const measurable_const
      exact h (MeasurableSet.of_discrete (s := {i : ℕ | Q.2+i = R.2}))) (fun Q R h1 h2 => by
      refine le_min ?_ ?_
      · calc _ ≤ ∫⁻ _, (1:ℝ≥0∞) ∂poissonSample uniformTime n := by
              refine lintegral_mono fun w => ?_
              change (if _ then (1:ℝ≥0∞) else 0) ≤ 1
              split <;> simp
          _ = 1 := by simp
      · refine le_trans ?_ (hatom hf n G Q.1 R.1 hn hG h1 h2 (R.2-Q.2))
        have hS := measurable_countIn
          (measurableSet_Ico (a := gridTime f G Q.1) (b := gridTime f G R.1))
          (measurableSet_singleton (R.2-Q.2))
        refine le_trans (lintegral_mono (g := (_ ⁻¹' {R.2-Q.2}).indicator 1) fun w => ?_)
          (lintegral_indicator_one hS).le
        change (if _ then (1:ℝ≥0∞) else 0) ≤ _
        split
        · next h =>
          rw [indicator_of_mem (show w ∈ countIn _ ⁻¹' {R.2-Q.2} by
            change countIn _ w = R.2-Q.2; omega)]
          rfl
        · exact zero_le)
  have ht := gridTime_mono hf.toDens G
  obtain ⟨Z, h1, h2, h3, h4⟩ := henv n hn _ ((G+1)*(n+1) : ℕ) (chainTotal_meas ht hbd)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
    ((chainTotal_mean_le ht hbd fun _ _ _ => min_le_left _ _).trans
      (by rw [ENNReal.ofReal_natCast])) hf.toDens
  refine ⟨fun X => Z X + 1, h1.add (integrable_const _), fun X => by have := h2 X; positivity,
    ?_, ?_⟩
  · rw [integral_add h1 (integrable_const _), integral_const, probReal_univ, one_smul]
    have h5 := h3.trans (chain_log hD hn hGn)
    have h6 := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    linarith
  · filter_upwards [h4, hf.reg n] with X hX hR B hB m k s
    have h := fit_chain (c := c) s hB hf hn hG hR.mem he.le bin (times f X)
    set S := ∑ j ∈ Finset.range (m-1), lev g lam c n G (k j) (k (j+2))
    rw [Finset.prod_eq_one fun j hj => ite_eq_left
      (gridTime_count hf X G (s.lt j (Finset.mem_range.mp hj)).le), mul_one] at h
    have hpos : 0 < exp 1^(m-1)*(1/16:ℝ)^S := by positivity
    rw [← exp_log hpos] at h
    have h5 := hX _ h
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp, one_div, log_inv,
      mul_one] at h5
    have h6 : (m:ℝ) ≤ ((m-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : m ≤ m-1+1)
    have h7 := mul_le_mul_of_nonneg_left log_sixteen (Nat.cast_nonneg (α := ℝ) S)
    linarith

end OracleCount.GridH1
