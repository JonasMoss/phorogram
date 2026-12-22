module

public import GridCounts.CellAtom
public import GridCounts.StepSum
public import GridCounts.Coarse
public import Count.FixedSample
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The chain sum for the merging inequality, transferred to the fixed
sample. For every minimizer at once, the number of bins is at most a variable
of logarithmic mean plus three times the sum of the levels of its triples. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem iid_lintegral_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ f : Batch → ℝ≥0∞, Measurable f →
    ∫⁻ X, f (sampleTimes n X) ∂iidLaw linearLaw n ≤
      ENNReal.ofReal (C*√n) * ∫⁻ w, f w ∂poissonSample uniformTime n := by
  obtain ⟨C,hC,h⟩ := fixed_sample_failure
  refine ⟨C,hC,fun n hn f hf => ?_⟩
  have hle : (iidLaw linearLaw n).map (sampleTimes n) ≤
      ENNReal.ofReal (C*√n) • poissonSample uniformTime n := by
    refine Measure.le_iff.mpr fun E hE => ?_
    rw [Measure.map_apply (measurable_sampleTimes n) hE,smul_apply,smul_eq_mul,
      ← ofReal_measureReal,← ofReal_measureReal,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h n hn E hE)
  rw [← lintegral_map hf (measurable_sampleTimes n)]
  have := lintegral_mono' hle (le_refl f)
  rwa [lintegral_smul_measure,smul_eq_mul] at this

def mergeStep (ρ κ : ℝ) (Q₀ K G n : ℕ) : ChainStep where
  next P Q := (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
    (fun R => Q.1 < R.1 ∧ Mergeable ρ P Q R)
  weight P _ R := ENNReal.ofReal (κ*(1/16:ℝ)^(lvl Q₀ K P.1 R.1))
  bin Q R w := if Q.2 + countIn (gridCell G Q.1 R.1) w = R.2 then 1 else 0

theorem mergeStep_bounded : ∃ C : ℝ, 1 ≤ C ∧ ∀ (κ : ℝ) (Q₀ K G n : ℕ), 0 < Q₀ → 0 < G → 0 < n →
    G ≤ Q₀*2^K → 0 ≤ κ →
    κ*C*(2*(√((n:ℝ)/G)/G)*(√(Q₀:ℝ)*Q₀*Q₀) + 3*√(Q₀:ℝ)/√((n:ℝ)/G)) ≤ 1 →
    (mergeStep ((n:ℝ)/G^2) κ Q₀ K G n).Bounded G n
      (fun Q R => min 1 (ENNReal.ofReal (C/(√((n:ℝ)/G)*√((R.1:ℝ)-Q.1))))) := by
  obtain ⟨C,hC,hatom⟩ := gridCell_atom
  refine ⟨C,hC,fun κ Q₀ K G n hQ hG hn hK hκ hb => ⟨?_,?_,?_,?_⟩⟩
  · intro P Q R hR
    obtain ⟨h1,h2,_⟩ := Finset.mem_filter.mp hR
    exact ⟨h2,Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)⟩
  · intro Q R
    have h := region_count (measurableSet_gridCell G Q.1 R.1) (measurableSet_gridCell G Q.1 R.1) Subset.rfl
    refine Measurable.ite ?_ measurable_const measurable_const
    exact h (MeasurableSet.of_discrete (s := {k : ℕ | Q.2+k = R.2}))
  · intro Q R h1 h2
    refine le_min ?_ ?_
    · calc _ ≤ ∫⁻ _, (1:ℝ≥0∞) ∂poissonSample uniformTime n := by
            refine lintegral_mono fun w => ?_
            change (if _ then (1:ℝ≥0∞) else 0) ≤ 1
            split <;> simp
        _ = 1 := by simp
    · refine le_trans ?_ (hatom n G Q.1 R.1 hn hG h1 h2 (R.2-Q.2))
      have hS : MeasurableSet (countIn (gridCell G Q.1 R.1) ⁻¹' {R.2-Q.2}) :=
        (measurable_countIn (measurableSet_gridCell G Q.1 R.1)) (measurableSet_singleton (R.2-Q.2))
      refine le_trans (lintegral_mono (g := (countIn (gridCell G Q.1 R.1) ⁻¹' {R.2-Q.2}).indicator 1)
        fun w => ?_) (lintegral_indicator_one hS).le
      change (if _ then (1:ℝ≥0∞) else 0) ≤ _
      split
      · next h =>
        have hm : w ∈ countIn (gridCell G Q.1 R.1) ⁻¹' {R.2-Q.2} := by
          change countIn (gridCell G Q.1 R.1) w = R.2-Q.2
          omega
        rw [indicator_of_mem hm]; rfl
      · exact zero_le
  · intro P Q hP _
    have hG' : (0:ℝ) < G := by exact_mod_cast hG
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h := step_sum (Q₀ := Q₀) (K := K) (G := G) (n := n) (s := √((n:ℝ)/G)) (C := C) (κ := κ)
      (ρ := (n:ℝ)/G^2) hQ hG hK (sqrt_pos.mpr (by positivity)) (by linarith) hκ
      (by rw [sq_sqrt (by positivity)]; field_simp) hb P Q hP
    calc _ ≤ ∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
          (fun R => Q.1 < R.1 ∧ Mergeable ((n:ℝ)/G^2) P Q R),
          ENNReal.ofReal (κ*(1/16:ℝ)^(lvl Q₀ K P.1 R.1) * (C/(√((n:ℝ)/G)*√((R.1:ℝ)-Q.1)))) := by
          refine Finset.sum_le_sum fun R _ => ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (min_le_right _ _) _
      _ = ENNReal.ofReal (∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
          (fun R => Q.1 < R.1 ∧ Mergeable ((n:ℝ)/G^2) P Q R),
          κ*(1/16:ℝ)^(lvl Q₀ K P.1 R.1) * (C/(√((n:ℝ)/G)*√((R.1:ℝ)-Q.1)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun R _ => by positivity).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h
      _ = 1 := ENNReal.ofReal_one

theorem gridCell_count {n : ℕ} {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (G : ℕ) {a b : ℕ}
    (hab : a ≤ b) : gridCum X G a + countIn (gridCell G a b) (sampleTimes n X) = gridCum X G b := by
  have hm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : cdf x < cdf y ↔ x < y := by
    unfold cdf
    constructor
    · intro h; by_contra! h'; nlinarith
    · intro h; nlinarith
  have hc : countIn (gridCell G a b) (sampleTimes n X) =
      (Finset.univ.filter fun i => (a:ℝ)/G ≤ X i ∧ X i < (b:ℝ)/G).card := by
    rw [Finset.card_filter]
    change ∑ i : Fin n, (if cdf (X i) ∈ gridCell G a b then 1 else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    refine if_congr ?_ rfl rfl
    have h1 := hm (hX i).1.le (show 0 ≤ (a:ℝ)/G by positivity)
    have h2 := hm (hX i).1.le (show 0 ≤ (b:ℝ)/G by positivity)
    change cdf ((a:ℝ)/G) ≤ cdf (X i) ∧ cdf (X i) < cdf ((b:ℝ)/G) ↔ _
    rw [← not_lt,h1,h2,not_lt]
  rw [hc,gridCum,gridCum,← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    have h1 : (a:ℝ)/G ≤ (b:ℝ)/G := div_le_div_of_nonneg_right (by exact_mod_cast hab) (Nat.cast_nonneg G)
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (h|h)
      · exact h.trans_le h1
      · exact h.2
    · intro h
      rcases lt_or_ge (X i) ((a:ℝ)/G) with h'|h'
      · exact .inl h'
      · exact .inr ⟨h',h⟩
  · refine Finset.disjoint_filter.mpr fun i _ h h' => ?_
    exact h.not_ge h'.1

theorem gridCum_zero {n : ℕ} {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (G : ℕ) :
    gridCum X G 0 = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h => ?_)
  rw [Nat.cast_zero,zero_div] at h
  exact h.not_gt (hX i).1

/-- The product of the weights along the chain of a minimizer. -/
theorem GridSeq.chain_product {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {g : ℕ → ℕ}
    (s : GridSeq B G m g) (hB : GridMinimizer X G B) (hn : 0 < n) (hG : 0 < G)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) {κ : ℝ} (hκ : 0 ≤ κ) (Q₀ K : ℕ) :
    ENNReal.ofReal (κ^(m-1)*(1/16:ℝ)^(∑ j ∈ Finset.range (m-1), lvl Q₀ K (g j) (g (j+2)))) ≤
      chainTotal (mergeStep ((n:ℝ)/G^2) κ Q₀ K G n) G n (sampleTimes n X) := by
  let p (i : ℕ) : ℕ × ℕ := (g i,gridCum X G (g i))
  have h := chain_le_total (c := mergeStep ((n:ℝ)/G^2) κ Q₀ K G n) (n := n) (p := p) (s.pos hG) s.le
    (by simp only [p]; rw [s.zero,gridCum_zero hX]) s.last (fun i hi => s.lt i hi)
    (gridCum_le X G _) ?_ (sampleTimes n X)
  · refine le_trans (le_of_eq ?_) h
    have h1 : ∏ j ∈ Finset.range m, (mergeStep ((n:ℝ)/G^2) κ Q₀ K G n).bin (p j) (p (j+1))
        (sampleTimes n X) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      exact ite_eq_left (gridCell_count hX G (s.lt j (Finset.mem_range.mp hj)).le)
    rw [h1,mul_one,← Finset.prod_pow_eq_pow_sum]
    change _ = ∏ j ∈ Finset.range (m-1), ENNReal.ofReal (κ*(1/16:ℝ)^(lvl Q₀ K (g j) (g (j+2))))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_range]
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩,
      s.lt (i+1) (by omega),?_⟩
    · have := s.le_of_le hi le_rfl
      rw [s.last] at this
      exact Nat.lt_succ_iff.mpr this
    · exact Nat.lt_succ_iff.mpr (gridCum_le X G _)
    · exact s.mergeable hB hn hG hi

theorem level_bound : ∃ c₀ A : ℝ, 0 < c₀ ∧ 0 < A ∧ ∀ (Q₀ K G n : ℕ), 0 < Q₀ → 0 < G → 0 < n →
    G ≤ n → G ≤ Q₀*2^K →
    2*(√((n:ℝ)/G)/G)*(√(Q₀:ℝ)*Q₀*Q₀) + 3*√(Q₀:ℝ)/√((n:ℝ)/G) ≤ c₀ →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw linearLaw n ≤ A*(1+log n) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ B, GridMinimizer X G B → ∀ m g, GridSeq B G m g →
        (m:ℝ) ≤ Z X + 3*(∑ j ∈ Finset.range (m-1), lvl Q₀ K (g j) (g (j+2)) : ℕ) := by
  obtain ⟨C,hC,hbd⟩ := mergeStep_bounded
  obtain ⟨D,hD,hiid⟩ := iid_lintegral_le
  have he := exp_pos 1
  refine ⟨1/(exp 1*C),log (4*D)+4,by positivity,by
    have := log_nonneg (show 1 ≤ 4*D by linarith); positivity,?_⟩
  intro Q₀ K G n hQ hG hn hGn hK hb
  let c := mergeStep ((n:ℝ)/G^2) (exp 1) Q₀ K G n
  have hc : c.Bounded G n _ := hbd (exp 1) Q₀ K G n hQ hG hn hK he.le (by
    calc _ ≤ exp 1*C*(1/(exp 1*C)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 1 := by field_simp)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := D*√n*((G+1)*(n+1) : ℕ)
  have ha : 0 < a := by unfold a; positivity
  have hm := chainTotal_measurable hc
  have hI : ∫⁻ X, chainTotal c G n (sampleTimes n X) ∂iidLaw linearLaw n ≤ ENNReal.ofReal a := by
    refine (hiid n hn _ hm).trans ?_
    unfold a
    rw [ENNReal.ofReal_mul (p := D*√n) (by positivity),ENNReal.ofReal_natCast]
    exact mul_le_mul_right (chainTotal_mean hc fun _ _ _ => min_le_left _ _) _
  have hfin : ∫⁻ X, chainTotal c G n (sampleTimes n X) ∂iidLaw linearLaw n ≠ ⊤ :=
    (hI.trans_lt ENNReal.ofReal_lt_top).ne
  have hmX : Measurable fun X => chainTotal c G n (sampleTimes n X) := hm.comp (measurable_sampleTimes n)
  have hae := ae_lt_top hmX hfin
  let W (X : Fin n → ℝ) : ℝ := (chainTotal c G n (sampleTimes n X)).toReal
  have hW : Integrable W (iidLaw linearLaw n) := integrable_toReal_of_lintegral_ne_top hmX.aemeasurable hfin
  have hWI : ∫ X, W X ∂iidLaw linearLaw n ≤ a := by
    unfold W
    rw [integral_toReal hmX.aemeasurable hae]
    exact ENNReal.toReal_le_of_le_ofReal ha.le hI
  have hloga : 0 ≤ log a := by
    apply log_nonneg
    have h1 : 1 ≤ √(n:ℝ) := one_le_sqrt.mpr hn'
    have h2 : (1:ℝ) ≤ ((G+1)*(n+1) : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    unfold a
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD h1) h2
  refine ⟨fun X => W X/a+log a,(hW.div_const a).add (integrable_const _),fun X => by
    have : 0 ≤ W X := ENNReal.toReal_nonneg
    positivity,?_,?_⟩
  · rw [integral_add (hW.div_const a) (integrable_const _),integral_div]
    have h1 : (∫ X, W X ∂iidLaw linearLaw n)/a ≤ 1 := (div_le_one ha).mpr hWI
    have h2 : log a ≤ log (4*D)+3*log n := by
      have h3 : a ≤ 4*D*(n:ℝ)^3 := by
        have h4 : √(n:ℝ) ≤ n := by
          rw [sqrt_le_left (by positivity)]
          nlinarith
        have h5 : (((G+1)*(n+1):ℕ):ℝ) ≤ 4*n^2 := by
          have : (G:ℝ) ≤ n := by exact_mod_cast hGn
          push_cast
          nlinarith
        calc a ≤ D*n*(4*n^2) := by unfold a; gcongr
          _ = _ := by ring
      have h6 := log_le_log ha h3
      have h7 : log (4*D*(n:ℝ)^3) = log (4*D)+3*log n := by
        rw [log_mul (by positivity) (by positivity),log_pow]; norm_num
      rwa [h7] at h6
    have h7 := log_nonneg hn'
    have h8 := log_nonneg (show 1 ≤ 4*D by linarith)
    have h9 : ∫ _, log a ∂iidLaw linearLaw n = log a := by simp
    rw [h9]
    nlinarith [mul_nonneg h8 h7]
  · have hint : ∀ᵐ X ∂iidLaw linearLaw n, ∀ i, X i ∈ Ioo (0:ℝ) 1 := linearLaw_pi_interior n
    filter_upwards [hint,hae] with X hX hlt B hB m g s
    have h := s.chain_product hB hn hG hX he.le Q₀ K
    set S := ∑ j ∈ Finset.range (m-1), lvl Q₀ K (g j) (g (j+2))
    have h1 : (exp 1)^(m-1)*(1/16:ℝ)^S ≤ W X := by
      refine (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp h
    have h2 : 0 < (exp 1)^(m-1)*(1/16:ℝ)^S := by positivity
    have h3 := log_le_log h2 h1
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_exp,one_div,log_inv,mul_one] at h3
    have h4 : log 16 ≤ 3 := by
      rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
      have := log_two_lt_d9
      push_cast
      linarith
    have h5 : log (W X) ≤ W X/a + log a - 1 := by
      have hWp := h2.trans_le h1
      have := log_le_sub_one_of_pos (div_pos hWp ha)
      rw [log_div hWp.ne' ha.ne'] at this
      linarith
    have h6 : (m:ℝ) ≤ ((m-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : m ≤ m-1+1)
    have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) S)
    linarith

end OracleCount
