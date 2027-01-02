module

public import GridH1.SubdivisionWeight
public import GridH1.SpotCharge

/-! # A common bound for chains with large-denominator ties

Section 2 of `grid-subdivisions.md`. Only ties with positive height at most
M and denominator at least h^(5/4) may remain. Changing heights need only
pass the weak merge test. The price of allowing all such fits, including
sample-dependent choices, is one random variable of logarithmic mean.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral

variable {f g : ℝ → ℝ} {lam c M h C : ℝ} {n G m : ℕ}
  {X : Fin n → ℝ} {B : Bins} {k : ℕ → ℕ}

/-- The grid site and count at a knot of the sequence. -/
def subdivisionPoint (X : Fin n → ℝ) (G : ℕ) (k : ℕ → ℕ) (i : ℕ) : Pt :=
  (k i, gridCum X G (k i))

/-- Indices of adjacent pairs with equal empirical heights. -/
def tieIndices (X : Fin n → ℝ) (G m : ℕ) (k : ℕ → ℕ) : Finset ℕ :=
  let p := subdivisionPoint X G k
  (Finset.range (m-1)).filter fun i => detCount (p i) (p (i+1)) (p (i+2)) = 0

/-- Condition on a sequence after the unwanted equal pairs have been merged. -/
def LargeTies (M h : ℝ) (X : Fin n → ℝ) (G m : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ i ∈ tieIndices X G m k, LargeDenom M h n G
    (subdivisionPoint X G k i) (subdivisionPoint X G k (i+1))

/-- A factor of e per new bin, h^(1/4) per tie and 16^(-level) per pair. -/
def subdivisionStep (f g : ℝ → ℝ) (lam c M h : ℝ) (n G : ℕ) : ChainStep where
  next P Q := (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
    fun R => Q.1 < R.1 ∧ Mergeable f n G P Q R ∧
      (detCount P Q R = 0 → LargeDenom M h n G P Q)
  weight P Q R := ENNReal.ofReal (exp 1 *
    ((1/16:ℝ)^(subdivisionLevel g lam c h n G P.1 R.1) *
      (if detCount P Q R = 0 then h^(1/4:ℝ) else 1)))
  bin Q R := {w | Q.2 + countIn (Ico (gridTime f G Q.1) (gridTime f G R.1)) w = R.2}.indicator 1

/-- The rewarded chain satisfies the continuation hypothesis for the
Poisson chain sum at a sufficiently small constant c. -/
theorem subdivisionStep_bounded (hf : PosDens f g lam) (hn : 0 < n) (hg : 0 < G)
    (hC : 0 ≤ C) (hc : 0 < c) (hM : 0 < M) (hh : 0 < h)
    (hb : exp 1*((4*M/√lam+448)*C*√c) ≤ 1)
    (hat : ∀ a b : ℕ, a < b → b ≤ G → ∀ k : ℕ, (poissonSample uniformTime n)
      {w | countIn (Ico (gridTime f G a) (gridTime f G b)) w = k} ≤
        ENNReal.ofReal (C/(√(n*lam)*√(gridLen G a b)))) :
    BoundedOn (subdivisionStep f g lam c M h n G) (gridTime f G) G n
      fun Q R => min 1 (ENNReal.ofReal (C/(√(n*lam)*√(gridLen G Q.1 R.1)))) := by
  have meas (Q R : Pt) : MeasurableSet[regionField (Ico (gridTime f G Q.1) (gridTime f G R.1))]
      {w | Q.2 + countIn (Ico (gridTime f G Q.1) (gridTime f G R.1)) w = R.2} :=
    region_count measurableSet_Ico measurableSet_Ico Subset.rfl
      (MeasurableSet.of_discrete (s := {i : ℕ | Q.2+i = R.2}))
  refine ⟨fun P Q R hR => ?_,fun Q R => measurable_const.indicator (meas Q R),
    fun Q R h₁ h₂ => ?_,fun P Q hp _ => ?_⟩
  · obtain ⟨h₁,h₂,_⟩ := Finset.mem_filter.mp hR
    exact ⟨h₂,Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h₁).1)⟩
  · simp only [subdivisionStep]
    rw [lintegral_indicator_one (region_le measurableSet_Ico _ (meas Q R))]
    refine le_min prob_le_one ((measure_mono ?_).trans (hat Q.1 R.1 h₁ h₂ (R.2-Q.2)))
    intro w hw
    simp only [mem_ofPred_eq] at hw ⊢
    omega
  · let S := (subdivisionStep f g lam c M h n G).next P Q
    have hw := subdivision_total hf hc hM hh hn hg hC hp S (by
      intro R hR
      obtain ⟨hR,hr,hm,he⟩ := Finset.mem_filter.mp hR
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hR
      exact ⟨hr,Nat.lt_succ_iff.mp (Finset.mem_range.mp h₁),
        Nat.lt_succ_iff.mp (Finset.mem_range.mp h₂),hm,he⟩)
    have hsum := (mul_le_mul_of_nonneg_left hw (exp_pos 1).le).trans hb
    rw [Finset.mul_sum] at hsum
    have hsum' := ENNReal.ofReal_le_ofReal hsum
    rw [ENNReal.ofReal_sum_of_nonneg,ENNReal.ofReal_one] at hsum'
    · refine le_trans (Finset.sum_le_sum fun R _ => ?_) hsum'
      rw [← mul_assoc,ENNReal.ofReal_mul]
      · exact mul_le_mul_right (min_le_right _ _) _
      · split <;> positivity
    · intro R _
      split <;> positivity

/-- A fit with the specified ties contributes its whole weight to the sum. -/
theorem subdivision_chain (hf : PosDens f g lam) (hn : 0 < n) (hg : 0 < G)
    (hh : 0 < h) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hB : GridFit f X G B)
    (s : GridSeq B G m k) (ht : LargeTies M h X G m k) :
    ENNReal.ofReal (exp 1^(m-1) *
      ((1/16:ℝ)^(∑ j ∈ Finset.range (m-1), subdivisionLevel g lam c h n G (k j) (k (j+2))) *
        (h^(1/4:ℝ))^(tieIndices X G m k).card)) ≤
      chainTotal (subdivisionStep f g lam c M h n G) G n (times f X) := by
  let p := subdivisionPoint X G k
  have h₁ := chain_le_total (c := subdivisionStep f g lam c M h n G)
    (n := n) (p := p) (s.pos hg) s.le
    (by simp only [p,subdivisionPoint,s.zero,gridCum_zero hX]) s.last (fun i hi => s.lt i hi)
    (gridCum_le X G _) ?_ (times f X)
  · refine le_trans (le_of_eq ?_) h₁
    have hbin (j) (hj : j ∈ Finset.range m) :
        (subdivisionStep f g lam c M h n G).bin (p j) (p (j+1)) (times f X) = 1 := by
      simp only [subdivisionStep,p,subdivisionPoint]
      rw [indicator_of_mem (gridTime_count hf X G (s.lt j (Finset.mem_range.mp hj)).le)]
      rfl
    rw [Finset.prod_eq_one hbin,mul_one]
    change _ = ∏ j ∈ Finset.range (m-1), ENNReal.ofReal (exp 1 *
      ((1/16:ℝ)^(subdivisionLevel g lam c h n G (k j) (k (j+2))) *
        (if detCount (p j) (p (j+1)) (p (j+2)) = 0 then h^(1/4:ℝ) else 1)))
    rw [← ENNReal.ofReal_prod_of_nonneg,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_range,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_filter,Finset.prod_const]
    · rfl
    intro j _
    split <;> positivity
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩,s.lt (i+1) (by omega),
      fit_mergeable s hB hf.cont hn hg hi,fun he => ht i
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),he⟩)⟩
    · have := s.le_of_le hi le_rfl
      rw [s.last] at this
      exact Nat.lt_succ_iff.mpr this
    · exact Nat.lt_succ_iff.mpr (gridCum_le X G _)

/-- A single integrable envelope for all fits with only large-denominator
ties. The parameter h is arbitrary and deterministic. For h = (n²/G)^(1/5)
the length cutoff in sample units at level j is c h² 2^j. -/
theorem subdivision_level_bound (hf : PosDens f g lam) (hM : 0 < M) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ G n : ℕ, 0 < G → 0 < n → G ≤ n^2 → ∀ h : ℝ, 0 < h →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ A*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, GridFit f X G B → ∀ m k, GridSeq B G m k →
        LargeTies M h X G m k →
        (m:ℝ) + (tieIndices X G m k).card * (log h / 4) ≤ Z X +
          3*(∑ j ∈ Finset.range (m-1), subdivisionLevel g lam c h n G (k j) (k (j+2)) : ℕ) := by
  obtain ⟨C,hC,hatom⟩ := grid_atom
  obtain ⟨D,hD,henv⟩ := dens_envelope
  have hl := hf.pos
  have hC0 : 0 < C := by linarith
  let a := 1/(exp 1*((4*M/√lam+448)*C))
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^2,5+log (4*D),by positivity,by
    have := log_nonneg (show 1 ≤ 4*D by linarith); positivity,?_⟩
  intro G n hG hn hGn h hh
  have := hf.prob
  have hbd := subdivisionStep_bounded (c := a^2) hf hn hG hC0.le (by positivity) hM hh
    (by rw [sqrt_sq ha.le]; unfold a; exact le_of_eq (by field_simp))
    (fun a b => hatom hf n G a b hn hG)
  have ht := gridTime_mono hf.toDens G
  obtain ⟨Z,h₁,h₂,h₃,h₄⟩ := henv n hn _ ((G+1)*(n+1) : ℕ) (chainTotal_meas ht hbd)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
    ((chainTotal_mean_le ht hbd fun _ _ _ => min_le_left _ _).trans
      (by rw [ENNReal.ofReal_natCast])) hf.toDens
  refine ⟨fun X => Z X + 1,h₁.add (integrable_const _),fun X => by have := h₂ X; positivity,?_,?_⟩
  · rw [integral_add h₁ (integrable_const _),integral_const,probReal_univ,one_smul]
    have h₅ := h₃.trans (chain_log_sq hD hn hGn)
    have h₆ := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    linarith
  · filter_upwards [h₄,hf.reg n] with X hX hR B hB m k s hties
    have hw := subdivision_chain (c := a^2) hf hn hG hh hR.mem hB s hties
    set S := ∑ j ∈ Finset.range (m-1), subdivisionLevel g lam (a^2) h n G (k j) (k (j+2))
    have hp : 0 < exp 1^(m-1)*((1/16:ℝ)^S*(h^(1/4:ℝ))^(tieIndices X G m k).card) :=
      by positivity
    rw [← exp_log hp] at hw
    have hb := hX _ hw
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_rpow hh,log_exp,one_div,log_inv] at hb
    have hm : (m:ℝ) ≤ ((m-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : m ≤ m-1+1)
    have hs := mul_le_mul_of_nonneg_left log_sixteen (Nat.cast_nonneg (α := ℝ) S)
    linarith

end OracleCount.GridH1
