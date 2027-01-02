module

public import GridH1.StrictTotal
public import GridH1.SpotCharge

/-! Only strict comparisons are needed for a least-count fit. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lam c κ : ℝ} {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {k : ℕ → ℕ}

/-- Every adjacent merge increases loss. -/
def Unmergeable (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : Prop :=
  ∀ l x r, (l,x) ∈ B → (x,r) ∈ B →
    0 < (fittedCDF X l r x - leftCDF X x) *
      (2*chordDev f l x r - (fittedCDF X l r x - leftCDF X x))

theorem min_strict (hf : Continuous f) (X : Fin n → ℝ) (hG : 0 < G) :
    ∃ B, GridFit f X G B ∧ gridMinOf f G X = (occupied X B:ℝ) ∧
      Unmergeable f X B := by
  let S := (gridPartitions G).filter fun B => GridFit f X G B ∧
    gridMinOf f G X = (occupied X B:ℝ)
  have hS : S.Nonempty := by
    obtain ⟨C, _, hC, _, he, _⟩ := counts_attained f X hG
    exact ⟨C, Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr hC.1, hC, he⟩⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image S Finset.card hS
  obtain ⟨_, hB, hocc⟩ := Finset.mem_filter.mp hB
  refine ⟨B, hB, hocc, fun l x r he hx => ?_⟩
  have hloss := join_lossOf hB.1 he hx f X
  rw [bin_gain hf (hB.1.proper _ he).2.1 (hB.1.proper _ hx).2.1] at hloss
  by_contra! h0
  have hw : 0 < (x-l)*(r-x) := mul_pos (sub_pos.mpr (hB.1.proper _ he).2.1)
    (sub_pos.mpr (hB.1.proper _ hx).2.1)
  have hr : 0 < r-l := sub_pos.mpr ((hB.1.proper _ he).2.1.trans (hB.1.proper _ hx).2.1)
  have low := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr.le h0) hw.le
  have hJv := hB.1.join he hx
  have hJ : GridFit f X G (joinBin B l x r) := ⟨hJv, fun C hC => by
    rw [hJv.histLoss_cont X hf, hC.histLoss_cont X hf]
    linarith [gridFit_lossOf hf hB hC]⟩
  have hle := hB.1.join_occupied he hx X
  have hge := (gridFit_between hJ).1
  rw [hocc] at hge
  have hge' : occupied X B ≤ occupied X (joinBin B l x r) := by exact_mod_cast hge
  have := hmin _ (Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr hJ.1, hJ, by
    rw [hocc]; exact_mod_cast le_antisymm hge' hle⟩)
  have hcard := hB.1.join_card he hx
  omega

theorem strict_pair (s : GridSeq B G m k) (h : Unmergeable f X B) (hn : 0 < n)
    (hG : 0 < G) {i : ℕ} (hi : i+2 ≤ m) :
    StrictPair f n G (k i, gridCum X G (k i)) (k (i+1), gridCum X G (k (i+1)))
      (k (i+2), gridCum X G (k (i+2))) := by
  have h1 := s.lt i (by omega)
  have h2 := s.lt (i+1) (by omega)
  have h3 := h _ _ _ (s.mem i (by omega)) (s.mem (i+1) (by omega))
  rw [fitted_grid X hn hG h1 h2] at h3
  have hs : (0:ℝ) < n*((k (i+2):ℝ)-k i) := mul_pos (by exact_mod_cast hn)
    (sub_pos.mpr (by exact_mod_cast h1.trans h2))
  unfold StrictPair detCount
  dsimp only
  set z := ((gridCum X G (k (i+2)):ℝ)-gridCum X G (k (i+1)))*((k (i+1):ℝ)-k i) -
        ((gridCum X G (k (i+1)):ℝ)-gridCum X G (k i))*((k (i+2):ℝ)-k (i+1))
  set D := chordDev f ((k i:ℝ)/G) ((k (i+1):ℝ)/G) ((k (i+2):ℝ)/G)
  set w := (n:ℝ)*((k (i+2):ℝ)-k i)
  have e : z*(2*w*D - z) = w^2*(z/w*(2*D-z/w)) := by field_simp
  rw [e]; exact mul_pos (by positivity) h3

/-- Chains that satisfy the merging condition, with weight κ 16^(-level). -/
def strictStep (f g : ℝ → ℝ) (lam c κ : ℝ) (n G : ℕ) (bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞) :
    ChainStep where
  next P Q := (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
    fun R => Q.1 < R.1 ∧ StrictPair f n G P Q R
  weight P _ R := ENNReal.ofReal (κ*(1/16:ℝ)^(strictLev g lam c n G P.1 R.1))
  bin := bin

theorem strictStep_bounded (hf : PosDens f g lam) (hn : 0 < n) (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hb : κ*(112*C*√c) ≤ 1) {bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞}
    (hm : ∀ Q R, Measurable[regionField (Ico (gridTime f G Q.1) (gridTime f G R.1))] (bin Q R))
    (hω : ∀ Q R, Q.1 < R.1 → R.1 ≤ G → ∫⁻ w, bin Q R w ∂poissonSample uniformTime n ≤
      min 1 (ENNReal.ofReal (C/(√(n*lam)*√(gridLen G Q.1 R.1))))) :
    BoundedOn (strictStep f g lam c κ n G bin) (gridTime f G) G n
      fun Q R => min 1 (ENNReal.ofReal (C/(√(n*lam)*√(gridLen G Q.1 R.1)))) := by
  have hlam := hf.pos
  refine ⟨fun P Q R hR => ?_, hm, hω, fun P Q hP _ => ?_⟩
  · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hR
    exact ⟨h2, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)⟩
  · have h := mul_le_mul_of_nonneg_left (strict_total hf hn hG hC hc P Q hP) hκ
    rw [Finset.mul_sum] at h
    calc _ ≤ ∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
          (fun R => Q.1 < R.1 ∧ StrictPair f n G P Q R),
          ENNReal.ofReal (κ*((1/16:ℝ)^(strictLev g lam c n G P.1 R.1) *
            (C/(√(n*lam)*√(gridLen G Q.1 R.1))))) := by
          refine Finset.sum_le_sum fun R _ => ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (min_le_right _ _) _
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun R _ => by positivity).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (h.trans hb)
      _ = 1 := ENNReal.ofReal_one

theorem strict_chain (s : GridSeq B G m k) (h : Unmergeable f X B) (hn : 0 < n)
    (hG : 0 < G) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hκ : 0 ≤ κ)
    (bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞) (w : Batch) :
    ENNReal.ofReal
        (κ^(m-1)*(1/16:ℝ)^(∑ j ∈ Finset.range (m-1), strictLev g lam c n G (k j) (k (j+2)))) *
      ∏ j ∈ Finset.range m, bin (k j, gridCum X G (k j)) (k (j+1), gridCum X G (k (j+1))) w ≤
      chainTotal (strictStep f g lam c κ n G bin) G n w := by
  let p (i : ℕ) : ℕ × ℕ := (k i, gridCum X G (k i))
  have h1 := chain_le_total (c := strictStep f g lam c κ n G bin) (n := n) (p := p) (s.pos hG) s.le
    (by simp only [p]; rw [s.zero, gridCum_zero hX]) s.last (fun i hi => s.lt i hi)
    (gridCum_le X G _) ?_ w
  · refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    change _ = ∏ j ∈ Finset.range (m-1),
      ENNReal.ofReal (κ*(1/16:ℝ)^(strictLev g lam c n G (k j) (k (j+2))))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, s.lt (i+1) (by omega), ?_⟩
    · have := s.le_of_le hi le_rfl
      rw [s.last] at this
      exact Nat.lt_succ_iff.mpr this
    · exact Nat.lt_succ_iff.mpr (gridCum_le X G _)
    · exact strict_pair s h hn hG hi

/-- **C0.** One variable of logarithmic mean bounds the number of bins of every unmergeable fit, up to
three times the sum of the levels of its pairs of adjacent bins. -/
theorem strict_level_bound : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ G n : ℕ, 0 < G → 0 < n → G ≤ n^2 →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ A*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, Unmergeable f X B → ∀ m k, GridSeq B G m k →
        (m:ℝ) ≤ Z X + 3*(∑ j ∈ Finset.range (m-1), strictLev g lam c n G (k j) (k (j+2)) : ℕ) := by
  obtain ⟨C, hC, hatom⟩ := grid_atom
  obtain ⟨D, hD, henv⟩ := dens_envelope
  have he := exp_pos 1
  have hC0 : 0 < C := by linarith
  refine ⟨(1/(exp 1*(112*C)))^2, 5+log (4*D), by positivity, by
    have := log_nonneg (show 1 ≤ 4*D by linarith); positivity, ?_⟩
  intro f g lam hf G n hG hn hGn
  have := hf.prob
  set c := (1/(exp 1*(112*C)))^2
  have hc : 0 < c := by positivity
  have hsc : √c = 1/(exp 1*(112*C)) := sqrt_sq (by positivity)
  let bin (Q R : ℕ × ℕ) (w : Batch) : ℝ≥0∞ :=
    if Q.2 + countIn (Ico (gridTime f G Q.1) (gridTime f G R.1)) w = R.2 then 1 else 0
  have hbd := strictStep_bounded (κ := exp 1) (bin := bin) hf hn hG hC0.le hc he.le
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
    have h5 := h3.trans (chain_log_sq hD hn hGn)
    have h6 := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    linarith
  · filter_upwards [h4, hf.reg n] with X hX hR B hB m k s
    have h := strict_chain (g := g) (lam := lam) (c := c) s hB hn hG hR.mem he.le bin (times f X)
    set S := ∑ j ∈ Finset.range (m-1), strictLev g lam c n G (k j) (k (j+2))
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
