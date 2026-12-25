module

public import PilotFine.Slope

/-! # The number of bins of a pilot fit is at most Z plus three times the sum of its levels

`level_bound_dens` of `GridH1` for best fits to a pilot. The level is computed with φ in place of
|f'|. One variable Z serves all pilots whose slope is bounded by some member of a finite family of
functions φ. The size of the family enters through its logarithm, since the envelope bounds an
exponential moment. This is the union bound over profiles in step 3 of `grid-pilots.md`, 4.1. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open SharpRisk GridH1
variable {f g φ p : ℝ → ℝ} {lam c κ : ℝ} {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {k : ℕ → ℕ}

/-- One continuation step. The weights of the next bins add up to at most 12 C √c. -/
theorem step_loose (hφ : SqInt φ) (hlam : 0 < lam) (hn : 0 < n) (hG : 0 < G) {C c : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (P Q : ℕ × ℕ) (hPQ : P.1 < Q.1) :
    ∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
        (fun R => Q.1 < R.1 ∧ Loose φ n G P Q R),
      (1/16:ℝ)^(lev φ lam c n G P.1 R.1) *
        (C/(√(n*lam)*√(gridLen G Q.1 R.1))) ≤ 12*C*√c := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hs : 0 < √(n*lam) := by positivity
  unfold lev
  set lv := level φ (c*lam/(G^2*n)) (c*n*lam/G^2) G P.1
  rw [Finset.sum_filter, Finset.sum_product]
  have hsub : ∑ x ∈ Finset.range (G+1), ∑ t ∈ Finset.range (n+1),
      (if Q.1 < x ∧ Loose φ n G P Q (x,t) then
        (1/16:ℝ)^(lv x) * (C/(√(n*lam)*√(gridLen G Q.1 x))) else 0) ≤
      ∑ x ∈ Finset.Ioc Q.1 G, C/√(n*lam)*((1/16:ℝ)^(lv x) * (1/√(gridLen G Q.1 x) +
        4*n*(√(gridLen G Q.1 x)*√(gridLen G P.1 x * gridE φ G P.1 x)))) := by
    have e : Finset.Ioc Q.1 G = (Finset.range (G+1)).filter (Q.1 < ·) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]; omega
    rw [e, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split
    swap
    · next h => simp [h]
    next h =>
    simp only [h, true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hL : 0 < gridLen G Q.1 x := div_pos (sub_pos.mpr (by exact_mod_cast h)) hG'
    refine (mul_le_mul_of_nonneg_right (count_loose n (n+1) hPQ h)
      (by positivity)).trans (le_of_eq ?_)
    have hy : 0 < √(gridLen G Q.1 x) := by positivity
    have e2 : gridLen G Q.1 x = √(gridLen G Q.1 x)*√(gridLen G Q.1 x) :=
      (mul_self_sqrt hL.le).symm
    set y := √(gridLen G Q.1 x)
    rw [e2]
    field_simp
    ring
  refine hsub.trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (level_total hG (by positivity) (by positivity) hφ.sq
    (by positivity : (0:ℝ) ≤ 4*n) hPQ.le G) (by positivity)).trans (le_of_eq ?_)
  have e1 : √(c*n*lam/G^2) = √c*√(n*lam)/G := by
    rw [sqrt_div (by positivity), sqrt_sq hG'.le, mul_assoc, sqrt_mul hc.le]
  have e2 : √(c*lam/(G^2*n)) = √c*√(n*lam)/(G*n) := by
    rw [show c*lam/(G^2*n) = c*(n*lam)/(G*n)^2 by field_simp, sqrt_div (by positivity),
      sqrt_sq (by positivity), sqrt_mul hc.le]
  rw [e1, e2]
  field_simp
  ring

/-- Chains that satisfy the condition in φ, with weight κ 16^(-level). -/
def looseStep (φ : ℝ → ℝ) (lam c κ : ℝ) (n G : ℕ) (bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞) :
    ChainStep where
  next P Q := (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
    fun R => Q.1 < R.1 ∧ Loose φ n G P Q R
  weight P _ R := ENNReal.ofReal (κ*(1/16:ℝ)^(lev φ lam c n G P.1 R.1))
  bin := bin

theorem looseStep_bounded (hφ : SqInt φ) (hlam : 0 < lam) (hn : 0 < n) (hG : 0 < G) {C : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hκ : 0 ≤ κ) (hb : κ*(12*C*√c) ≤ 1)
    {bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞}
    (hm : ∀ Q R, Measurable[regionField (Ico (gridTime f G Q.1) (gridTime f G R.1))] (bin Q R))
    (hω : ∀ Q R, Q.1 < R.1 → R.1 ≤ G → ∫⁻ w, bin Q R w ∂poissonSample uniformTime n ≤
      min 1 (ENNReal.ofReal (C/(√(n*lam)*√(gridLen G Q.1 R.1))))) :
    BoundedOn (looseStep φ lam c κ n G bin) (gridTime f G) G n
      fun Q R => min 1 (ENNReal.ofReal (C/(√(n*lam)*√(gridLen G Q.1 R.1)))) := by
  refine ⟨fun P Q R hR => ?_, hm, hω, fun P Q hP _ => ?_⟩
  · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hR
    exact ⟨h2, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)⟩
  · have h := mul_le_mul_of_nonneg_left (step_loose hφ hlam hn hG hC hc P Q hP) hκ
    rw [Finset.mul_sum] at h
    calc _ ≤ ∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
          (fun R => Q.1 < R.1 ∧ Loose φ n G P Q R),
          ENNReal.ofReal (κ*((1/16:ℝ)^(lev φ lam c n G P.1 R.1) *
            (C/(√(n*lam)*√(gridLen G Q.1 R.1))))) := by
          refine Finset.sum_le_sum fun R _ => ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (min_le_right _ _) _
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun R _ => by positivity).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (h.trans hb)
      _ = 1 := ENNReal.ofReal_one

/-- The chain of a best fit to p is one term of the sum. -/
theorem pilot_chain (s : GridSeq B G m k) (h : GridFit p X G B) (hp : Continuous p)
    (hs : SlopeBound φ p) (hφ : SqInt φ) (hn : 0 < n) (hG : 0 < G)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hκ : 0 ≤ κ)
    (bin : ℕ × ℕ → ℕ × ℕ → Batch → ℝ≥0∞) (w : Batch) :
    ENNReal.ofReal
        (κ^(m-1)*(1/16:ℝ)^(∑ j ∈ Finset.range (m-1), lev φ lam c n G (k j) (k (j+2)))) *
      ∏ j ∈ Finset.range m, bin (k j, gridCum X G (k j)) (k (j+1), gridCum X G (k (j+1))) w ≤
      chainTotal (looseStep φ lam c κ n G bin) G n w := by
  let q (i : ℕ) : ℕ × ℕ := (k i, gridCum X G (k i))
  have h1 := chain_le_total (c := looseStep φ lam c κ n G bin) (n := n) (p := q) (s.pos hG) s.le
    (by simp only [q]; rw [s.zero, gridCum_zero hX]) s.last (fun i hi => s.lt i hi)
    (gridCum_le X G _) ?_ w
  · refine le_trans (le_of_eq ?_) h1
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    change _ = ∏ j ∈ Finset.range (m-1),
      ENNReal.ofReal (κ*(1/16:ℝ)^(lev φ lam c n G (k j) (k (j+2))))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, s.lt (i+1) (by omega), ?_⟩
    · have := s.le_of_le hi le_rfl
      rw [s.last] at this
      exact Nat.lt_succ_iff.mpr this
    · exact Nat.lt_succ_iff.mpr (gridCum_le X G _)
    · exact fit_loose s h hp hs hφ hn hG hi

/-- **The level bound for a finite family of slope bounds.** One variable of mean at most
A (1 + log n + log N) for all pilots whose slope is bounded by one of N functions. -/
theorem level_bound_pilot : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ G n : ℕ, 0 < G → 0 < n → G ≤ n → ∀ {ι : Type} (S : Finset ι) (ψ : ι → ℝ → ℝ),
    S.Nonempty → (∀ i ∈ S, SqInt (ψ i)) →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ A*(1+log n) + log S.card ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i ∈ S, ∀ p, Continuous p → SlopeBound (ψ i) p →
        ∀ B, GridFit p X G B → ∀ m k, GridSeq B G m k →
        (m:ℝ) ≤ Z X + 3*(∑ j ∈ Finset.range (m-1), lev (ψ i) lam c n G (k j) (k (j+2)) : ℕ) := by
  obtain ⟨C, hC, hatom⟩ := grid_atom
  obtain ⟨D, hD, henv⟩ := dens_envelope
  have he := exp_pos 1
  have hC0 : 0 < C := by linarith
  refine ⟨(1/(exp 1*(12*C)))^2, 5+log (4*D), by positivity, by
    have := log_nonneg (show 1 ≤ 4*D by linarith); positivity, ?_⟩
  intro f g lam hf G n hG hn hGn ι S ψ hSne hψ
  have := hf.prob
  set c := (1/(exp 1*(12*C)))^2
  have hc : 0 < c := by positivity
  have hsc : √c = 1/(exp 1*(12*C)) := sqrt_sq (by positivity)
  let bin (Q R : ℕ × ℕ) (w : Batch) : ℝ≥0∞ :=
    if Q.2 + countIn (Ico (gridTime f G Q.1) (gridTime f G R.1)) w = R.2 then 1 else 0
  have hbd (i) (hi : i ∈ S) := looseStep_bounded (κ := exp 1) (f := f) (bin := bin) (hψ i hi)
    hf.pos hn hG hC0.le hc he.le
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
  let F (w : Batch) : ℝ≥0∞ := ∑ i ∈ S, chainTotal (looseStep (ψ i) lam c (exp 1) n G bin) G n w
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun i hi => chainTotal_meas ht (hbd i hi)
  have hS1 : 1 ≤ S.card := hSne.card_pos
  have hS1' : (1:ℝ) ≤ S.card := by exact_mod_cast hS1
  have hpos : 1 ≤ (G+1)*(n+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨Z, h1, h2, h3, h4⟩ := henv n hn F ((S.card:ℝ)*((G+1)*(n+1) : ℕ)) hFm
    (one_le_mul_of_one_le_of_one_le hS1' (by exact_mod_cast hpos))
    (by
      unfold F
      rw [lintegral_finsetSum _ fun i hi => chainTotal_meas ht (hbd i hi)]
      refine (Finset.sum_le_sum fun i hi =>
        chainTotal_mean_le ht (hbd i hi) fun _ _ _ => min_le_left _ _).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]) hf.toDens
  refine ⟨fun X => Z X + 1, h1.add (integrable_const _), fun X => by have := h2 X; positivity,
    ?_, ?_⟩
  · rw [integral_add h1 (integrable_const _), integral_const, probReal_univ, one_smul]
    have h5 := chain_log hD hn hGn
    have h6 := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hp' : (0:ℝ) < ((G+1)*(n+1) : ℕ) := by exact_mod_cast hpos
    have h7 : log (D*√n*((S.card:ℝ)*((G+1)*(n+1) : ℕ))) =
        log S.card + log (D*√n*((G+1)*(n+1) : ℕ)) := by
      rw [← log_mul (by positivity) (by positivity)]; ring_nf
    rw [h7] at h3
    linarith
  · filter_upwards [h4, hf.reg n] with X hX hR i hi p hp hs B hB m k s
    have h := pilot_chain (lam := lam) (c := c) s hB hp hs (hψ i hi) hn hG hR.mem he.le bin
      (times f X)
    set T := ∑ j ∈ Finset.range (m-1), lev (ψ i) lam c n G (k j) (k (j+2))
    rw [Finset.prod_eq_one fun j hj => ite_eq_left
      (gridTime_count hf X G (s.lt j (Finset.mem_range.mp hj)).le), mul_one] at h
    have h := h.trans (Finset.single_le_sum
      (f := fun i => chainTotal (looseStep (ψ i) lam c (exp 1) n G bin) G n (times f X))
      (fun _ _ => zero_le) hi)
    have hpos : 0 < exp 1^(m-1)*(1/16:ℝ)^T := by positivity
    rw [← exp_log hpos] at h
    have h5 := hX _ h
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp, one_div, log_inv,
      mul_one] at h5
    have h6 : (m:ℝ) ≤ ((m-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : m ≤ m-1+1)
    have h7 := mul_le_mul_of_nonneg_left log_sixteen (Nat.cast_nonneg (α := ℝ) T)
    linarith

end OracleCount.PilotFine
