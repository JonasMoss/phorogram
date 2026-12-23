module

public import GridH1.LevelBound
public import GridH1.ZeroLevel

/-! # The number of bins and the levels, for a density with zeros

`level_bound_dens` without a lower bound for f. If F is strictly increasing on [0,1], the number of
bins of every minimizer is at most Z plus three times the sum of its levels, with E Z at most
A (1 + log n). The level is the one of `ZeroLevel`, for any K with 16^K ≥ 32 (G+1)(n+1). -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {c κ : ℝ} {n G K m : ℕ} {X : Fin n → ℝ} {B : Bins} {k : ℕ → ℕ}

/-- No count between two grid points has probability above C/√(n mass). -/
theorem mass_atom : ∃ C : ℝ, 1 ≤ C ∧ ∀ {f g : ℝ → ℝ}, Dens f g → ∀ n G a b : ℕ, 0 < n → 0 < G →
    a < b → b ≤ G → gridTime f G a < gridTime f G b → ∀ k : ℕ,
    (poissonSample uniformTime n) {w | countIn (Ico (gridTime f G a) (gridTime f G b)) w = k} ≤
      ENNReal.ofReal (massAtom f C n G a b) := by
  obtain ⟨C, hC, h⟩ := poisson_atom_sup
  refine ⟨C, hC, fun {f g} hf n G a b hn hG hab hb hlt k => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set d := gridTime f G b - gridTime f G a with hd
  have hd0 : 0 < d := sub_pos.mpr hlt
  have e : {w | countIn (Ico (gridTime f G a) (gridTime f G b)) w = k} =
      countIn (Ico (gridTime f G a) (gridTime f G b)) ⁻¹' {k} := rfl
  rw [massAtom, ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min prob_le_one ?_
  have hm : uniformTime (Ico (gridTime f G a) (gridTime f G b)) = ENNReal.ofReal d := by
    unfold uniformTime
    rw [measure_congr Ico_ae_eq_Ioc, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc (gridTime_mem hf hG (hab.le.trans hb)).1
        (gridTime_mem hf hG hb).2), Real.volume_Ioc]
  rw [e, ← Measure.map_apply (measurable_countIn measurableSet_Ico) (measurableSet_singleton k),
    countIn_law uniformTime n measurableSet_Ico, hm]
  set r : ℝ≥0 := (n:ℝ≥0)*(ENNReal.ofReal d).toNNReal
  have hr : (r:ℝ) = n*d := by
    unfold r
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    congr 1
    exact Real.coe_toNNReal _ hd0.le
  have hr0 : 0 < r := by rw [← NNReal.coe_pos, hr]; positivity
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (h r hr0 k).trans ?_
  rw [hr]

theorem massAtom_nonneg {C : ℝ} (hC : 0 ≤ C) (a b : ℕ) : 0 ≤ massAtom f C n G a b :=
  le_min zero_le_one (by positivity)

/-- **One continuation step**, with the level of `ZeroLevel`. -/
theorem loc_step (hD : Dens f g) (hn : 0 < n) (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (K : ℕ) (P Q : ℕ × ℕ) (hPQ : P.1 < Q.1) :
    ∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
        (fun R => Q.1 < R.1 ∧ Mergeable f n G P Q R),
      (1/16:ℝ)^(locLev f g c n G K P.1 R.1)*massAtom f C n G Q.1 R.1 ≤
      8*(C*√c) + (1/16)^K*(G*(n+1)) := by
  refine le_trans ?_ (loc_total hD hn hG hC hc hPQ.le K)
  rw [Finset.sum_filter, Finset.sum_product]
  have e : Finset.Ioc Q.1 G = (Finset.range (G+1)).filter (Q.1 < ·) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]; omega
  rw [e, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  swap
  · next h => simp [h]
  next h =>
  simp only [h, true_and]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_min ?_
    (count_next hD hG n (n+1) hPQ h)) (massAtom_nonneg hC _ _)) (by positivity)
  have := Finset.card_filter_le (Finset.range (n+1)) fun t => Mergeable f n G P Q (x,t)
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- Chains that satisfy the merging condition, with weight κ 16^(-level). -/
def locStep (f g : ℝ → ℝ) (c κ : ℝ) (n G K : ℕ) : ChainStep where
  next P Q := (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
    fun R => Q.1 < R.1 ∧ Mergeable f n G P Q R
  weight P _ R := ENNReal.ofReal (κ*(1/16:ℝ)^(locLev f g c n G K P.1 R.1))
  bin Q R w := if Q.2 + countIn (Ico (gridTime f G Q.1) (gridTime f G R.1)) w = R.2 then 1 else 0

theorem gridTime_lt (hF : StrictMonoOn (prim f) (Icc 0 1)) (hG : 0 < G) {a b : ℕ} (hab : a < b)
    (hb : b ≤ G) : gridTime f G a < gridTime f G b := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 (x : ℕ) (hx : x ≤ G) : (x:ℝ)/G ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hG').mpr (by exact_mod_cast hx)⟩
  exact hF (h1 a (hab.le.trans hb)) (h1 b hb) (div_lt_div_of_pos_right (by exact_mod_cast hab) hG')

theorem locStep_bounded (hD : Dens f g) (hn : 0 < n)
    (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hκ : 0 ≤ κ)
    (hb : κ*(8*(C*√c) + (1/16)^K*(G*(n+1))) ≤ 1)
    (hat : ∀ a b : ℕ, a < b → b ≤ G → ∀ k : ℕ, (poissonSample uniformTime n)
      {w | countIn (Ico (gridTime f G a) (gridTime f G b)) w = k} ≤
        ENNReal.ofReal (massAtom f C n G a b)) :
    BoundedOn (locStep f g c κ n G K) (gridTime f G) G n
      fun Q R => ENNReal.ofReal (massAtom f C n G Q.1 R.1) := by
  refine ⟨fun P Q R hR => ?_, fun Q R => ?_, fun Q R h1 h2 => ?_, fun P Q hP _ => ?_⟩
  · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hR
    exact ⟨h2, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)⟩
  · have h := region_count (measurableSet_Ico (a := gridTime f G Q.1) (b := gridTime f G R.1))
      (measurableSet_Ico (a := gridTime f G Q.1) (b := gridTime f G R.1)) Subset.rfl
    refine Measurable.ite ?_ measurable_const measurable_const
    exact h (MeasurableSet.of_discrete (s := {i : ℕ | Q.2+i = R.2}))
  · refine le_trans ?_ (hat Q.1 R.1 h1 h2 (R.2-Q.2))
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
    · exact zero_le
  · have h := mul_le_mul_of_nonneg_left (loc_step hD hn hG hC hc K P Q hP) hκ
    rw [Finset.mul_sum] at h
    calc _ = ∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
          (fun R => Q.1 < R.1 ∧ Mergeable f n G P Q R), ENNReal.ofReal
            (κ*((1/16:ℝ)^(locLev f g c n G K P.1 R.1)*massAtom f C n G Q.1 R.1)) := by
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]; rfl
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun R _ =>
          mul_nonneg hκ (mul_nonneg (by positivity) (massAtom_nonneg hC _ _))).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (h.trans hb)
      _ = 1 := ENNReal.ofReal_one

/-- Counts between two grid points, in space and in probability time. -/
theorem gridTime_count_on (hF : StrictMonoOn (prim f) (Icc 0 1)) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hG : 0 < G) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ G) :
    gridCum X G a + countIn (Ico (gridTime f G a) (gridTime f G b)) (times f X) =
      gridCum X G b := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hI (x : ℕ) (hx : x ≤ G) : (x:ℝ)/G ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hG').mpr (by exact_mod_cast hx)⟩
  have hc : countIn (Ico (gridTime f G a) (gridTime f G b)) (times f X) =
      (Finset.univ.filter fun i => (a:ℝ)/G ≤ X i ∧ X i < (b:ℝ)/G).card := by
    rw [Finset.card_filter, countIn_times]
    have e (i) : prim f (X i) ∈ Ico (gridTime f G a) (gridTime f G b) ↔
        (a:ℝ)/G ≤ X i ∧ X i < (b:ℝ)/G :=
      and_congr (hF.le_iff_le (hI a (hab.trans hb)) (Ioo_subset_Icc_self (hX i)))
        (hF.lt_iff_lt (Ioo_subset_Icc_self (hX i)) (hI b hb))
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

/-- The chain of a minimizer is one term of the sum. -/
theorem loc_chain (s : GridSeq B G m k) (h : GridFit f X G B) (hD : Dens f g)
    (hF : StrictMonoOn (prim f) (Icc 0 1)) (hn : 0 < n) (hG : 0 < G)
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hκ : 0 ≤ κ) :
    ENNReal.ofReal
        (κ^(m-1)*(1/16:ℝ)^(∑ j ∈ Finset.range (m-1), locLev f g c n G K (k j) (k (j+2)))) ≤
      chainTotal (locStep f g c κ n G K) G n (times f X) := by
  let p (i : ℕ) : ℕ × ℕ := (k i, gridCum X G (k i))
  have h1 := chain_le_total (c := locStep f g c κ n G K) (n := n) (p := p) (s.pos hG) s.le
    (by simp only [p]; rw [s.zero, gridCum_zero hX]) s.last (fun i hi => s.lt i hi)
    (gridCum_le X G _) ?_ (times f X)
  · refine le_trans (le_of_eq ?_) h1
    have hbin : ∏ j ∈ Finset.range m, (locStep f g c κ n G K).bin (p j) (p (j+1)) (times f X) =
        1 := Finset.prod_eq_one fun j hj => ite_eq_left
      (gridTime_count_on hF hX hG (s.lt j (Finset.mem_range.mp hj)).le (by
        have := s.le_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) le_rfl
        rwa [s.last] at this))
    rw [hbin, mul_one]
    rw [← Finset.prod_pow_eq_pow_sum]
    change _ = ∏ j ∈ Finset.range (m-1),
      ENNReal.ofReal (κ*(1/16:ℝ)^(locLev f g c n G K (k j) (k (j+2))))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_range]
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, s.lt (i+1) (by omega), ?_⟩
    · have := s.le_of_le hi le_rfl
      rw [s.last] at this
      exact Nat.lt_succ_iff.mpr this
    · exact Nat.lt_succ_iff.mpr (gridCum_le X G _)
    · exact fit_mergeable s h hD.cont hn hG hi

/-- **Number of bins and levels, without a lower bound for f.** -/
theorem level_bound_zero : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {f g : ℝ → ℝ}, Dens f g →
    StrictMonoOn (prim f) (Icc 0 1) → ∀ G n K : ℕ, 0 < G → 0 < n → G ≤ n →
    32*((G:ℝ)*(n+1)) ≤ 16^K →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw (densLaw f) n ≤ A*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, GridFit f X G B → ∀ m k, GridSeq B G m k →
        (m:ℝ) ≤ Z X +
          3*(∑ j ∈ Finset.range (m-1), locLev f g c n G K (k j) (k (j+2)) : ℕ) := by
  obtain ⟨C, hC, hatom⟩ := mass_atom
  obtain ⟨D, hD, henv⟩ := dens_envelope
  have he := exp_pos 1
  have he3 : exp 1 ≤ 3 := by linarith [exp_one_lt_d9]
  have hC0 : 0 < C := by linarith
  refine ⟨(1/(6*(8*C)))^2, 5+log (4*D), by positivity, by
    have := log_nonneg (show 1 ≤ 4*D by linarith); positivity, ?_⟩
  intro f g hf hF G n K hG hn hGn hK
  have := hf.prob
  set c := (1/(6*(8*C)))^2
  have hc : 0 < c := by positivity
  have hsc : √c = 1/(6*(8*C)) := sqrt_sq (by positivity)
  have hKs : (1/16:ℝ)^K*(G*(n+1)) ≤ 1/32 := by
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hbd := locStep_bounded (κ := exp 1) (K := K) hf hn hG hC0.le hc he.le (by
    rw [hsc, show 8*(C*(1/(6*(8*C)))) = 1/6 by field_simp]
    nlinarith) (fun a b hab hb k => hatom hf n G a b hn hG hab hb (gridTime_lt hF hG hab hb) k)
  have ht := gridTime_mono hf G
  have hω (Q : ℕ × ℕ) : ENNReal.ofReal (massAtom f C n G (0,0).1 Q.1) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  obtain ⟨Z, h1, h2, h3, h4⟩ := henv n hn _ ((G+1)*(n+1) : ℕ) (chainTotal_meas ht hbd)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
    ((chainTotal_mean_le ht hbd fun Q _ _ => hω Q).trans
      (by rw [ENNReal.ofReal_natCast])) hf
  refine ⟨fun X => Z X + 1, h1.add (integrable_const _), fun X => by have := h2 X; positivity,
    ?_, ?_⟩
  · rw [integral_add h1 (integrable_const _), integral_const, probReal_univ, one_smul]
    have h5 := h3.trans (chain_log hD hn hGn)
    have h6 := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    linarith
  · filter_upwards [h4, hf.reg n] with X hX hR B hB m k s
    have h := loc_chain (c := c) (K := K) s hB hf hF hn hG hR.mem he.le
    set S := ∑ j ∈ Finset.range (m-1), locLev f g c n G K (k j) (k (j+2))
    have hpos : 0 < exp 1^(m-1)*(1/16:ℝ)^S := by positivity
    rw [← exp_log hpos] at h
    have h5 := hX _ h
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp, one_div, log_inv,
      mul_one] at h5
    have h6 : (m:ℝ) ≤ ((m-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : m ≤ m-1+1)
    have h7 := mul_le_mul_of_nonneg_left log_sixteen (Nat.cast_nonneg (α := ℝ) S)
    linarith

end OracleCount.GridH1
