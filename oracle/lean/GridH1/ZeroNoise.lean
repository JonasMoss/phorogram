module

public import GridH1.Energy
public import GridH1.StepTotal
public import SharpCount.UpsLimitLoss

/-! # The number of observations between two grid points

With probability at least 1-1/n, the error of the number N of observations between any two points of
the grid satisfies |N-np|² ≤ 36 L (np+L), where L = 1+log n. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {n G : ℕ}

theorem sum_tail {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y : ℝ → ℝ} {p x : ℝ}
    (hY : Measurable Y) (h1 : ∀ x, |Y x| ≤ 1) (h0 : (∫ x, Y x ∂μ) = 0)
    (hv : (∫ x, Y x ^ 2 ∂μ) ≤ p) (hp : 0 ≤ p) (hx : 0 < x) (n : ℕ) :
    (iidLaw μ n).real {X | 9*x*(n*p+x) < (∑ i, Y (X i))^2} ≤ 2*exp (-(2*x)) := by
  have hq : 0 < n*p+x := by positivity
  set s := √(x/(n*p+x))
  have hs2 : s^2 = x/(n*p+x) := sq_sqrt (by positivity)
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := sqrt_le_one.mpr ((div_le_one hq).mpr (by
    linarith [show 0 ≤ (n:ℝ)*p by positivity]))
  obtain ⟨i1, m1⟩ := SharpCount.sum_exp hY h1 h0 hv (s := s) (by rwa [abs_of_pos hs0]) n
  obtain ⟨i2, m2⟩ := SharpCount.sum_exp hY h1 h0 hv (s := -s) (by rwa [abs_neg, abs_of_pos hs0]) n
  have hexp : exp (n*(s^2*p)) ≤ exp x := by
    refine exp_le_exp.mpr ?_
    rw [hs2, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hq]
    nlinarith
  rw [neg_sq] at m2
  have hsub : {X : Fin n → ℝ | 9*x*(n*p+x) < (∑ i, Y (X i))^2} ⊆
      {X | exp (3*x) ≤ exp (s * ∑ i, Y (X i)) + exp (-s * ∑ i, Y (X i))} := by
    intro X hX
    simp only [mem_ofPred_eq] at hX ⊢
    set S := ∑ i, Y (X i)
    have k1 : 3*x ≤ s*|S| := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow s, hs2, sq_abs, div_mul_eq_mul_div, le_div_iff₀ hq]
      nlinarith
    refine (exp_le_exp.mpr k1).trans ?_
    rcases abs_cases S with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (exp_pos _).le
    · rw [mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw μ n)
    (ae_of_all _ fun X => add_nonneg (exp_pos _).le (exp_pos _).le) (i1.add i2) (exp (3*x))
  rw [integral_add i1 i2] at hm
  have h3 := measureReal_mono (μ := iidLaw μ n) hsub
  have h4 : exp (3*x)*(iidLaw μ n).real {X | 9*x*(n*p+x) < (∑ i, Y (X i))^2} ≤ 2*exp x := by
    have := mul_le_mul_of_nonneg_left h3 (exp_pos (3*x)).le
    linarith [m1.trans hexp, m2.trans hexp]
  rw [mul_comm, ← le_div_iff₀ (exp_pos _)] at h4
  refine h4.trans (le_of_eq ?_)
  rw [mul_div_assoc, ← exp_sub]; ring_nf

theorem mass_tail (hD : Dens f g) (hn : 0 < n) {l r x : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) (hx : 0 < x) : (iidLaw (densLaw f) n).real
      {X | 9*x*(n*(prim f r - prim f l)+x) < (n*massErr f X l r)^2} ≤ 2*exp (-(2*x)) := by
  have := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let p := prim f r - prim f l
  have hp : 0 ≤ p := sub_nonneg.mpr (hD.mono hlr)
  let I := (Ico l r).indicator (fun _ : ℝ => (1:ℝ))
  have hIi : Integrable I (densLaw f) := (integrable_const 1).indicator measurableSet_Ico
  have hIp : (∫ x, I x ∂densLaw f) = p := by
    unfold I
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico]
    have h1 : (Ico l r ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc l r := by
      filter_upwards [Measure.ae_ne volume l, Measure.ae_ne volume r] with x hx hx'
      refine ⟨fun h => ⟨h.1.1.lt_of_ne hx.symm, h.1.2.le⟩, fun h => ?_⟩
      exact ⟨⟨h.1.le, h.2.lt_of_ne hx'⟩, hl.trans_lt h.1, h.2.trans hr⟩
    rw [Measure.restrict_congr_set h1, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hD.nonneg) hD.cont.aestronglyMeasurable,
      ← intervalIntegral.integral_of_le hlr, ← prim_sub hD.cont]
  have hp1 : p ≤ 1 := by
    have h1 := hD.mono hl
    have h2 := (hD.mono hr).trans_eq hD.prim_one
    rw [prim_zero] at h1
    simp only [p]; linarith
  let Y := fun x => I x - p
  have hYm : Measurable Y := (measurable_const.indicator measurableSet_Ico).sub_const p
  have hI01 (x) : I x = 0 ∨ I x = 1 := by
    unfold I; by_cases h : x ∈ Ico l r <;> simp [h]
  have hY1 (x) : |Y x| ≤ 1 := by
    rw [abs_le]
    rcases hI01 x with h | h <;> simp only [Y, h] <;> constructor <;> linarith
  have hY0 : (∫ x, Y x ∂densLaw f) = 0 := by
    unfold Y; rw [integral_sub hIi (integrable_const _), hIp]; simp
  have hvar : (∫ x, Y x ^ 2 ∂densLaw f) ≤ p := by
    have h1 (x) : Y x ^ 2 = (1-2*p)*I x + p^2 := by
      rcases hI01 x with h | h <;> simp only [Y, h] <;> ring
    simp_rw [h1]
    rw [integral_add (hIi.const_mul _) (integrable_const _), integral_const_mul, hIp]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg p]
  have hsum (X : Fin n → ℝ) : n*massErr f X l r = ∑ i, Y (X i) := by
    unfold massErr sampleMass Y I
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, mul_div_cancel₀ _ hn'.ne']
    simp only [indicator_apply, mem_Ico]; rfl
  simp_rw [hsum]
  exact sum_tail hYm hY1 hY0 hvar hp hx n

/-- Every number of observations between two grid points is close to its mean. -/
def Calm (f : ℝ → ℝ) (G : ℕ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  ∀ a b, a ≤ b → b ≤ G → (n*massErr f X ((a:ℝ)/G) ((b:ℝ)/G))^2 ≤
    36*(1+log n)*(n*(gridTime f G b - gridTime f G a) + (1+log n))

theorem calm_event (hD : Dens f g) (hG : 0 < G) (hGn : G ≤ n) :
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧ (iidLaw (densLaw f) n).real E ≤ 1/n ∧
      ∀ X ∉ E, Calm f G X := by
  have := hD.prob
  have hn : 0 < n := hG.trans_le hGn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hlog : 0 ≤ log n := log_natCast_nonneg n
  set L := 1+log n with hL
  have hL0 : 0 < L := by linarith
  let I := ((Finset.range (G+1)) ×ˢ (Finset.range (G+1))).filter fun e => e.1 ≤ e.2
  let bad (e : ℕ × ℕ) : Set (Fin n → ℝ) := {X | 9*(2*L)*(n*(prim f ((e.2:ℝ)/G) -
    prim f ((e.1:ℝ)/G))+2*L) < (n*massErr f X ((e.1:ℝ)/G) ((e.2:ℝ)/G))^2}
  refine ⟨⋃ e ∈ I, bad e, ?_, ?_, fun X hX a b hab hb => ?_⟩
  · exact Finset.measurableSet_biUnion _ fun e _ => measurableSet_lt measurable_const
      (((measurable_massErr f n _ _).const_mul _).pow_const 2)
  · have hone (e) (he : e ∈ I) : (iidLaw (densLaw f) n).real (bad e) ≤ 2*exp (-(2*(2*L))) := by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      have h3 := Finset.mem_range.mp (Finset.mem_product.mp h1).2
      exact mass_tail hD hn (by positivity) (grid_le G h2)
        ((div_le_one hG').mpr (by exact_mod_cast Nat.lt_succ_iff.mp h3)) (by positivity)
    have hexp : exp (-(2*(2*L))) ≤ 1/8*(1/(n:ℝ)^4) := by
      have h1 : -(2*(2*L)) = -4 + -(4*log n) := by rw [hL]; ring
      have h2 : exp (4*log n) = (n:ℝ)^4 := by
        rw [show 4*log n = log ((n:ℝ)^4) by rw [log_pow]; norm_num, exp_log (by positivity)]
      rw [h1, exp_add, exp_neg (4*log n), h2, ← one_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have h3 : exp 4 = (exp 1)^4 := by rw [← exp_natCast_mul]; norm_num
      have h4 : (2:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      rw [h3]
      calc (8:ℝ) ≤ 2^4 := by norm_num
        _ ≤ _ := by gcongr
    have hcard : (I.card:ℝ) ≤ 4*(n:ℝ)^2 := by
      have h1 : I.card ≤ (G+1)*(G+1) := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_product, Finset.card_range]
      have h2 : ((G+1:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (by omega : G+1 ≤ 2*n)
      calc (I.card:ℝ) ≤ ((G+1:ℕ):ℝ)*((G+1:ℕ):ℝ) := by exact_mod_cast h1
        _ ≤ (2*n)*(2*n) := by gcongr
        _ = _ := by ring
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ 4*(n:ℝ)^2*(2*(1/8*(1/(n:ℝ)^4))) := by gcongr
      _ = 1/(n:ℝ)^2 := by field_simp; norm_num
      _ ≤ 1/n := one_div_le_one_div_of_le (by linarith) (le_self_pow₀ hn' (by norm_num))
  · have h1 : X ∉ bad (a,b) := fun h => hX (mem_iUnion₂.mpr ⟨(a,b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
        hab⟩, h⟩)
    have h2 : (n*massErr f X ((a:ℝ)/G) ((b:ℝ)/G))^2 ≤
        9*(2*L)*(n*(gridTime f G b - gridTime f G a)+2*L) := not_lt.mp h1
    have h3 : 0 ≤ (n:ℝ)*(gridTime f G b - gridTime f G a) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (gridTime_mono hD G hab))
    refine h2.trans ?_
    nlinarith [mul_nonneg hL0.le h3]

end OracleCount.GridH1
