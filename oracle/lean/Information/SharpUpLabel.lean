module

public import Information.SharpUpMax
public import SharpRisk.Average
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-! # The choice of labels

A block at x gets about exp(L W(x)/∫W) candidates, where W is the weight of the noise gain. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk GeneralPilot

/-- Step functions are dense, with values locally constant almost everywhere. -/
theorem exists_step {W : ℝ → ℝ} (hW : Integrable W unitVol) (h0 : ∀ x, 0 ≤ W x) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (∃ B, ∀ x, 0 ≤ ψ x ∧ ψ x ≤ B) ∧
      (∀ᵐ x ∂unitVol, ∀ᶠ y in 𝓝 x, ψ y = ψ x) ∧ ∫ x, |ψ x - W x| ∂unitVol ≤ ρ := by
  obtain ⟨h,hh,hi⟩ := hW.exists_boundedContinuous_integral_sub_le (half_pos hρ)
  let φ (x : ℝ) : ℝ := max (h x) 0
  have hφ : Continuous φ := h.continuous.max continuous_const
  have hφB (x) : φ x ≤ ‖h‖ :=
    max_le ((le_abs_self _).trans (h.norm_coe_le_norm x)) (norm_nonneg _)
  have hφ0 (x) : 0 ≤ φ x := le_max_right _ _
  let ψ (Q : ℕ) (x : ℝ) : ℝ := φ ((⌊(Q:ℝ)*x⌋₊:ℝ)/Q)
  have hψm (Q) : Measurable (ψ Q) := step_measurable (fun J => φ ((J:ℝ)/Q)) Q
  have hφi : Integrable φ unitVol := (integrable_const ‖h‖).mono' hφ.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hφ0 x)]; exact hφB x)
  have hψi (Q) : Integrable (ψ Q) unitVol :=
    (integrable_const ‖h‖).mono' (hψm Q).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hφ0 _)]; exact hφB _)
  have hmem : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hlim : Tendsto (fun Q => ∫ x, |ψ Q x - φ x| ∂unitVol) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := unitVol)
      (F := fun Q x => |ψ Q x - φ x|) (f := fun _ => 0) (fun _ => ‖h‖ + ‖h‖)
      (fun Q => ((hψi Q).sub hφi).abs.aestronglyMeasurable) (integrable_const _)
      (fun Q => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
        constructor <;> linarith [hφ0 x, hφB x, hφ0 ((⌊(Q:ℝ)*x⌋₊:ℝ)/Q), hφB ((⌊(Q:ℝ)*x⌋₊:ℝ)/Q)])
      (by
        filter_upwards [hmem] with x hx
        have h1 := (tendsto_nat_floor_mul_div_atTop hx.1.le).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
        have h2 := (((hφ.tendsto x).comp h1).sub_const (φ x)).abs
        rw [sub_self, abs_zero] at h2
        refine h2.congr fun Q => ?_
        simp only [Function.comp, ψ, mul_comm x])
    simpa using this
  obtain ⟨Q,hQ,hQ0⟩ := ((hlim.eventually_lt_const (half_pos hρ)).and (eventually_gt_atTop 0)).exists
  refine ⟨ψ Q, hψm Q, ⟨‖h‖,fun x => ⟨hφ0 _,hφB _⟩⟩, ?_, ?_⟩
  · have hc : (range fun k : ℕ => (k:ℝ)/Q).Countable := countable_range _
    have h1 : ∀ᵐ x ∂unitVol, x ∉ range fun k : ℕ => (k:ℝ)/Q :=
      ae_restrict_of_ae (hc.ae_notMem volume)
    have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ0
    filter_upwards [h1, hmem] with x hx hx1
    let k := ⌊(Q:ℝ)*x⌋₊
    have k1 : (k:ℝ) < Q*x := lt_of_le_of_ne (Nat.floor_le (by have := hx1.1; positivity)) fun e =>
      hx ⟨k, by change (k:ℝ)/Q = x; rw [e]; field_simp⟩
    have k2 : (Q:ℝ)*x < k+1 := Nat.lt_floor_add_one _
    have hct : ContinuousAt (fun y : ℝ => (Q:ℝ)*y) x := by fun_prop
    filter_upwards [hct.eventually_const_lt k1, hct.eventually_lt_const k2] with y y1 y2
    have : ⌊(Q:ℝ)*y⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans y1.le)).mpr ⟨y1.le,y2⟩
    simp only [ψ, this]; rfl
  · have h1 : ∫ x, |φ x - W x| ∂unitVol ≤ ρ/2 := by
      refine le_trans (integral_mono (hφi.sub hW).abs (hW.sub hi).norm fun x => ?_) hh
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      rw [abs_sub_comm (W x)]
      have := abs_max_sub_max_le_abs (h x) (W x) 0
      rwa [max_eq_left (h0 x)] at this
    refine (integral_mono ((hψi Q).sub hW).abs (((hψi Q).sub hφi).abs.add (hφi.sub hW).abs)
      fun x => abs_sub_le _ (φ x) _).trans ?_
    rw [integral_add' ((hψi Q).sub hφi).abs (hφi.sub hW).abs]
    exact (add_le_add hQ.le h1).trans_eq (add_halves ρ)

theorem choose_labels {W : ℝ → ℝ} (hW : Integrable W unitVol) (h0 : ∀ x, 0 ≤ W x)
    (hI : 0 < ∫ x, W x ∂unitVol) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ L : ℝ, 0 < L ∧ ∃ lab : ℝ → ℕ, Measurable lab ∧ (∃ B, ∀ x, lab x ≤ B) ∧
      (∀ᵐ x ∂unitVol, ∀ᶠ y in 𝓝 x, lab y = lab x) ∧
      ∫ x, Real.log ((lab x:ℝ)+1) ∂unitVol ≤ L ∧
      (1-ε)^4*√(4/3*(∫ x, W x ∂unitVol)*L) ≤
        ∫ x, (1-ε)*(√(2/3)*emax (lab x)) * √(W x) ∂unitVol := by
  let I := ∫ x, W x ∂unitVol
  change 0 < I at hI
  let κ := ε/2
  have hκ : 0 < κ := half_pos hε
  obtain ⟨C,hC,hmax⟩ := emax_ge hε hε1
  obtain ⟨ψ,hψm,⟨B,hB⟩,hψl,hψd⟩ := exists_step hW h0 (show 0 < κ^2*I by positivity)
  have hψi : Integrable ψ unitVol := (integrable_const B).mono' hψm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hB x).1]; exact (hB x).2)
  let P := ∫ x, ψ x ∂unitVol
  have hd : |P - I| ≤ κ^2*I := by
    simp only [P, I]
    rw [← integral_sub hψi hW]
    exact (abs_integral_le_integral_abs).trans hψd
  have hκ2 : κ^2 < 1 := by simp only [κ]; nlinarith
  have hP : 0 < P := by have := (abs_le.mp hd).1; nlinarith
  have hP2 : P ≤ (1+κ)^2*I := by have := (abs_le.mp hd).2; nlinarith
  have hWm : AEStronglyMeasurable (fun x => √(W x)) unitVol :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hW.1
  have hsW : Integrable (fun x => √(W x)) unitVol :=
    ((integrable_const 1).add hW).mono' hWm (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      simp only [Pi.add_apply]
      nlinarith [Real.sq_sqrt (h0 x), sq_nonneg (√(W x) - 1), Real.sqrt_nonneg (W x)])
  let S := ∫ x, √(W x) ∂unitVol
  have hS : 0 ≤ S := integral_nonneg fun _ => Real.sqrt_nonneg _
  -- the overlap of the step function and the weight
  have hcrossi : Integrable (fun x => √(ψ x)*√(W x)) unitVol :=
    (hψi.add hW).mono' ((Real.continuous_sqrt.measurable.comp hψm).aestronglyMeasurable.mul hWm)
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        simp only [Pi.add_apply]
        nlinarith [Real.sq_sqrt (h0 x), Real.sq_sqrt (hB x).1, sq_nonneg (√(ψ x)-√(W x)),
          h0 x, (hB x).1])
  have hcross : (1-κ)*I ≤ ∫ x, √(ψ x)*√(W x) ∂unitVol := by
    have hdi := (hψi.sub hW).abs
    have h1 := integral_mono (((hW.sub (hW.const_mul (κ/2))).sub (hdi.const_mul (1/(2*κ))))) hcrossi
      (fun x => by
        simp only [Pi.sub_apply]
        have a1 := h0 x
        have a2 := (hB x).1
        have b1 := Real.sq_sqrt a1
        have b2 := Real.sqrt_nonneg (W x)
        have b3 := Real.sqrt_nonneg |ψ x - W x|
        have b4 := Real.sq_sqrt (abs_nonneg (ψ x - W x))
        have h2 : √(W x) ≤ √(ψ x) + √|ψ x - W x| := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [Real.sq_sqrt a2, neg_abs_le (ψ x - W x), mul_nonneg (Real.sqrt_nonneg (ψ x)) b3]
        have h3 : √(W x)*√|ψ x - W x| ≤ κ/2*W x + 1/(2*κ)*|ψ x - W x| := by
          have e : κ/2*W x + 1/(2*κ)*|ψ x - W x| - √(W x)*√|ψ x - W x| =
              (κ*√(W x) - √|ψ x - W x|)^2/(2*κ) := by
            rw [sub_sq, mul_pow, b1, b4]; field_simp; ring
          have : 0 ≤ (κ*√(W x) - √|ψ x - W x|)^2/(2*κ) := by positivity
          linarith
        nlinarith)
    rw [integral_sub' (hW.sub (hW.const_mul _)) (hdi.const_mul _), integral_sub' hW (hW.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hψd (by positivity : 0 ≤ 1/(2*κ))
    have h3 : 1/(2*κ)*(κ^2*I) = κ/2*I := by field_simp
    simp only [Pi.sub_apply] at h1
    change I - κ/2*I - _ ≤ _ at h1
    linarith
  -- the scale L
  let c := (1-ε)^3*√(4/3*I)
  have hc : 0 < c := by have : 0 < 1-ε := by linarith
                        positivity
  obtain ⟨L,hL0,hL⟩ : ∃ L : ℝ, 0 < L ∧ (2+C)*S ≤ ε*c*√L := by
    obtain ⟨L,h1,h2⟩ := (((Real.tendsto_sqrt_atTop.const_mul_atTop
      (by positivity : 0 < ε*c)).eventually_ge_atTop ((2+C)*S)).and (eventually_gt_atTop 0)).exists
    exact ⟨L,h2,h1⟩
  let v (x : ℝ) : ℝ := L/P*ψ x
  have hv (x) : 0 ≤ v x := mul_nonneg (by positivity) (hB x).1
  let lab (x : ℝ) : ℕ := ⌊Real.exp (v x)⌋₊ - 1
  have hfl (x) : 1 ≤ ⌊Real.exp (v x)⌋₊ := Nat.le_floor (by simpa using hv x)
  have hlab (x) : (lab x:ℝ)+1 = ⌊Real.exp (v x)⌋₊ := by
    exact_mod_cast Nat.sub_add_cancel (hfl x)
  have hlog1 (x) : Real.log ((lab x:ℝ)+1) ≤ v x := by
    rw [hlab]
    refine (Real.log_le_log (by exact_mod_cast hfl x) (Nat.floor_le (Real.exp_pos _).le)).trans_eq
      (Real.log_exp _)
  have hlog0 (x) : 0 ≤ Real.log ((lab x:ℝ)+1) := Real.log_nonneg (by simp)
  have hlog2 (x) : v x ≤ Real.log ((lab x:ℝ)+1) + 1 := by
    rw [hlab]
    have h1 : (1:ℝ) ≤ ⌊Real.exp (v x)⌋₊ := by exact_mod_cast hfl x
    have h2 := Nat.lt_floor_add_one (Real.exp (v x))
    have h3 : Real.exp (v x) ≤ 2*(⌊Real.exp (v x)⌋₊:ℝ) := by linarith
    have h4 := Real.log_le_log (Real.exp_pos _) h3
    rw [Real.log_exp, Real.log_mul two_ne_zero (by linarith)] at h4
    linarith [Real.log_two_lt_d9]
  have hvm : Measurable v := hψm.const_mul _
  have hlabm : Measurable lab := by
    have : Measurable fun x => ⌊Real.exp (v x)⌋₊ := Nat.measurable_floor.comp hvm.exp
    exact (measurable_from_nat (f := fun k : ℕ => k-1)).comp this
  have hlabB (x) : lab x ≤ ⌊Real.exp (L/P*B)⌋₊ :=
    (Nat.sub_le _ _).trans (Nat.floor_le_floor (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hB x).2 (by positivity))))
  refine ⟨L,hL0,lab,hlabm,⟨_,hlabB⟩,?_,?_,?_⟩
  · filter_upwards [hψl] with x hx
    filter_upwards [hx] with y hy
    simp only [lab, v, hy]
  · refine (integral_mono_of_nonneg (ae_of_all _ hlog0) (hψi.const_mul (L/P))
      (ae_of_all _ hlog1)).trans_eq ?_
    rw [integral_const_mul]
    exact div_mul_cancel₀ _ hP.ne'
  · -- pointwise lower bound for the gain constant
    have he : 0 < 1-ε := by linarith
    have hpt (x) : (1-ε)^2*√(4/3)*√(L/P)*(√(ψ x)*√(W x)) - (2+C)*√(W x) ≤
        (1-ε)*(√(2/3)*emax (lab x)) * √(W x) := by
      have h1 := hmax (lab x)
      have h2 : √(v x) ≤ √(Real.log ((lab x:ℝ)+1)) + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt (hlog0 x), Real.sqrt_nonneg (Real.log ((lab x:ℝ)+1)), hlog2 x]
      have h3 : √(v x) = √(L/P)*√(ψ x) := Real.sqrt_mul (by positivity) _
      have h4 : √(2/3:ℝ)*√(2*Real.log ((lab x:ℝ)+1)) = √(4/3)*√(Real.log ((lab x:ℝ)+1)) := by
        rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]; congr 1; ring
      have h5 : √(2/3:ℝ) ≤ 1 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h6 : √(4/3:ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h7 : (1-ε)^2*√(4/3)*√(L/P)*√(ψ x) - (2+C) ≤ (1-ε)*(√(2/3)*emax (lab x)) := by
        have a0 : (1-ε)^2 ≤ 1 := pow_le_one₀ he.le (by linarith)
        have a1 : (1-ε)*(√(2/3)*((1-ε)*√(2*Real.log ((lab x:ℝ)+1)) - C)) ≤
            (1-ε)*(√(2/3)*emax (lab x)) := by gcongr
        have a2 : (1-ε)*(√(2/3)*((1-ε)*√(2*Real.log ((lab x:ℝ)+1)) - C)) =
            (1-ε)^2*(√(4/3)*√(Real.log ((lab x:ℝ)+1))) - (1-ε)*√(2/3)*C := by rw [← h4]; ring
        have a3 : (1-ε)*√(2/3)*C ≤ C :=
          mul_le_of_le_one_left hC (by nlinarith [Real.sqrt_nonneg (2/3:ℝ)])
        have a4 : (1-ε)^2*√(4/3) ≤ 2 := by
          have := mul_le_mul a0 h6 (Real.sqrt_nonneg _) zero_le_one; linarith
        have a5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1-ε)^2*√(4/3:ℝ))
        rw [h3] at a5
        have a6 : (1-ε)^2*√(4/3)*√(L/P)*√(ψ x) = (1-ε)^2*√(4/3)*(√(L/P)*√(ψ x)) := by ring
        rw [a6]
        linarith
      have h8 := mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg (W x))
      linarith
    obtain ⟨E,hE⟩ : ∃ E, ∀ x, emax (lab x) ≤ E := by
      refine ⟨∑ k ∈ Finset.range (⌊Real.exp (L/P*B)⌋₊+1), emax k, fun x => ?_⟩
      exact Finset.single_le_sum (f := emax) (fun k _ => emax_nonneg k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hlabB x)))
    have hgi : Integrable (fun x => (1-ε)*(√(2/3)*emax (lab x)) * √(W x)) unitVol := by
      refine (hsW.const_mul ((1-ε)*(√(2/3)*E))).mono' ?_ (ae_of_all _ fun x => ?_)
      · exact ((((measurable_from_nat (f := emax)).comp hlabm).const_mul _).const_mul
          _).aestronglyMeasurable.mul hWm
      · have := emax_nonneg (lab x)
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        exact hE x
    have h1 := integral_mono ((hcrossi.const_mul ((1-ε)^2*√(4/3)*√(L/P))).sub
      (hsW.const_mul (2+C))) hgi hpt
    rw [integral_sub' (hcrossi.const_mul _) (hsW.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    refine le_trans ?_ h1
    change _ ≤ _ - (2+C)*S
    have h2 := mul_le_mul_of_nonneg_left hcross
      (by positivity : 0 ≤ (1-ε)^2*√(4/3)*√(L/P))
    -- the loss from the approximation
    have h3 : (1-ε)*√I*√L ≤ √(L/P)*((1-κ)*I) := by
      have hsP : √P ≤ (1+κ)*√I := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1+κ), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hP2
      have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP
      rw [Real.sqrt_div hL0.le, div_mul_eq_mul_div, le_div_iff₀ hsP0]
      have hII : √I*√I = I := Real.mul_self_sqrt hI.le
      have a1 : (1-ε)*(1+κ) ≤ 1-κ := by simp only [κ]; nlinarith
      calc (1-ε)*√I*√L*√P ≤ (1-ε)*√I*√L*((1+κ)*√I) := by gcongr
        _ = ((1-ε)*(1+κ))*(√L*(√I*√I)) := by ring
        _ ≤ (1-κ)*(√L*(√I*√I)) := by gcongr
        _ = _ := by rw [hII]; ring
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (1-ε)^2*√(4/3:ℝ))
    have h5 : √(4/3*I) = √(4/3)*√I := Real.sqrt_mul (by norm_num) _
    have h6 : √(4/3*I*L) = √(4/3)*√I*√L := by rw [Real.sqrt_mul (by positivity), h5]
    change (1-ε)^4*√(4/3*I*L) ≤ _
    rw [h6]
    simp only [c, h5] at hL
    have e : (1-ε)^4 = (1-ε)^3 - ε*(1-ε)^3 := by ring
    rw [e]
    linarith

end OracleCount.Information
