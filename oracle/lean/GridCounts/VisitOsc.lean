module
public import GridCounts.VisitRareTransfer
public import Count.Envelope
public import Count.ZoneMax
public import Count.Dyadic
import Mathlib.Tactic

/-! # Normalized noise oscillation on a fixed interval

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i), and §5, Step 3a(a).
Apply the Poisson zone estimate at all integer levels
to dominate the whole path by one measurable envelope. Transfer its
moments on this interval alone. Both dyadic cells and fixed windows
in probability time use the same bound.
-/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem osc_level {n : ℕ} {T a b : ℝ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hw : 1 ≤ (n:ℝ)*(b-a)) (j : ℕ) :
    ∃ B : Set Batch, MeasurableSet[regionField (Ioc a b)] B ∧
      (poissonSample uniformTime n).real B ≤ 2*exp (-((j:ℝ)+1)) ∧
      ∀ w ∉ B, ∀ y ∈ Icc a b,
        |batchZ n T w (T*y) - batchZ n T w (T*a)| ≤
          (3*((j:ℝ)+1)^12)*√(T*(b-a)) := by
  have hw' := sub_pos.mpr hab
  obtain ⟨E,hm,hp,he⟩ := zone_max (a := T*a) (b := T*b)
    (x := (j:ℝ)+1) hT hn (mul_nonneg hT.le ha)
    (mul_lt_mul_of_pos_left hab hT)
    (mul_le_of_le_one_right hT.le hb) (by positivity)
  rw [zone,mul_div_cancel_left₀ _ hT.ne',mul_div_cancel_left₀ _ hT.ne'] at hm
  refine ⟨Eᶜ,hm.compl,hp,?_⟩
  intro w hwE y hy
  refine (he w (not_not.mp hwE) _ ⟨mul_le_mul_of_nonneg_left hy.1 hT.le,
    mul_le_mul_of_nonneg_left hy.2 hT.le⟩).trans ?_
  have hstep : 1/T ≤ √(T*(b-a)) := by
    apply le_sqrt_of_sq_le
    rw [div_pow,one_pow,div_le_iff₀ (by positivity),show T*(b-a)*T^2 = T^3*(b-a) by ring,← hn]
    exact hw
  let u := (j:ℝ)+1
  have hu : 1 ≤ u := by unfold u; simp
  have hu' := zero_lt_one.trans_le hu
  have hs : √(2*u) ≤ 2*u := by
    rw [sqrt_le_left (by positivity)]
    nlinarith
  have hp' : u ≤ u^12 := le_self_pow₀ hu (by decide)
  rw [← mul_sub,show 2*(T*(b-a))*((j:ℝ)+1) = 2*u*(T*(b-a)) by
    unfold u; ring,sqrt_mul (by positivity)]
  change √(2*u)*√(T*(b-a)) + 2*(1/T)*u/3 ≤ 3*u^12*√(T*(b-a))
  linarith only [mul_le_mul_of_nonneg_right hs (sqrt_nonneg (T*(b-a))),
    mul_le_mul_of_nonneg_right hstep hu'.le,
    mul_le_mul_of_nonneg_right hp' (sqrt_nonneg (T*(b-a))),
    mul_nonneg hu'.le (sqrt_nonneg (T*(b-a)))]

theorem visit_oscillation_interval (p : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T a b : ℝ), 0 < T → (n:ℝ) = T^3 →
      0 ≤ a → a < b → b ≤ 1 → b-a ≤ 1/2 → 1 ≤ (n:ℝ)*(b-a) →
      ∃ W : (Fin n → ℝ) → ℝ, Measurable W ∧ (∀ X, 0 ≤ W X) ∧
        Integrable (fun X => W X ^ p) (iidLaw linearLaw n) ∧
        (∫ X, W X ^ p ∂iidLaw linearLaw n) ≤ A ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ y ∈ Icc a b,
          |batchZ n T (sampleTimes n X) (T*y) - batchZ n T (sampleTimes n X) (T*a)| ≤
            W X * √(T * (b-a)) := by
  obtain ⟨C,hC,htr⟩ := region_integral_transfer
  refine ⟨max 0 (C * Tube.momentBound 2 3 p),le_max_left _ _,?_⟩
  intro n T a b hT hn ha hab hb hsmall hw
  have hpos : 0 < n := Nat.cast_pos.mp (by rw [hn]; positivity : (0:ℝ) < n)
  have hmass : uniformTime.real (Ioc a b) ≤ 1/2 := by
    rw [measureReal_def,uniformTime,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hb),
      Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    exact hsmall
  choose B hm hp he using osc_level hT hn ha hab hb hw
  have hme (j) : MeasurableSet (B j) := region_le measurableSet_Ioc _ (hm j)
  let F := Tube.envelope B 3
  have hF : Measurable[regionField (Ioc a b)] F :=
    @Tube.envelope_measurable Batch (regionField (Ioc a b)) B hm 3
  have hF₀ (w) : 0 ≤ F w := zero_le_one.trans (Tube.envelope_ge_one B (by norm_num) w)
  obtain ⟨hi,hb⟩ := Tube.envelope_moment B (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 3) hme hp p
  obtain ⟨hi',hb'⟩ := htr n hpos measurableSet_Ioc hmass (fun w => F w ^ p)
    (hF.pow_const p) (fun w => pow_nonneg (hF₀ w) _) hi
  refine ⟨fun X => F (sampleTimes n X),
    (hF.mono (region_le measurableSet_Ioc) le_rfl).comp (measurable_sampleTimes n),
    fun _ => hF₀ _,hi',hb'.trans ((mul_le_mul_of_nonneg_left hb
      (zero_le_one.trans hC)).trans (le_max_right _ _)),?_⟩
  filter_upwards [ae_sampleTimes hpos (Tube.firstGood_success B hp)] with X hX
  exact he _ _ hX

theorem visit_oscillation (p : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d k : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 → 1 ≤ d → k < 2^d →
      1 ≤ (n:ℝ)*width d →
      ∃ W : (Fin n → ℝ) → ℝ, Measurable W ∧ (∀ X, 0 ≤ W X) ∧
        Integrable (fun X => W X ^ p) (iidLaw linearLaw n) ∧
        (∫ X, W X ^ p ∂iidLaw linearLaw n) ≤ A ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ y ∈ Icc (left d k) (right d k),
          |batchZ n T (sampleTimes n X) (T*y) - batchZ n T (sampleTimes n X) (T*left d k)| ≤
            W X * √(T * width d) := by
  obtain ⟨A,hA,h⟩ := visit_oscillation_interval p
  refine ⟨A,hA,?_⟩
  intro n d k T hT hn hd hk hw
  have hs : width d ≤ 1/2 := by simpa [width] using width_anti.antitone hd
  simpa only [right_sub_left] using h n T (left d k) (right d k) hT hn (left_nonneg _ _)
    (left_lt_right _ _) (right_le hk) (by rwa [right_sub_left]) (by rwa [right_sub_left])

end OracleCount.GridCone
