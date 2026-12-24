module

public import TautString.Constant
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Two-sided Brownian motion minus a parabola

`twoSided W₁ W₂` is W₁(t) for t ≥ 0 and W₂(-t) for t ≤ 0. For independent Brownian motions its
increments over the cells of any mesh of width 1/l are independent normal variables. So
V(t) = W(t) - t² on the mesh has the law of the Gaussian model `hill` (`twoSided_peak`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open SharpRisk MeshExcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W₁ W₂ : ℝ≥0 → Ω → ℝ} {m l : ℕ} {u : ℝ}

/-- The two-sided process W with W(t) = W₁(t) for t ≥ 0 and W(-t) = W₂(t). One of the two terms is
W₁(0) or W₂(0), which is almost surely 0 for Brownian motions. -/
def twoSided (W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  W₁ t.toNNReal ω + W₂ (-t).toNNReal ω

/-- V has continuous paths, and on every mesh it has the law of the Gaussian model, up to a
constant. -/
structure Peak (V : ℝ → Ω → ℝ) (P : Measure Ω) : Prop where
  cont : ∀ᵐ ω ∂P, Continuous (V · ω)
  grid : ∀ (u : ℝ) (m l : ℕ), 0 < l → ∀ C : (ℕ → ℝ) → Prop, MeasurableSet {g | C (hill m l u g)} →
    (∀ Y Y' : ℕ → ℝ, ∀ c, (∀ j ≤ 2*m, Y j = Y' j + c) → (C Y ↔ C Y')) →
    P {ω | C fun j => V (u + ((j:ℝ)-m)/l) ω} = gaussLaw {g | C (hill m l u g)}

section
variable (h₁ : IsPreBrownianReal W₁ P) (h₂ : IsPreBrownianReal W₂ P)
  (hi : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) P)
include h₁ h₂ hi

theorem twoSided_gaussian : IsGaussianProcess (twoSided W₁ W₂) P where
  hasGaussianLaw I := by
    have a₁ := (h₁.isGaussianProcess.comp_right fun t : ℝ => t.toNNReal).hasGaussianLaw I
    have a₂ := (h₂.isGaussianProcess.comp_right fun t : ℝ => (-t).toNNReal).hasGaussianLaw I
    refine iIndepFun.hasGaussianLaw_fun_add a₁ a₂ ?_
    exact hi.comp (φ := fun w (i : I) => w (i:ℝ).toNNReal) (ψ := fun w (i : I) => w (-(i:ℝ)).toNNReal)
      (Measurable.of_eval fun i => measurable_pi_apply _)
      (Measurable.of_eval fun i => measurable_pi_apply _)

theorem twoSided_cov (s t : ℝ) : cov[twoSided W₁ W₂ s, twoSided W₁ W₂ t; P] =
    min (max s 0) (max t 0) + min (max (-s) 0) (max (-t) 0) := by
  have := h₁.isGaussianProcess.isProbabilityMeasure
  have m₁ (t) : MemLp (W₁ t) 2 P := (h₁.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have m₂ (t) : MemLp (W₂ t) 2 P := (h₂.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have z (s t) : cov[W₁ s, W₂ t; P] = 0 :=
    (hi.comp (measurable_pi_apply s) (measurable_pi_apply t)).covariance_eq_zero (m₁ s) (m₂ t)
  change cov[W₁ _ + W₂ _, W₁ _ + W₂ _; P] = _
  rw [covariance_add_left (m₁ _) (m₂ _) ((m₁ _).add (m₂ _)), covariance_add_right (m₁ _) (m₁ _) (m₂ _),
    covariance_add_right (m₂ _) (m₁ _) (m₂ _), z, covariance_comm (W₂ _) (W₁ _), z,
    h₁.covariance_eval, h₂.covariance_eval, add_zero, zero_add, NNReal.coe_min, NNReal.coe_min]
  simp only [Real.coe_toNNReal']

theorem twoSided_inc {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    cov[fun ω => twoSided W₁ W₂ b ω - twoSided W₁ W₂ a ω,
      fun ω => twoSided W₁ W₂ d ω - twoSided W₁ W₂ c ω; P] = 0 := by
  have hm (t : ℝ) : MemLp (twoSided W₁ W₂ t) 2 P :=
    ((twoSided_gaussian h₁ h₂ hi).hasGaussianLaw_eval t).memLp_two
  have := h₁.isGaussianProcess.isProbabilityMeasure
  rw [covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _)]
  change cov[twoSided W₁ W₂ b, twoSided W₁ W₂ d; P] - cov[twoSided W₁ W₂ b, twoSided W₁ W₂ c; P] -
    cov[twoSided W₁ W₂ a, twoSided W₁ W₂ d; P] + cov[twoSided W₁ W₂ a, twoSided W₁ W₂ c; P] = 0
  have hp {s t : ℝ} (h : s ≤ t) : max s 0 ≤ max t 0 := max_le_max_right 0 h
  have hq {s t : ℝ} (h : s ≤ t) : max (-t) 0 ≤ max (-s) 0 := max_le_max_right 0 (neg_le_neg h)
  simp only [twoSided_cov h₁ h₂ hi]
  rw [min_eq_left (hp (hbc.trans hcd)), min_eq_left (hp hbc),
    min_eq_left (hp (hab.trans (hbc.trans hcd))), min_eq_left (hp (hab.trans hbc)),
    min_eq_right (hq (hbc.trans hcd)), min_eq_right (hq hbc),
    min_eq_right (hq (hab.trans (hbc.trans hcd))), min_eq_right (hq (hab.trans hbc))]
  ring

theorem twoSided_step {a b : ℝ} (hab : a ≤ b) :
    HasLaw (fun ω => twoSided W₁ W₂ b ω - twoSided W₁ W₂ a ω)
      (gaussianReal 0 (b-a).toNNReal) P := by
  have hG := twoSided_gaussian h₁ h₂ hi
  have hm (t : ℝ) : MemLp (twoSided W₁ W₂ t) 2 P := (hG.hasGaussianLaw_eval t).memLp_two
  have := h₁.isGaussianProcess.isProbabilityMeasure
  have hL := hG.hasGaussianLaw_fun_sub (s := b) (t := a)
  have e0 (t : ℝ) : ∫ ω, twoSided W₁ W₂ t ω ∂P = 0 := by
    change ∫ ω, W₁ _ ω + W₂ _ ω ∂P = 0
    rw [integral_add (h₁.integrable_eval _) (h₂.integrable_eval _), h₁.integral_eval,
      h₂.integral_eval, add_zero]
  refine ⟨hL.aemeasurable, ?_⟩
  rw [hL.map_eq_gaussianReal]
  congr 1
  · rw [integral_sub ((hm _).integrable one_le_two) ((hm _).integrable one_le_two), e0, e0, sub_zero]
  · congr 1
    rw [← covariance_self hL.aemeasurable, covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _)]
    simp only [twoSided_cov h₁ h₂ hi]
    have hp : max a 0 ≤ max b 0 := max_le_max_right 0 hab
    have hq : max (-b) 0 ≤ max (-a) 0 := max_le_max_right 0 (neg_le_neg hab)
    rw [min_self, min_self, min_self, min_self, min_eq_left hp, min_eq_right hp, min_eq_left hq,
      min_eq_right hq]
    have e (t : ℝ) : max t 0 - max (-t) 0 = t := by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    linarith [e a, e b]

/-- The scaled increments on a mesh are independent and standard normal. -/
theorem twoSided_mesh (u : ℝ) (m : ℕ) {l : ℕ} (hl : 0 < l) {k : ℕ} :
    AEMeasurable (fun ω (i : Fin k) => √l*(twoSided W₁ W₂ (u + (((i:ℕ)+1:ℕ)-(m:ℝ))/l) ω -
      twoSided W₁ W₂ (u + (((i:ℕ):ℝ)-m)/l) ω)) P ∧
    P.map (fun ω (i : Fin k) => √l*(twoSided W₁ W₂ (u + (((i:ℕ)+1:ℕ)-(m:ℝ))/l) ω -
      twoSided W₁ W₂ (u + (((i:ℕ):ℝ)-m)/l) ω)) = Measure.pi fun _ => gaussianReal 0 1 := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hP := h₁.isGaussianProcess.isProbabilityMeasure
  let t (j : ℕ) : ℝ := u + ((j:ℝ)-m)/l
  have ht : Monotone t := fun i j hij => by
    have : (i:ℝ) ≤ j := by exact_mod_cast hij
    simp only [t]; gcongr
  let ξ (i : Fin k) (ω : Ω) : ℝ := twoSided W₁ W₂ (t (i+1)) ω - twoSided W₁ W₂ (t i) ω
  have h1 : HasGaussianLaw (fun ω i => ξ i ω) P :=
    (twoSided_gaussian h₁ h₂ hi).hasGaussianLaw_increments (t := fun i : Fin (k+1) => t i)
  have h2 : iIndepFun ξ P := h1.iIndepFun_of_covariance_eq_zero fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact twoSided_inc h₁ h₂ hi (ht (Nat.le_succ _)) (ht (Fin.lt_def.mp h)) (ht (Nat.le_succ _))
    · rw [covariance_comm]
      exact twoSided_inc h₁ h₂ hi (ht (Nat.le_succ _)) (ht (Fin.lt_def.mp h)) (ht (Nat.le_succ _))
  have h3 (i : Fin k) : HasLaw (fun ω => √l*ξ i ω) (gaussianReal 0 1) P := by
    have h4 := twoSided_step h₁ h₂ hi (ht (Nat.le_succ (i:ℕ)))
    have e : t (i+1) - t i = 1/l := by simp only [t]; push_cast; field_simp; ring
    rw [Nat.succ_eq_add_one, e] at h4
    have h5 := gaussianReal_const_mul h4 (√l)
    convert h5 using 2
    · simp
    · refine NNReal.eq ?_
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt hl'.le,
        Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 1/l)]
      field_simp; simp
  have h4 : iIndepFun (fun i ω => √l*ξ i ω) P :=
    h2.comp (fun _ x => √l*x) fun _ => measurable_const_mul _
  refine ⟨AEMeasurable.of_eval fun i => (h3 i).aemeasurable, ?_⟩
  refine ((iIndepFun_iff_map_fun_eq_pi_map fun i => (h3 i).aemeasurable).mp h4).trans ?_
  congr 1; funext i; exact (h3 i).map_eq

end

/-- A vector as a sequence. -/
def pad {k : ℕ} (v : Fin k → ℝ) (i : ℕ) : ℝ := if h : i < k then v ⟨i, h⟩ else 0

theorem pad_measurable (k : ℕ) : Measurable (pad (k := k)) := by
  refine Measurable.of_eval fun i => ?_
  unfold pad
  split_ifs <;> fun_prop

/-- **The process W(t) - t² for a two-sided Brownian motion W.** -/
theorem twoSided_peak (h₁ : IsBrownianReal W₁ P) (h₂ : IsBrownianReal W₂ P)
    (hi : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) P) :
    Peak (fun t ω => twoSided W₁ W₂ t ω - t^2) P := by
  refine ⟨?_, fun u m l hl C hC hs => ?_⟩
  · filter_upwards [h₁.cont, h₂.cont] with ω a b
    unfold twoSided
    fun_prop
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  obtain ⟨h1, h2⟩ := twoSided_mesh h₁.toIsPreBrownianReal h₂.toIsPreBrownianReal hi u m hl (k := 2*m)
  set ξ := fun ω (i : Fin (2*m)) => √l*(twoSided W₁ W₂ (u + (((i:ℕ)+1:ℕ)-(m:ℝ))/l) ω -
      twoSided W₁ W₂ (u + (((i:ℕ):ℝ)-m)/l) ω)
  have hA : MeasurableSet {v : Fin (2*m) → ℝ | C (hill m l u (pad v))} :=
    (pad_measurable _) hC
  have e1 : {ω | C fun j => twoSided W₁ W₂ (u + ((j:ℝ)-m)/l) ω - (u + ((j:ℝ)-m)/l)^2} =
      {ω | C (hill m l u (pad (ξ ω)))} := by
    ext ω
    refine hs _ _ (twoSided W₁ W₂ (u + (((0:ℕ):ℝ)-m)/l) ω) fun j hj => ?_
    have e : psum (pad (ξ ω)) j = √l*(twoSided W₁ W₂ (u + ((j:ℝ)-m)/l) ω -
        twoSided W₁ W₂ (u + (((0:ℕ):ℝ)-m)/l) ω) := by
      rw [psum, ← Finset.sum_range_sub (fun j : ℕ => twoSided W₁ W₂ (u + ((j:ℝ)-m)/l) ω) j,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i < 2*m := (Finset.mem_range.mp hi).trans_le hj
      simp only [pad, this, dite_true, ξ]
    have hsq : √(l:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hl').ne'
    rw [hill, e, inv_mul_cancel_left₀ hsq]; ring
  have e2 : {g | C (hill m l u g)} = {g : ℕ → ℝ | C (hill m l u (pad fun i : Fin (2*m) => g i))} := by
    ext g
    refine hs _ _ 0 fun j hj => ?_
    rw [add_zero, hill, hill, psum, psum]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i < 2*m := (Finset.mem_range.mp hi).trans_le hj
    simp only [pad, this, dite_true]
  have hr : Measurable fun (g : ℕ → ℝ) (i : Fin (2*m)) => g i := by fun_prop
  rw [e1, e2]
  calc P {ω | C (hill m l u (pad (ξ ω)))} = P.map ξ {v | C (hill m l u (pad v))} :=
        (Measure.map_apply_of_aemeasurable h1 hA).symm
    _ = gaussLaw.map (fun g (i : Fin (2*m)) => g i) {v | C (hill m l u (pad v))} := by
      rw [h2, gaussLaw_fin]
    _ = _ := Measure.map_apply hr hA

end OracleCount.TautString
