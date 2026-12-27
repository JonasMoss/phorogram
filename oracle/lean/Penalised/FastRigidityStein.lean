module
public import Penalised.FastRigidityGaussian
public import SampleMenu.Stein
import Mathlib.Tactic

/-! One-sided Efron–Stein on clipped coordinates for functions with bounded supporting slopes. No measurable choice of a maximizing candidate is needed. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityStein
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGaussian RefreshNormal
open scoped Classical

variable {n : ℕ} {F : Vec n → ℝ} {M L : ℝ}

def truncate (M : ℝ) (x : Vec n) : Vec n := fun i => max (-M) (min M (x i))
def capped (M : ℝ) (F : Vec n → ℝ) (x : Vec n) := F (truncate M x)

def Supported (F : Vec n → ℝ) (L : ℝ) :=
  ∀ x, ∃ a : Vec n, (∑ i, a i ^ 2) ≤ L^2 ∧ ∀ y, F x - F y ≤ ∑ i, a i * (x i-y i)

theorem cap (hm : 0 ≤ M) (x : Vec n) (i : Fin n) : |truncate M x i| ≤ M := by
  exact abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩

theorem continuous_cap (hf : Continuous F) (M : ℝ) : Continuous (capped M F) := by
  unfold capped truncate
  fun_prop

theorem bounded (hf : Continuous F) (hm : 0 ≤ M) : ∃ C, ∀ x, |capped M F x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := fun _ : Fin n => -M) (b := fun _ => M)
    ).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C,fun x => by
    simpa [Real.norm_eq_abs,capped] using hC (truncate M x)
      ⟨fun i => (abs_le.mp (cap hm x i)).1,fun i => (abs_le.mp (cap hm x i)).2⟩⟩

def increase (M : ℝ) (F : Vec n → ℝ) (i : Fin n) (p : Vec n × Vec n) :=
  (max ((-capped M F) (Function.update p.1 i (p.2 i)) - (-capped M F) p.1) 0)^2

theorem influence (hm : 0 ≤ M) (hs : Supported F L) (p : Vec n × Vec n) :
    ∑ i, increase M F i p ≤ (2*M)^2 * L^2 := by
  obtain ⟨a,ha,h⟩ := hs (truncate M p.1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (sq_nonneg (2*M)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let y := Function.update p.1 i (p.2 i)
  have h₁ := h (truncate M y)
  rw [Finset.sum_eq_single i] at h₁
  · have h₂ := (abs_sub (truncate M p.1 i) (truncate M y i)).trans (add_le_add (cap hm _ _) (cap hm _ _))
    have h₃ : max ((-capped M F) y - (-capped M F) p.1) 0 ≤ 2*M*|a i| := by
      apply max_le _ (by positivity)
      rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,capped,capped]
      refine h₁.trans ((le_abs_self _).trans ?_)
      rw [abs_mul,mul_comm (2*M),two_mul]
      exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
    have h₄ := pow_le_pow_left₀ (le_max_right ..) h₃ 2
    rw [mul_pow,sq_abs] at h₄
    exact h₄
  · intro j _ h'
    simp [truncate,y,Function.update_of_ne h']
  simp


theorem variance_bound (hm : 0 ≤ M) (hf : Continuous F) (hs : Supported F L)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    variance (capped M F) (Measure.pi fun _ => ν) ≤ (2*M)^2 * L^2 := by
  let P := Measure.pi (fun _ : Fin n => ν)
  obtain ⟨C,hC⟩ := bounded hf hm
  have he := SampleMenu.efron_stein ν (Z := -capped M F)
    (continuous_cap hf M).measurable.neg (M := C) (by simpa using hC)
  rw [variance_neg] at he
  refine he.trans ?_
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (increase M F i) (P.prod P) := by
    refine Integrable.of_bound ?_ ((2*M)^2 * L^2) ?_
    · have hc := (continuous_cap hf M).measurable
      unfold increase
      fun_prop
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ increase M F i p from sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun i => increase M F i p) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (influence hm hs p)
  change (∑ i, ∫ p, increase M F i p ∂(P.prod P)) ≤ _
  rw [← integral_finsetSum _ hi]
  exact (integral_mono (integrable_finsetSum _ hi) (integrable_const _)
    (influence hm hs)).trans_eq (by simp)


def center (M : ℝ) (F : Vec n → ℝ) := ∫ x, capped M F x ∂joint (Fin n)

theorem clipping (hm : 0 ≤ M) :
    (joint (Fin n)).real {x | truncate M x ≠ x} ≤ n*(2*exp (-(M^2)/2)) := by
  let S := fun i : Fin n => {x : Vec n | M < |x i|}
  have hi (i : Fin n) : (joint (Fin n)).real (S i) ≤ 2*exp (-(M^2)/2) := by
    have h := RigidityGaussian.tail (fun j => if j = i then (1:ℝ) else 0) hm
      (by norm_num : (0:ℝ) < 1) (by simp)
    simpa [S,RigidityGaussian.form,ite_mul] using h
  refine (measureReal_mono (μ := joint (Fin n)) (s₂ := ⋃ i, S i) ?_).trans
    ((measureReal_iUnion_fintype_le S).trans ?_)
  · intro x h
    by_contra h'
    apply h
    funext i
    have hh : |x i| ≤ M := le_of_not_gt fun e => h' (mem_iUnion.mpr ⟨i,e⟩)
    exact (congrArg (max (-M)) (min_eq_right (abs_le.mp hh).2)).trans (max_eq_right (abs_le.mp hh).1)
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => hi i)

theorem tail (hm : 0 ≤ M) (hf : Continuous F) (hs : Supported F L) {D : ℝ} (hd : 0 < D) :
    (joint (Fin n)).real {x | D ≤ |F x - center M F|} ≤
      n*(2*exp (-(M^2)/2)) + (2*M)^2 * L^2 / D^2 := by
  obtain ⟨C,hC⟩ := bounded hf hm
  have hi : MemLp (capped M F) 2 (joint (Fin n)) :=
    MemLp.of_bound (continuous_cap hf M).aestronglyMeasurable C
      (ae_of_all _ fun x => by simpa using hC x)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hi hd)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at he
  let S := {x | D ≤ |capped M F x - center M F|}
  have hsub : {x | D ≤ |F x - center M F|} ⊆ {x | truncate M x ≠ x} ∪ S := by
    intro x hx
    by_cases h : truncate M x = x
    · exact Or.inr (by simpa [S,capped,h] using hx)
    exact Or.inl h
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add (clipping hm) (he.trans
    (div_le_div_of_nonneg_right (variance_bound hm hf hs normal) (sq_nonneg _)))

end OracleCount.Penalised.Extreme.Fast.RigidityStein
