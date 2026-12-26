module

public import CountClt.WindowMoments
public import CountClt.Field
import Mathlib.Tactic

@[expose] public section

/-! # Squares of centred Poisson counts

The covariance of the squares of two centred counts depends only on the common part of the two
sets, `sq_cov`. All moments of a centred count are of the order of the normal ones, `cen_eight`. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
namespace OracleCount.Information
open OracleCount.CLT

theorem poisson_exp (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ => exp (t*k)) (poissonMeasure r) ∧
      ∫ k : ℕ, exp (t*k) ∂poissonMeasure r = exp (r*(exp t - 1)) := by
  have hs : HasSum (fun k : ℕ => exp (-(r:ℝ)) * ((r*exp t)^k / k.factorial))
      (exp (-(r:ℝ)) * exp (r*exp t)) := by
    have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (r*exp t)).mul_left (exp (-(r:ℝ)))
    rwa [← Real.exp_eq_exp_ℝ] at this
  have e (k : ℕ) : exp (-(r:ℝ)) * r^k / k.factorial * exp (t*k) =
      exp (-(r:ℝ)) * ((r*exp t)^k / k.factorial) := by
    rw [mul_pow, ← Real.exp_natCast_mul, mul_comm t]; ring
  have hi : Integrable (fun k : ℕ => exp (t*k)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hs.summable.congr fun k => ?_
    rw [Real.norm_of_nonneg (exp_pos _).le, ← e]
  refine ⟨hi, ?_⟩
  rw [integral_poissonMeasure' hi]
  simp only [smul_eq_mul]
  rw [tsum_congr e, hs.tsum_eq, ← exp_add]
  congr 1; ring

theorem poisson_absexp {r : ℝ≥0} (hr : 1 ≤ (r:ℝ)) :
    Integrable (fun k : ℕ => exp (|(k:ℝ)-r|/√r)) (poissonMeasure r) ∧
      ∫ k : ℕ, exp (|(k:ℝ)-r|/√r) ∂poissonMeasure r ≤ 2*exp 1 := by
  set s := 1/√(r:ℝ)
  have h0 : 0 < √(r:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := (div_le_one h0).mpr (Real.one_le_sqrt.mpr hr)
  have hs2 : r*s^2 = 1 := by
    unfold s; rw [div_pow, one_pow, Real.sq_sqrt r.coe_nonneg]; field_simp
  have one (t : ℝ) (ht : |t| = s) : Integrable (fun k : ℕ => exp (t*((k:ℝ)-r))) (poissonMeasure r) ∧
      ∫ k : ℕ, exp (t*((k:ℝ)-r)) ∂poissonMeasure r ≤ exp 1 := by
    obtain ⟨i,e⟩ := poisson_exp r t
    have h (k : ℕ) : exp (t*((k:ℝ)-r)) = exp (t*k) * exp (-(t*r)) := by rw [← exp_add]; ring_nf
    simp only [h]
    refine ⟨i.mul_const _, ?_⟩
    rw [integral_mul_const, e, ← exp_add]
    apply exp_le_exp.mpr
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := t) (ht.trans_le hs1))).2
    have h2 : t^2 = s^2 := by rw [← sq_abs, ht]
    nlinarith
  obtain ⟨i1,e1⟩ := one s (abs_of_nonneg hs0)
  obtain ⟨i2,e2⟩ := one (-s) (by rw [abs_neg, abs_of_nonneg hs0])
  have hb (k : ℕ) : exp (|(k:ℝ)-r|/√r) ≤ exp (s*((k:ℝ)-r)) + exp (-s*((k:ℝ)-r)) := by
    rw [show |(k:ℝ)-r|/√r = s*|(k:ℝ)-r| by unfold s; ring]
    rcases abs_cases ((k:ℝ)-r) with h | h <;> rw [h.1]
    · linarith [exp_pos (-s*((k:ℝ)-r))]
    · rw [show s * -((k:ℝ)-r) = -s*((k:ℝ)-r) by ring]; linarith [exp_pos (s*((k:ℝ)-r))]
  have hi := (i1.add i2).mono' (f := fun k : ℕ => exp (|(k:ℝ)-r|/√r))
    (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun k => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact hb k)
  refine ⟨hi, (integral_mono hi (i1.add i2) hb).trans ?_⟩
  rw [integral_add' i1 i2]; linarith

/-- A constant for the eighth moment. -/
def momC : ℝ := 2*exp 1*Nat.factorial 8

theorem momC_pos : 0 < momC := by unfold momC; positivity

theorem poisson_eight {r : ℝ≥0} (hr : 1 ≤ (r:ℝ)) :
    Integrable (fun k : ℕ => ((k:ℝ)-r)^8) (poissonMeasure r) ∧
      ∫ k : ℕ, ((k:ℝ)-r)^8 ∂poissonMeasure r ≤ momC*(r:ℝ)^4 := by
  obtain ⟨i,e⟩ := poisson_absexp hr
  have h0 : 0 < √(r:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h4 : (√(r:ℝ))^8 = (r:ℝ)^4 := by
    rw [show 8 = 2*4 by norm_num, pow_mul, Real.sq_sqrt r.coe_nonneg]
  have hb (k : ℕ) : ((k:ℝ)-r)^8 ≤ Nat.factorial 8*(r:ℝ)^4 * exp (|(k:ℝ)-r|/√r) := by
    have h := Real.pow_div_factorial_le_exp (|(k:ℝ)-r|/√r) (by positivity) 8
    rw [div_pow, h4, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at h
    rw [← (show Even 8 by decide).pow_abs]
    linarith
  have hi := (i.const_mul (Nat.factorial 8*(r:ℝ)^4)).mono' (f := fun k : ℕ => ((k:ℝ)-r)^8)
    (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun k => by rw [Real.norm_of_nonneg (by positivity)]; exact hb k)
  refine ⟨hi, (integral_mono hi (i.const_mul _) hb).trans ?_⟩
  rw [integral_const_mul]
  calc _ ≤ Nat.factorial 8*(r:ℝ)^4 * (2*exp 1) := by gcongr
    _ = _ := by unfold momC; ring

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {A B : Set ℝ}

theorem cen_eight (hA : MeasurableSet A) (h : 1 ≤ n*μ.real A) :
    Integrable (fun w => cen μ n A w^8) (poissonSample μ n) ∧
      ∫ w, cen μ n A w^8 ∂poissonSample μ n ≤ momC*(n*μ.real A)^4 := by
  have hm := measurable_countIn hA
  have hlaw : (poissonSample μ n).map (countIn A) = poissonMeasure (rate μ n A) := countIn_law μ n hA
  rw [← rate_coe] at h ⊢
  obtain ⟨i,e⟩ := poisson_eight h
  simp only [cen_eq]
  rw [← hlaw] at i e
  exact ⟨i.comp_measurable hm, by
    rwa [integral_map hm.aemeasurable .of_discrete] at e⟩

theorem cen_memLp (hA : MeasurableSet A) : MemLp (cen μ n A) 4 (poissonSample μ n) := by
  refine (integrable_norm_rpow_iff (cen_meas hA).aestronglyMeasurable (by norm_num)
    (by norm_num)).mp ?_
  refine (cen_moments (μ := μ) (n := n) hA).1.congr (ae_of_all _ fun w => ?_)
  simp only [show (4:ℝ≥0∞).toReal = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
  exact ((show Even 4 by decide).pow_abs _).symm

theorem cen_union (hA : MeasurableSet A) (hB : MeasurableSet B) (h : Disjoint A B) (w : Batch) :
    cen μ n (A ∪ B) w = cen μ n A w + cen μ n B w := by
  have h1 : countIn (A ∪ B) w = countIn A w + countIn B w := by
    unfold countIn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ha : w.2 i ∈ A
    · simp [ha, Set.disjoint_left.mp h ha]
    · by_cases hb : w.2 i ∈ B <;> simp [ha, hb]
  rw [cen, cen, cen, h1, measureReal_union h hB]; push_cast; ring

/-- Covariance of the squares of two centred counts. -/
theorem sq_cov (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ w, cen μ n A w^2 * cen μ n B w^2 ∂poissonSample μ n =
      (n*μ.real A)*(n*μ.real B) + 2*(n*μ.real (A ∩ B))^2 + n*μ.real (A ∩ B) := by
  let S : Fin 3 → Set ℝ := ![A \ B, B \ A, A ∩ B]
  have hS : ∀ i, MeasurableSet (S i) := by
    intro i; fin_cases i
    exacts [hA.diff hB, hB.diff hA, hA.inter hB]
  have d1 : Disjoint (A \ B) (B \ A) := Set.disjoint_left.mpr fun x h h' => h.2 h'.1
  have d2 : Disjoint (A \ B) (A ∩ B) := Set.disjoint_left.mpr fun x h h' => h.2 h'.2
  have d3 : Disjoint (B \ A) (A ∩ B) := Set.disjoint_left.mpr fun x h h' => h.2 h'.1
  have hd : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    exacts [d1, d2, d1.symm, d3, d2.symm, d3.symm]
  have ind : iIndepFun (fun i => cen μ n (S i)) (poissonSample μ n) := by
    have := (countIn_independent μ n hS hd).comp (fun i (k:ℕ) => (k:ℝ) - n*μ.real (S i))
      (fun i => measurable_of_countable _)
    exact this
  set P := poissonSample μ n
  let X := cen μ n (A \ B)
  let Y := cen μ n (B \ A)
  let Z := cen μ n (A ∩ B)
  have mX : Measurable X := cen_meas (hS 0)
  have mY : Measurable Y := cen_meas (hS 1)
  have mZ : Measurable Z := cen_meas (hS 2)
  have eA (w) : cen μ n A w = X w + Z w := by
    unfold X Z
    rw [← cen_union (hA.diff hB) (hA.inter hB) d2]; simp
  have eB (w) : cen μ n B w = Y w + Z w := by
    unfold Y Z
    rw [← cen_union (hB.diff hA) (hA.inter hB) d3]
    simp [inter_comm A B]
  have rA : μ.real A = μ.real (A \ B) + μ.real (A ∩ B) := by
    rw [← measureReal_union d2 (hA.inter hB)]; simp
  have rB : μ.real B = μ.real (B \ A) + μ.real (A ∩ B) := by
    rw [← measureReal_union d3 (hA.inter hB)]; simp [inter_comm A B]
  obtain ⟨X4,X1,X2,-⟩ := cen_moments (μ := μ) (n := n) (hS 0)
  obtain ⟨Y4,Y1,Y2,-⟩ := cen_moments (μ := μ) (n := n) (hS 1)
  obtain ⟨Z4,Z1,Z2,Z4'⟩ := cen_moments (μ := μ) (n := n) (hS 2)
  change ∫ w, X w ∂P = 0 at X1
  change ∫ w, Y w ∂P = 0 at Y1
  change ∫ w, Z w ∂P = 0 at Z1
  change ∫ w, X w^2 ∂P = n*μ.real (A \ B) at X2
  change ∫ w, Y w^2 ∂P = n*μ.real (B \ A) at Y2
  change ∫ w, Z w^2 ∂P = n*μ.real (A ∩ B) at Z2
  change ∫ w, Z w^4 ∂P = 3*(n*μ.real (A ∩ B))^2 + n*μ.real (A ∩ B) at Z4'
  have pr (i j k : ℕ) : ∫ w, X w^i * Y w^j * Z w^k ∂P =
      (∫ w, X w^i ∂P) * (∫ w, Y w^j ∂P) * ∫ w, Z w^k ∂P := by
    let φ : Fin 3 → ℕ := ![i,j,k]
    have h := (ind.comp (fun a (x:ℝ) => x^φ a) (fun a => by fun_prop)).integral_prod_eq_prod_integral
      (fun a => ((cen_meas (hS a)).pow_const _).aestronglyMeasurable)
    simp only [Fin.prod_univ_three] at h
    exact h
  have LX : MemLp X 4 P := cen_memLp (hS 0)
  have LY : MemLp Y 4 P := cen_memLp (hS 1)
  have LZ : MemLp Z 4 P := cen_memLp (hS 2)
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4:ℝ≥0∞) = 2*2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩
  have q {U V W T : Batch → ℝ} (hU : MemLp U 4 P) (hV : MemLp V 4 P) (hW : MemLp W 4 P)
      (hT : MemLp T 4 P) : Integrable (fun w => U w * V w * (W w * T w)) P := by
    have h1 : MemLp (fun w => U w * V w) 2 P := hU.fun_mul hV
    have h2 : MemLp (fun w => W w * T w) 2 P := hW.fun_mul hT
    exact h1.integrable_mul h2
  have e (w) : cen μ n A w^2 * cen μ n B w^2 =
      X w^2*Y w^2*Z w^0 + X w^2*Y w^0*Z w^2 + X w^0*Y w^2*Z w^2 + X w^0*Y w^0*Z w^4
      + 2*(X w^2*Y w^1*Z w^1) + 2*(X w^1*Y w^2*Z w^1) + 4*(X w^1*Y w^1*Z w^2)
      + 2*(X w^1*Y w^0*Z w^3) + 2*(X w^0*Y w^1*Z w^3) := by rw [eA, eB]; ring
  have i1 : Integrable (fun w => X w^2*Y w^2*Z w^0) P := by convert q LX LX LY LY using 2; ring
  have i2 : Integrable (fun w => X w^2*Y w^0*Z w^2) P := by convert q LX LX LZ LZ using 2; ring
  have i3 : Integrable (fun w => X w^0*Y w^2*Z w^2) P := by convert q LY LY LZ LZ using 2; ring
  have i4 : Integrable (fun w => X w^0*Y w^0*Z w^4) P := by convert q LZ LZ LZ LZ using 2; ring
  have i5 : Integrable (fun w => 2*(X w^2*Y w^1*Z w^1)) P := by
    refine Integrable.const_mul ?_ _; convert q LX LX LY LZ using 2; ring
  have i6 : Integrable (fun w => 2*(X w^1*Y w^2*Z w^1)) P := by
    refine Integrable.const_mul ?_ _; convert q LX LY LY LZ using 2; ring
  have i7 : Integrable (fun w => 4*(X w^1*Y w^1*Z w^2)) P := by
    refine Integrable.const_mul ?_ _; convert q LX LY LZ LZ using 2; ring
  have i8 : Integrable (fun w => 2*(X w^1*Y w^0*Z w^3)) P := by
    refine Integrable.const_mul ?_ _; convert q LX LZ LZ LZ using 2; ring
  have i9 : Integrable (fun w => 2*(X w^0*Y w^1*Z w^3)) P := by
    refine Integrable.const_mul ?_ _; convert q LY LZ LZ LZ using 2; ring
  simp only [e]
  have j2 := i1.fun_add i2
  have j3 := j2.fun_add i3
  have j4 := j3.fun_add i4
  have j5 := j4.fun_add i5
  have j6 := j5.fun_add i6
  have j7 := j6.fun_add i7
  have j8 := j7.fun_add i8
  rw [integral_add j8 i9, integral_add j7 i8, integral_add j6 i7, integral_add j5 i6,
    integral_add j4 i5, integral_add j3 i4, integral_add j2 i3, integral_add i1 i2]
  simp only [integral_const_mul]
  rw [pr 2 2 0, pr 2 0 2, pr 0 2 2, pr 0 0 4, pr 2 1 1, pr 1 2 1, pr 1 1 2, pr 1 0 3, pr 0 1 3]
  simp only [pow_one, pow_zero, X1, Y1, X2, Y2, Z2, Z4', integral_const,
    probReal_univ, smul_eq_mul]
  rw [rA, rB]; ring

end OracleCount.Information
