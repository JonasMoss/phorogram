module
public import CountFits.Average
import Mathlib.Tactic

/-! The kernel of the linear spline, averaged over grid cells in both arguments. The estimate and its
cross-validation score use the numbers of observations in the cells only. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.CountFits
open GeneralPilot

variable {G J i : ℕ} {u v f g : ℝ → ℝ} {x t : ℝ}

/-- The averaged kernel, as a function of two cells. -/
def cellKernel (J G i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (J+1), ∑ l ∈ Finset.range (J+1),
    hatInv J k l*cellMean G (hat J l) j*cellMean G (hat J k) i

def avgKernel (J G : ℕ) (x t : ℝ) : ℝ := cellKernel J G (tag G x) (tag G t)

theorem cellKernel_symm (J G i j : ℕ) : cellKernel J G i j = cellKernel J G j i := by
  unfold cellKernel
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [hatInv_symm]; ring

theorem hat_ii (J k : ℕ) : IntervalIntegrable (hat J k) volume 0 1 := (hat_cont J k).intervalIntegrable _ _

theorem cellKernel_eq (J G i j : ℕ) : cellKernel J G i j =
    ∑ k ∈ Finset.range (J+1), cellMean G (hatSum J (hatInv J k)) j*cellMean G (hat J k) i := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  exact (cellMean_finset _ _ _ (hat_ii J) j).symm

theorem tags_meas (F : ℕ → ℕ → ℝ) (G : ℕ) : Measurable fun z : ℝ × ℝ => F (tag G z.1) (tag G z.2) := by
  have h1 : Measurable fun z : ℕ × ℕ => F z.1 z.2 := measurable_of_countable _
  have h2 : Measurable fun z : ℝ × ℝ => (tag G z.1,tag G z.2) :=
    ((tag_measurable G).comp measurable_fst).prodMk ((tag_measurable G).comp measurable_snd)
  exact h1.comp h2

theorem avgKernel_meas (J G : ℕ) : Measurable (Function.uncurry (avgKernel J G)) :=
  tags_meas (cellKernel J G) G

theorem mean_sq {h : ℝ → ℝ} (hc : Continuous h) {l r : ℝ} (hlt : l < r) (hG : (0:ℝ) < G)
    (hlen : r-l = 1/G) : (G*∫ s in l..r, h s)^2 ≤ G*∫ s in l..r, h s^2 := by
  have h1 := integral_cauchy hlt (hc.intervalIntegrable _ _) ((hc.pow 2).intervalIntegrable _ _)
  rw [hlen] at h1
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

theorem hatKernel_sum (J : ℕ) (x s : ℝ) : hatKernel J x s =
    ∑ k ∈ Finset.range (J+1), hatSum J (hatInv J k) s*hat J k x := rfl

/-- A column of the averaged kernel is the average of a spline. -/
theorem column (J G : ℕ) (t : ℝ) : (fun x => avgKernel J G x t) =
    avg G (fun x => ∑ k ∈ Finset.range (J+1), cellMean G (hatSum J (hatInv J k)) (tag G t)*hat J k x) := by
  funext x
  rw [avgKernel,cellKernel_eq,avg,cellMean_finset _ _ _ (hat_ii J)]

/-- The averaged kernel first averages, then projects, then averages again. -/
theorem kerOp_avg (hG : 0 < G) (hu : MemLp u 2 unitVol) :
    kerOp (avgKernel J G) u = avg G (hatProj J (avg G u)) := by
  have hs (k) := hatSum_memLp J (hatInv J k)
  funext x
  have e1 : kerOp (avgKernel J G) u x =
      ∑ k ∈ Finset.range (J+1), (∫ t in (0:ℝ)..1, hatSum J (hatInv J k) t*avg G u t)*cellMean G (hat J k) (tag G x) := by
    simp only [kerOp,avgKernel,cellKernel_eq,Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← avg_symm hG (hs k) hu,← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [avg]; ring
    · have h : IntervalIntegrable (fun t => avg G (hatSum J (hatInv J k)) t*u t) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ((avg_memLp G _).integrable_mul hu)
      refine (h.mul_const (cellMean G (hat J k) (tag G x))).congr fun t _ => ?_
      simp only [avg]; ring
  have e2 : hatProj J (avg G u) = fun y => ∑ k ∈ Finset.range (J+1),
      (∫ t in (0:ℝ)..1, hatSum J (hatInv J k) t*avg G u t)*hat J k y := by
    funext y
    simp only [hatProj,kerOp,hatKernel_sum,Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun k _ => ?_]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    · have h : IntervalIntegrable (fun t => hatSum J (hatInv J k) t*avg G u t) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ((hs k).integrable_mul (avg_memLp G u))
      refine (h.mul_const (hat J k y)).congr fun t _ => ?_
      ring
  rw [e1,avg,e2,cellMean_finset _ _ _ (hat_ii J)]

/-- The average of the columns over a cell is no larger than the columns. -/
theorem mean_columns {K : ℝ → ℝ → ℝ} (hK : Continuous (Function.uncurry K)) {D : ℝ} (hG : 0 < G) (hi : i < G)
    (hD : ∀ s ∈ Ioc (0:ℝ) 1, (∫ x in (0:ℝ)..1, K x s^2) ≤ D) :
    (∫ x in (0:ℝ)..1, (G*∫ s in ((i:ℝ)/G)..(((i:ℝ)+1)/G), K x s)^2) ≤ D := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hl : (0:ℝ) ≤ (i:ℝ)/G := by positivity
  have hr : ((i:ℝ)+1)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hi)
  have hlt : (i:ℝ)/G < ((i:ℝ)+1)/G := by gcongr; linarith
  have hlen : ((i:ℝ)+1)/G-(i:ℝ)/G = 1/G := by ring
  generalize (i:ℝ)/G = l at *
  generalize ((i:ℝ)+1)/G = r at *
  have hK2 : Continuous (Function.uncurry fun x s => K x s^2) := hK.pow 2
  have c1 : Continuous fun x => ∫ s in l..r, K x s :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK l r
  have c2 : Continuous fun x => ∫ s in l..r, K x s^2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK2 l r
  have c3 : Continuous fun s => ∫ x in (0:ℝ)..1, K x s^2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s x => K x s^2) (hK2.comp continuous_swap) 0 1
  have d1 : Continuous fun x => (G*∫ s in l..r, K x s)^2 := (continuous_const.mul c1).pow 2
  have d2 : Continuous fun x => G*∫ s in l..r, K x s^2 := continuous_const.mul c2
  refine (intervalIntegral.integral_mono_on zero_le_one (d1.intervalIntegrable _ _) (d2.intervalIntegrable _ _)
    fun x _ => mean_sq (h := fun s => K x s) (hK.comp (Continuous.prodMk_right x)) hlt hG' hlen).trans ?_
  have hint : Integrable (Function.uncurry fun x s => K x s^2)
      ((volume.restrict (uIoc 0 1)).prod (volume.restrict (uIoc l r))) := by
    rw [uIoc_of_le zero_le_one,uIoc_of_le hlt.le,Measure.prod_restrict]
    exact (hK2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have sw := intervalIntegral_integral_swap hint
  simp only [← intervalIntegral.integral_of_le hlt.le,uIoc_of_le hlt.le] at sw
  rw [intervalIntegral.integral_const_mul,sw]
  have h3 : ∫ s in l..r, ∫ x in (0:ℝ)..1, K x s^2 ≤ ∫ _s in l..r, D :=
    intervalIntegral.integral_mono_on_of_le_Ioo hlt.le (c3.intervalIntegrable _ _)
      intervalIntegrable_const fun s hs => hD s ⟨hl.trans_lt hs.1,hs.2.le.trans hr⟩
  refine (mul_le_mul_of_nonneg_left h3 hG'.le).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,hlen]
  field_simp

theorem spline_mean (hi : i < G) (x : ℝ) :
    (∑ k ∈ Finset.range (J+1), cellMean G (hatSum J (hatInv J k)) i*hat J k x) =
      G*∫ s in ((i:ℝ)/G)..(((i:ℝ)+1)/G), hatKernel J x s := by
  simp only [hatKernel_sum]
  have h (k : ℕ) : IntervalIntegrable (fun s => hatSum J (hatInv J k) s*hat J k x) volume
      ((i:ℝ)/G) (((i:ℝ)+1)/G) :=
    ((hatSum_cont J (hatInv J k)).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun k _ => h k,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_mul_const,cellMean,ite_eq_left hi]
  ring

theorem column_bound (hG : 0 < G) (hJ : 0 < J) (t : ℝ) :
    (∫ x in (0:ℝ)..1, avgKernel J G x t^2) ≤ 4*J := by
  have e (x) : avgKernel J G x t = avg G (fun x => ∑ k ∈ Finset.range (J+1),
      cellMean G (hatSum J (hatInv J k)) (tag G t)*hat J k x) x := congrFun (column J G t) x
  simp only [e]
  generalize tag G t = i
  by_cases hi : i < G
  · simp only [spline_mean hi]
    have hc : Continuous fun x => G*∫ s in ((i:ℝ)/G)..(((i:ℝ)+1)/G), hatKernel J x s :=
      continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hatKernel_cont J) _ _)
    exact (avg_contract hG (cont_memLp hc)).trans
      (mean_columns (hatKernel_cont J) hG hi (hatKernel_good' hJ).col)
  · have h (k) : cellMean G (hatSum J (hatInv J k)) i = 0 := ite_eq_right hi
    have h' (x) : avg G (fun _ => (0:ℝ)) x = 0 := by unfold avg cellMean; split_ifs <;> simp
    simp only [h,zero_mul,Finset.sum_const_zero,h',ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      intervalIntegral.integral_zero]
    positivity

theorem avgKernel_good (hG : 0 < G) (hJ : 0 < J) : GoodKernel 1 (4*J) (avgKernel J G) where
  meas := avgKernel_meas J G
  op u hu := by
    rw [kerOp_avg hG hu,one_mul]
    exact (avg_contract hG (hatProj_memLp (avg_memLp G u))).trans
      ((hatProj_sq_le hJ (avg_memLp G u)).trans (avg_contract hG hu))
  adj u hu := by
    have e : (fun s t => avgKernel J G t s) = avgKernel J G := by
      funext s t; exact cellKernel_symm _ _ _ _
    rw [e,kerOp_avg hG hu,one_mul]
    exact (avg_contract hG (hatProj_memLp (avg_memLp G u))).trans
      ((hatProj_sq_le hJ (avg_memLp G u)).trans (avg_contract hG hu))
  col_memLp t _ := by rw [column]; exact avg_memLp G _
  col t _ := column_bound hG hJ t

theorem avgKernel_cols (J G : ℕ) (t : ℝ) : MemLp (fun x => avgKernel J G x t) 2 unitVol := by
  rw [column]; exact avg_memLp G _

theorem sqDist_two (hu : MemLp u 2 unitVol) (hv : MemLp v 2 unitVol) (hf : MemLp f 2 unitVol) :
    sqDist u f ≤ 2*sqDist u v+2*sqDist v f := by
  have h := sqrt_sqDist_tri hu hv hf
  have h1 := Real.sq_sqrt (sqDist_nonneg u f)
  have h2 := Real.sq_sqrt (sqDist_nonneg u v)
  have h3 := Real.sq_sqrt (sqDist_nonneg v f)
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  nlinarith [sq_nonneg (√(sqDist u v)-√(sqDist v f))]

/-- The error of the mean. -/
theorem avgKernel_bias (hf : MemLp f 2 unitVol) (hG : 0 < G) (hJ : 0 < J) :
    sqDist (kerOp (avgKernel J G) f) f ≤ 4*sqDist (avg G f) f+2*sqDist (nodal J f) f := by
  have ha := avg_memLp G f
  have hp := hatProj_memLp (J := J) ha
  rw [kerOp_avg hG hf]
  refine (sqDist_two (avg_memLp G _) ha hf).trans ?_
  have h1 : sqDist (avg G (hatProj J (avg G f))) (avg G f) ≤ sqDist (hatProj J (avg G f)) f := by
    have := avg_contract hG (hp.sub hf)
    unfold sqDist
    refine le_trans (le_of_eq ?_) this
    refine intervalIntegral.integral_congr fun x _ => ?_
    exact congrArg (·^2) (avg_sub (memLp_ii hp) (memLp_ii hf)).symm
  have h2 := hatProj_sqDist_le hJ ha hf (fun i => f (i/J))
  change _ ≤ _+sqDist (nodal J f) f at h2
  linarith

end OracleCount.CountFits
