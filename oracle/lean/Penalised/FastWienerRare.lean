module
public import Penalised.FastWienerStretch
import Mathlib.Tactic

/-! Uniform control of weighted scores on exceptional paths, independent of the horizon. See oracle/notes/response-dilation.md, Dilation and the observable. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerRare
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap WienerAffine RigidityHeight PressureDilation WienerStretch
open scoped Classical

variable {D C : Path → Bins} {T s t u : ℝ} {E : Set Path}

theorem edge (hs : |s| ≤ 2) (ht : |t| ≤ 1) (W : Path) (e : Bin) :
    |weighted s t W e| ≤ 64 * mag W e := by
  have hs₆ : |s^6| ≤ 64 := by rw [abs_pow]; linarith only [pow_le_pow_left₀ (abs_nonneg _) hs 6]
  have hs₃ : |t*s^3| ≤ 64 := by
    rw [abs_mul,abs_pow]
    linarith only [mul_le_mul ht (pow_le_pow_left₀ (abs_nonneg _) hs 3)
      (by positivity) zero_le_one]
  have ht₂ : |t^2| ≤ 64 := by rw [abs_pow]; linarith only [pow_le_one₀ (abs_nonneg _) ht (n := 2)]
  unfold weighted mag
  simp only [mul_add]
  refine (abs_sub ..).trans (add_le_add ((abs_sub ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs₆ (abs_nonneg _)
  · norm_num
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs₃ (abs_nonneg _)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht₂ (abs_nonneg _)

theorem young (hu : 0 < u) (x : ℝ) : x ≤ u*x^2 + 1/u := by
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add,mul_div_cancel₀ _ hu.ne']
  nlinarith [sq_nonneg (u*x-1),sq_nonneg (u*x)]

theorem total (h : Rule T D) (hs : |s| ≤ 2) (ht : |t| ≤ 1) (hu : 0 < u) (W : Path) :
    |alt D s t W| ≤ 64*(u*reserve T W + 2*T/u) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun e _ => edge hs ht W e)).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.sum_le_sum (s := D W) fun e _ => young hu (mag W e)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_sq W (h.valid W)) hu.le)
    (div_le_div_of_nonneg_right (WienerReserve.card (h.valid W) (zero_lt_one.trans_le h.large)) hu.le)

def allowance (T u : ℝ) (E : Set Path) (W : Path) :=
  128*(u*reserve T W + E.indicator (fun _ => 2*T/u) W)

theorem compare (h : Rule T D) (hc : Rule T C) (hs : |s| ≤ 2) (ht : |t| ≤ 1)
    (hu : 0 < u) (he : ∀ W ∉ E, D W = C W) (W : Path) :
    alt C s t W ≤ alt D s t W + allowance T u E W := by
  unfold allowance
  by_cases hw : W ∈ E
  · rw [Set.indicator_of_mem hw]
    linarith only [abs_le.mp (total h hs ht hu W),abs_le.mp (total hc hs ht hu W)]
  rw [Set.indicator_of_notMem hw,add_zero]
  have ha : alt C s t W = alt D s t W := by unfold alt; rw [he _ hw]
  have hr : 0 ≤ reserve T W := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (sum_sq W (h.valid W))
  rw [ha]
  exact le_add_of_nonneg_right (by positivity)

theorem expected (hT : 1 ≤ T) (hu : 0 < u) (hm : MeasurableSet E) (hr : wiener.real E ≤ u^2) :
    Integrable (allowance T u E) wiener ∧
    (∫ W, allowance T u E W ∂wiener) ≤ T*(128*(K+2)*u) := by
  have hi := (reserve_int T).const_mul u
  have hj := (integrable_const (μ := wiener) (2*T/u)).indicator hm
  refine ⟨(hi.add hj).const_mul 128,?_⟩
  unfold allowance
  rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_indicator_const _ hm,smul_eq_mul]
  have hq : wiener.real E * (2*T/u) ≤ u*(2*T) := by
    have := zero_lt_one.trans_le hT
    exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 2*T/u)).trans_eq (by field_simp)
  linarith only [hq,mul_le_mul_of_nonneg_left (mean_le hT) hu.le]

end OracleCount.Penalised.Extreme.Fast.WienerRare
