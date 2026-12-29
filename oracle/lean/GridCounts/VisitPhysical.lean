module
public import GridCounts.VisitRoot
public import GridCounts.VisitGeometryPair
public import GridCounts.VisitScale
import Mathlib.Tactic

/-! # Second moment of visits on the physical interval

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). In an interval
of bounded natural length, a single random variable covers all targets
with the stated slope bound, all prices in the range and all ties.
For natural cell width w its second moment is at most a constant / w.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_pair_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u v : Ω → ℝ} {H : ℝ} (K : ℝ) (J : ℕ)
    (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun x => u x ^ 2) μ) (hj : Integrable (fun x => v x ^ 2) μ)
    (ha : (∫ x, u x ^ 2 ∂μ) ≤ H) (hb : (∫ x, v x ^ 2 ∂μ) ≤ H) :
    let Y := fun x => 1+2*(K*u x*√((2:ℝ)^J) + K*v x*√((2:ℝ)^J))
    Integrable (fun x => Y x ^ 2) μ ∧
    (∫ x, Y x ^ 2 ∂μ) ≤ (3+24*K^2*H)*(2:ℝ)^J := by
  intro Y
  let C := 12*K^2*(2:ℝ)^J
  have hC : 0 ≤ C := by unfold C; positivity
  have hy : Measurable Y := by unfold Y; fun_prop
  have hm (x) : Y x ^ 2 ≤ 3+C*(u x ^ 2+v x ^ 2) := by
    have aux (a b : ℝ) : (1+2*(a+b))^2 ≤ 3+12*(a^2+b^2) := by
      nlinarith [sq_nonneg (1-2*a),sq_nonneg (1-2*b),sq_nonneg (2*a-2*b)]
    refine (aux _ _).trans_eq ?_
    unfold C
    simp only [mul_pow,sq_sqrt (by positivity : 0 ≤ (2:ℝ)^J)]
    ring
  have h := (integrable_const (3:ℝ) (μ := μ)).add ((hi.add hj).const_mul C)
  have hY := h.mono' (hy.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hm x)
  refine ⟨hY,(integral_mono hY h hm).trans ?_⟩
  change (∫ x, 3+C*((fun x => u x ^ 2) + fun x => v x ^ 2) x ∂μ) ≤ _
  rw [integral_add (integrable_const _) ((hi.add hj).const_mul C),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul,Pi.add_apply,integral_add hi hj]
  have h2 := mul_le_mul_of_nonneg_left (add_le_add ha hb) hC
  unfold C at *
  nlinarith only [h2,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := J)]

/-- Keep the energy factor fixed while varying the slopes and the length
bound, as required for the change of units in Lemma 2(ii). -/
theorem visit_physical_uniform {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) (F : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {E D R β₀ : ℝ}, 1 ≤ R → 0 ≤ β₀ →
      visitFactor m M D E R β₀ = F →
      ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {n : ℕ} {T G A B w : ℝ}, VisitData f n T G A B m M E R →
      M*R/T ≤ 1/2 → 0 < w → w ≤ R → 2 ≤ (n:ℝ)*(m*w/T) →
      ∃ V : (Fin n → ℝ) → ℝ, Measurable V ∧ (∀ z, 0 ≤ V z) ∧
        Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ H*R/w ∧
        ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ {a : ℝ} {x : ℕ → ℝ} {j : ℕ},
          VisitFit z T G a A B D β₀ x j → (knotVisits x j A B T w : ℝ) ≤ V z := by
  obtain ⟨H,hH,hroot⟩ := visit_root
  have hM' := hm.trans_le hM
  refine ⟨(3+24*(2*F)^2*H)*(4*M/m),by positivity,?_⟩
  intro E D R β₀ hR hb hF
  rw [← hF]
  let K := 2*visitFactor m M D E R β₀
  have hr := zero_lt_one.trans_le hR
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (zero_le_one.trans (visitFactor_ge hm hM'.le hr.le hb))
  intro f _ n T G A B w h hbig hw hwR hc
  obtain ⟨d,J,hd,hsize,hwidth,hJ,hf⟩ := visit_scales h.time hm hM hR hbig hw hwR hc
  have hspan : visitClock f B - visitClock f A ≤ width d := by
    refine (visitClock_upper h.cont (fun t ht => hm.le.trans (h.lower t ht)) h.upper
      h.start h.ordered h.stop).trans (le_trans ?_ hsize)
    rw [le_div_iff₀ h.time]
    nlinarith only [mul_le_mul_of_nonneg_left h.size hM'.le]
  have hab := sub_nonneg.mp ((mul_nonneg hm.le (sub_nonneg.mpr h.ordered)).trans
    (visitClock_lower h.cont hm h.lower h.start h.ordered h.stop))
  obtain ⟨k,l,hk,hl,hcov⟩ := visit_root_pair hd measureReal_nonneg measureReal_le_one hab hspan
  obtain ⟨u,hu,hu₀,hi,hu',h₁⟩ := hroot h hd hk hJ
  obtain ⟨v,hv,hv₀,hj,hv',h₂⟩ := hroot h hd hl hJ
  obtain ⟨hI,hbnd⟩ := visit_pair_moment K J hu hv hi hj hu' hv'
  refine ⟨_,?_,?_,hI,hbnd.trans ?_,?_⟩
  · fun_prop
  · intro z
    have := hu₀ z
    have := hv₀ z
    positivity
  · refine (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 3+24*K^2*H)).trans_eq ?_
    ring
  · filter_upwards [h₁,h₂] with z hz hz' a x j hx
    exact knotVisits_le_pair h.cont hm h.lower h.start h.stop h.time hw hwidth hcov
      (hz hx) (hz' hx)

theorem visit_physical {m M E D R β₀ : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hR : 1 ≤ R) (hb : 0 ≤ β₀) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)]
      {n : ℕ} {T G A B w : ℝ}, VisitData f n T G A B m M E R →
      M*R/T ≤ 1/2 → 0 < w → w ≤ R → 2 ≤ (n:ℝ)*(m*w/T) →
      ∃ V : (Fin n → ℝ) → ℝ, Measurable V ∧ (∀ z, 0 ≤ V z) ∧
        Integrable (fun z => V z ^ 2) (iidLaw (densLaw f) n) ∧
        (∫ z, V z ^ 2 ∂iidLaw (densLaw f) n) ≤ H/w ∧
        ∀ᵐ z ∂iidLaw (densLaw f) n, ∀ {a : ℝ} {x : ℕ → ℝ} {j : ℕ},
          VisitFit z T G a A B D β₀ x j → (knotVisits x j A B T w : ℝ) ≤ V z := by
  obtain ⟨H,hH,h⟩ := visit_physical_uniform hm hM (visitFactor m M D E R β₀)
  exact ⟨H*R,mul_nonneg hH (zero_le_one.trans hR),h hR hb rfl⟩

end OracleCount.GridCone
