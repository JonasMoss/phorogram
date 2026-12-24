module
public import HaarRisk.WhiteEnd
public import HaarRisk.GaussianClock
import Mathlib.Tactic

/-! Recenter and standardize a Gaussian primitive on a block. The identities
for nested restrictions hold for every path, including discontinuous ones. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def atTime (l r t : ℝ) := l+(r-l)*whiteEnd t

def zoom (q l r : ℝ) (B : ℝ → ℝ) (t : ℝ) :=
  (√(q*(r-l)))⁻¹ * (B (atTime l r t) - B l)

variable {q l r a b : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℝ → Ω → ℝ} {A : ℝ → ℝ}

theorem atTime_mem (hlr : l ≤ r) (t : ℝ) : atTime l r t ∈ Icc l r := by
  unfold atTime
  constructor <;> nlinarith [(whiteEnd_mem t).1,(whiteEnd_mem t).2]

theorem atTime_eq (ht : a ∈ Icc (0:ℝ) 1) : atTime l r a = l+(r-l)*a := by
  rw [atTime,whiteEnd_eq ht]

theorem zoom_nested (B : ℝ → ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    zoom 1 a b (zoom q l r B) = zoom q (l+(r-l)*a) (l+(r-l)*b) B := by
  funext t
  have he : atTime l r (atTime a b t) = atTime (l+(r-l)*a) (l+(r-l)*b) t := by
    have ht := atTime_mem hab.le t
    rw [atTime_eq (show atTime a b t ∈ Icc (0:ℝ) 1 from
      ⟨ha.trans ht.1,ht.2.trans hb⟩)]
    unfold atTime
    ring
  simp only [zoom,he,atTime_eq (show a ∈ Icc (0:ℝ) 1 from ⟨ha,hab.le.trans hb⟩),
    one_mul, show q*(l+(r-l)*b-(l+(r-l)*a)) = (b-a)*(q*(r-l)) by ring,
    Real.sqrt_mul (sub_nonneg.mpr hab.le),mul_inv_rev]
  ring

theorem zoom_clock (hx : GaussianClock μ X A) (hq : 0 < q) (hlr : l < r)
    (hlin : ∀ u v, l ≤ u → u ≤ v → v ≤ r → A v - A u = q*(v-u)) :
    GaussianClock μ (fun t ω => zoom q l r (fun x => X x ω) t) whiteEnd := by
  have hg : IsGaussianProcess (fun t => X (atTime l r t)-X l) μ := by
    apply hx.gaussian.of_isGaussianProcess
    intro t
    exact ⟨{l,atTime l r t},
      { toFun x := x ⟨atTime l r t,by simp⟩ - x ⟨l,by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [mul_sub] }, by simp⟩
  refine ⟨hg.smul (fun _ => (√(q*(r-l)))⁻¹),fun t =>
    measurable_const.mul ((hx.measurable _).sub (hx.measurable _)),?_,?_⟩
  · intro t
    change (∫ ω, (√(q*(r-l)))⁻¹ * (X (atTime l r t)-X l) ω ∂μ) = 0
    rw [integral_const_mul,hx.increment_mean,mul_zero]
  intro s t
  let z := (√(q*(r-l)))⁻¹
  change cov[fun ω => z * (X (atTime l r s)-X l) ω,
    fun ω => z * (X (atTime l r t)-X l) ω; μ] = _
  have hm : Monotone (atTime l r) := by
    intro u v huv
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (whiteEnd_mono huv)
      (sub_nonneg.mpr hlr.le))
  have ht := atTime_mem hlr.le (min s t)
  rw [covariance_const_mul_left,covariance_const_mul_right,hx.increment_cov,
    ← hm.map_min,min_eq_right (atTime_mem hlr.le s).1,min_eq_left (atTime_mem hlr.le t).1,
    min_self,sub_add_cancel,hlin _ _ le_rfl ht.1 ht.2,atTime,add_sub_cancel_left]
  have hp := mul_pos hq (sub_pos.mpr hlr)
  unfold z
  rw [← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le]
  field_simp

/-- The full normalized restrictions to adjacent intervals are independent.
Optimizing a tree inside either interval preserves this independence. -/
theorem zoom_independent (hx : GaussianClock μ X A) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    IndepFun (fun ω => zoom 1 0 p (fun t => X t ω))
      (fun ω => zoom 1 p 1 (fun t => X t ω)) μ := by
  let U := fun s => X (atTime 0 p s) - X 0
  let V := fun s => X (atTime p 1 s) - X p
  have hg : IsGaussianProcess (Sum.elim U V) μ := by
    apply hx.gaussian.of_isGaussianProcess
    intro i
    obtain ⟨u,v,h⟩ : ∃ u v, Sum.elim U V i = X v - X u := by
      cases i with
      | inl s => exact ⟨0,atTime 0 p s,rfl⟩
      | inr t => exact ⟨p,atTime p 1 t,rfl⟩
    rw [h]
    exact ⟨{u,v},
      { toFun x := x ⟨v,by simp⟩ - x ⟨u,by simp⟩
        map_add' x y := by simp; abel
        map_smul' c x := by simp [mul_sub] }, by simp⟩
  have hi := hg.indepFun_of_covariance_eq_zero
    (fun s => ((hx.measurable _).sub (hx.measurable _)).aemeasurable)
    (fun t => ((hx.measurable _).sub (hx.measurable _)).aemeasurable) (fun s t => by
      have h₁ := (atTime_mem hp.1.le s).2
      have h₂ := (atTime_mem hp.2.le t).1
      unfold U V
      rw [hx.increment_cov,min_eq_left (h₁.trans h₂),min_eq_left h₁,
        min_eq_left (hp.1.le.trans h₂),min_eq_left hp.1.le]
      ring)
  have hm (z : ℝ) : Measurable (fun w : ℝ → ℝ => fun t => z * w t) :=
    Measurable.of_eval fun t => measurable_const.mul (measurable_pi_apply t)
  exact hi.comp (hm (√(1*(p-0)))⁻¹) (hm (√(1*(1-p)))⁻¹)

theorem zoom_value (B : ℝ → ℝ) (hq : 0 < q) (hlr : l < r) :
    (B r-B l)^2/(r-l) = q * (zoom q l r B 1)^2 := by
  rw [zoom,atTime_eq (right_mem_Icc.mpr zero_le_one),mul_one,add_sub_cancel,
    mul_pow,inv_pow,Real.sq_sqrt (mul_pos hq (sub_pos.mpr hlr)).le]
  field_simp

end OracleCount.HaarRisk
