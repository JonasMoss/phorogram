module
public import Penalised.FastRefreshSwap
import Mathlib.Tactic

/-! A count comparison on two original-sample events suffices for one masked score. Only discrepancies on active samples are charged. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RefreshBound
open Real MeasureTheory Set Filter Topology MarkedBase ProbabilityTheory RefreshNormal RefreshBlind RefreshMask RefreshSwap LongResponse
open scoped Classical

variable {ι : Type} [Fintype ι] {C : (ι → ℝ) → ℝ} {B : ℝ} {live : Finset ι}

structure Readout (C : (ι → ℝ) → ℝ) (live : Finset ι) (B : ℝ) : Prop where
  meas : Measurable C
  bounded : ∀ z, |C z| ≤ B
  local_eq : ∀ x y, (∀ i ∈ live, x i = y i) → C x = C y

variable (M : Mask ι) (S : Shuffle ι)

def active := ⋃ i, M.keep i

def proxy (C : (ι → ℝ) → ℝ) (x : ι → ℝ) :=
  if x ∈ active M then C (moved S x) else C x

theorem proxy_meas (hc : Readout C live B) : Measurable (proxy M S C) :=
  Measurable.ite (MeasurableSet.iUnion M.meas) (hc.meas.comp (preserves S).measurable) hc.meas

omit [Fintype ι] in
theorem proxy_bdd (hc : Readout C live B) (x : ι → ℝ) : |proxy M S C x| ≤ B := by
  unfold proxy
  split <;> exact hc.bounded _

theorem Readout.lp (hc : Readout C live B) : MemLp C 2 (joint ι) :=
  MemLp.of_bound hc.meas.aestronglyMeasurable B (Eventually.of_forall fun x => by
    simpa using hc.bounded x)

theorem proxy_lp (hc : Readout C live B) : MemLp (proxy M S C) 2 (joint ι) :=
  MemLp.of_bound (proxy_meas M S hc).aestronglyMeasurable B (Eventually.of_forall fun x => by
    simpa using proxy_bdd M S hc x)

theorem centered (hc : Readout C live B) (hd : Deletes S M live) :
    (∫ x, proxy M S C x * RefreshMask.total M x ∂joint ι) = 0 := by
  apply cancel_total M (proxy_meas M S hc) (proxy_lp M S hc)
  intro i
  have he : (M.keep i).indicator (proxy M S C) = (M.keep i).indicator (C ∘ moved S) := by
    funext x
    by_cases hx : x ∈ M.keep i
    · have ha : x ∈ active M := mem_iUnion.mpr ⟨i,hx⟩
      simp [hx,proxy,ha]
    simp [hx]
  rw [he]
  exact hd.blind hc.local_eq i

/-- On ordinary samples a block replacement changes the count by at most D.
With a successful prediction there is no change. The tests are only needed
when some score in this group survives. -/
structure Control (C : (ι → ℝ) → ℝ) (D : ℝ) (bad miss : Set (ι → ℝ)) : Prop where
  hbad : MeasurableSet bad
  hmiss : MeasurableSet miss
  size : ∀ x ∈ active M, x ∉ bad → moved S x ∉ bad → |C x - C (moved S x)| ≤ D
  same : ∀ x ∈ active M, x ∉ bad → moved S x ∉ bad → x ∉ miss → moved S x ∉ miss →
    C x = C (moved S x)

def either (S : Shuffle ι) (A : Set (ι → ℝ)) := A ∪ moved S ⁻¹' A

theorem either_bound {A : Set (ι → ℝ)} (ha : MeasurableSet A) :
    MeasurableSet (either S A) ∧ (joint ι).real (either S A) ≤ 2*(joint ι).real A := by
  refine ⟨ha.union ((preserves S).measurable ha),(measureReal_union_le ..).trans_eq ?_⟩
  rw [(preserves S).measureReal_preimage ha.nullMeasurableSet,two_mul]

variable {M S} {D : ℝ} {bad miss : Set (ι → ℝ)}

omit [Fintype ι] in
theorem Control.point (h : Control M S C D bad miss) (hc : Readout C live B) (x : ι → ℝ) :
    (C x - proxy M S C x)^2 ≤
      (either S bad).indicator (fun _ => (2*B)^2) x +
      (either S miss).indicator (fun _ => D^2) x := by
  have hn (A : Set (ι → ℝ)) (r : ℝ) : 0 ≤ A.indicator (fun _ => r^2) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  by_cases hb : x ∈ either S bad
  · rw [indicator_of_mem hb]
    refine le_add_of_le_of_nonneg ?_ (hn ..)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      ((add_le_add (hc.bounded x) (proxy_bdd M S hc x)).trans_eq (two_mul _).symm)) _
  rw [indicator_of_notMem hb,zero_add,proxy]
  split
  next ha =>
    obtain ⟨h₁,h₂⟩ := not_or.mp hb
    by_cases hm : x ∈ either S miss
    · rw [indicator_of_mem hm,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.size x ha h₁ h₂) _
    obtain ⟨h₃,h₄⟩ := not_or.mp hm
    rw [h.same x ha h₁ h₂ h₃ h₄,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact hn ..
  simpa using hn (either S miss) D


theorem Control.moment (h : Control M S C D bad miss) (hc : Readout C live B) :
    (∫ x, (C x - proxy M S C x)^2 ∂joint ι) ≤
      2 * ((joint ι).real bad * (2*B)^2 + (joint ι).real miss * D^2) := by
  obtain ⟨h₁,h₂⟩ := either_bound S h.hbad
  obtain ⟨h₃,h₄⟩ := either_bound S h.hmiss
  have hi := (integrable_const (μ := joint ι) ((2*B)^2)).indicator h₁
  have hj := (integrable_const (μ := joint ι) (D^2)).indicator h₃
  have hk : Integrable (fun x => (C x - proxy M S C x)^2) (joint ι) :=
    (hc.lp.sub (proxy_lp M S hc)).integrable_sq
  have he := integral_mono hk (hi.add hj) (h.point hc)
  rw [integral_add' hi hj,integral_indicator_const _ h₁,integral_indicator_const _ h₃,
    smul_eq_mul,smul_eq_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (2*B)),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg D)]

theorem Control.bound (h : Control M S C D bad miss) (hc : Readout C live B)
    (hd : Deletes S M live) :
    |∫ x, C x * RefreshMask.total M x ∂joint ι| ≤
      2 * √((joint ι).real bad * (2*B)^2 + (joint ι).real miss * D^2) * √(RefreshMask.budget M) := by
  have he := refresh_bound hc.lp (proxy_lp M S hc) (lp_total M) (centered M S hc hd)
  rw [RefreshMask.variance] at he
  refine he.trans ((mul_le_mul_of_nonneg_right (sqrt_le_sqrt (h.moment hc))
    (sqrt_nonneg _)).trans_eq ?_)
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_mul_mul_comm,← sq,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),mul_assoc]

end OracleCount.Penalised.Extreme.Fast.RefreshBound
