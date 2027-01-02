module
public import Penalised.EmpInf
public import Penalised.H1Profile
public import Penalised.EmpiricalCell
import Mathlib.Tactic

/-! Transfer of convergence in probability from tilted values to realised loss
on varying sample spaces. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]

/-- A set is eventual when the probability of its complement tends to zero. -/
def probFilter : Filter (Σ n, Ω n) where
  sets := {s | Tendsto (fun n => (μ n).real {x | (⟨n,x⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp [Measure.real]
  sets_of_superset := by
    intro s t h hst
    change Tendsto (fun n => (μ n).real {x | (⟨n,x⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0) at h
    exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono (s₂ := {x | (⟨n,x⟩ : Σ n, Ω n) ∉ s}) (fun _ hx h' => hx (hst h'))) h
  inter_sets := by
    intro s t hs ht
    change Tendsto (fun n => (μ n).real {x | (⟨n,x⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0) at hs
    change Tendsto (fun n => (μ n).real {x | (⟨n,x⟩ : Σ n, Ω n) ∉ t}) atTop (𝓝 0) at ht
    have h := hs.add ht
    rw [zero_add] at h
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    exact fun _ hx => or_iff_not_imp_left.mpr fun h₁ h₂ => hx ⟨not_not.mp h₁,h₂⟩

theorem probFilter_ae {P : (n : ℕ) → Ω n → Prop}
    (h : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, P n x) :
    ∀ᶠ z in probFilter μ, P z.1 z.2 := by
  change Tendsto (fun n => (μ n).real {x | ¬P n x}) atTop (𝓝 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  exact ((measureReal_eq_zero_iff).mpr (ae_iff.mp hn)).symm

theorem probFilter_fst : Tendsto Sigma.fst (probFilter μ) atTop := by
  apply tendsto_atTop.2
  intro a
  exact probFilter_ae μ (P := fun n _ => a ≤ n)
    ((eventually_ge_atTop a).mono fun _ h => ae_of_all _ fun _ => h)

def ConvergesProb (L : ∀ n, Ω n → ℝ) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (μ n).real {x | ε ≤ |L n x - c|}) atTop (𝓝 0)

theorem convergesProb_iff (L : ∀ n, Ω n → ℝ) (c : ℝ) :
    ConvergesProb μ L c ↔ Tendsto (fun z => L z.1 z.2) (probFilter μ) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  unfold ConvergesProb
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro _
  change _ ↔ Tendsto (fun n => (μ n).real {x | ¬dist (L n x) c < ε}) atTop (𝓝 0)
  simp only [Real.dist_eq,not_lt]

theorem secant_prob {F : (n : ℕ) → ℝ → Ω n → ℝ} {L : ∀ n, Ω n → ℝ}
    {H : ℝ → ℝ} {c : ℝ} {d : ℕ → ℝ}
    (hF : ∀ q : ℝ, |q| ≤ 1/4 → ConvergesProb μ (fun n => F n q) (H q))
    (hH : HasDerivAt H c 0) (hd : Tendsto d atTop (𝓝 0))
    (hL : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, ∀ q, F n q x ≤ F n 0 x + d n + q * L n x) :
    ConvergesProb μ L c := by
  rw [convergesProb_iff]
  simp_rw [convergesProb_iff] at hF
  have hs : Tendsto (fun q => (H q - H 0) / q) (𝓝[≠] 0) (𝓝 c) := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hH
    simpa only [zero_add,smul_eq_mul,div_eq_inv_mul] using hH
  have small : ∀ᶠ q : ℝ in 𝓝 0, |q| ≤ 1/4 :=
    (continuous_abs.continuousAt.tendsto.eventually_lt_const
      (show |(0:ℝ)| < 1/4 by norm_num)).mono fun _ h => h.le
  have ht (q : ℝ) (hq : |q| ≤ 1/4) :
      Tendsto (fun z => F z.1 q z.2 - F z.1 0 z.2 - d z.1) (probFilter μ) (𝓝 (H q - H 0)) := by
    simpa only [Function.comp_def,sub_zero] using
      ((hF q hq).sub (hF 0 (by norm_num))).sub (hd.comp (probFilter_fst μ))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    have hq : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
    obtain ⟨q, hp, hb, h⟩ := (hq.and ((small.filter_mono nhdsWithin_le_nhds).and
      ((hs.mono_left (nhdsGT_le_nhdsNE 0)).eventually_const_lt hx))).exists
    filter_upwards [(ht q hb).eventually_const_lt ((lt_div_iff₀ hp).mp h),probFilter_ae μ hL]
      with z hz hL'
    exact (mul_lt_mul_iff_left₀ hp).mp (show x*q < L z.1 z.2*q by linarith [hL' q])
  · intro x hx
    have hq : ∀ᶠ q : ℝ in 𝓝[<] 0, q < 0 := self_mem_nhdsWithin
    obtain ⟨q, hp, hb, h⟩ := (hq.and ((small.filter_mono nhdsWithin_le_nhds).and
      ((hs.mono_left (nhdsLT_le_nhdsNE 0)).eventually_lt_const hx))).exists
    filter_upwards [(ht q hb).eventually_const_lt ((div_lt_iff_of_neg hp).mp h),probFilter_ae μ hL]
      with z hz hL'
    exact (mul_lt_mul_iff_left₀ (neg_pos.mpr hp)).mp
      (show L z.1 z.2*(-q) < x*(-q) by linarith [hL' q])

private theorem trunc_bound {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {L : α → ℝ} {M : ℝ} (h : RiskBounds ν L M M)
    (c : ℝ) {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) :
    (∫ x, |L x - c| ∂ν) ≤ ε + ν.real {x | ε ≤ |L x - c|} * R + (2*M+2*c^2)/R := by
  let s := toMeasurable ν {x | ε ≤ |L x - c|}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hi : Integrable (s.indicator fun _ => R) ν := (integrable_const _).indicator hs
  have hj : Integrable (fun x => 2*L x^2 + 2*c^2) ν :=
    (h.int_sq.const_mul 2).add (integrable_const _)
  have hk := integral_mono ((h.int.sub (integrable_const c)).abs)
    (((integrable_const ε).add hi).add (hj.div_const R))
  simp only [Pi.add_apply, Pi.sub_apply] at hk
  refine (hk ?_).trans ?_
  · intro x
    simp only [Pi.add_apply]
    have hn : 0 ≤ (2 * L x^2 + 2*c^2)/R := by positivity
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      by_cases hd : |L x - c| ≤ R
      · linarith
      have hd' : |L x - c| ≤ (2 * L x^2 + 2*c^2)/R := by
        rw [le_div_iff₀ hr]
        nlinarith [sq_abs (L x - c),sq_nonneg (L x + c)]
      linarith
    · rw [indicator_of_notMem hx]
      have he' : |L x - c| < ε :=
        lt_of_not_ge fun hw => hx (subset_toMeasurable ν {x | ε ≤ |L x - c|} hw)
      linarith
  · have hi' : Integrable (fun x => ε + s.indicator (fun _ => R) x) ν := (integrable_const _).add hi
    rw [integral_add hi' (hj.div_const R),
      integral_add (integrable_const ε) hi, integral_indicator_const _ hs, integral_div,
      integral_add (h.int_sq.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, integral_const, probReal_univ, one_smul, one_smul,smul_eq_mul]
    have eq : ν.real s = ν.real {x | ε ≤ |L x - c|} := by
      simp [s,Measure.real]
    rw [eq]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith [h.second]) hr.le)

theorem l1_of_prob {L : ∀ n, Ω n → ℝ} {c M : ℝ} (hm : 0 ≤ M)
    (h : ∀ᶠ n in atTop, RiskBounds (μ n) (L n) M M) (hc : ConvergesProb μ L c) :
    Tendsto (fun n => ∫ x, |L n x - c| ∂μ n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le (integral_nonneg fun _ => abs_nonneg _)
  intro b hb
  let R := (2*M+2*c^2+1)/(b/3)
  have hr : 0 < R := by unfold R; positivity
  have hu : (2*M+2*c^2)/R < b/3 := by
    rw [div_lt_iff₀ hr, mul_comm (b/3)]
    unfold R
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  have ht := (hc (b/3) (by positivity)).mul_const R
  rw [zero_mul] at ht
  filter_upwards [h, ht.eventually_lt_const (by positivity : 0 < b/3)] with n hn ht'
  exact (trunc_bound hn c (by positivity : 0 < b/3) hr).trans_lt (by linarith)

/-- Convergence of the random centred tilted values implies convergence of the
scaled realised ISE in probability and in L¹, for every measurable-loss near fit. -/
theorem h1_loss_of_tilt_prob {f : ℝ → ℝ} (hf : H1Density f)
    {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) {w δ : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 c))
    (hd : Tendsto (fun n => w n * δ n) atTop (𝓝 0))
    (hd' : ∀ᶠ n in atTop, 0 ≤ δ n)
    (fit : ∀ n : ℕ, (Fin n → ℝ) → Bins)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (fun X => histLoss f X (fit n X))
      (iidLaw (densLaw f) n))
    (hfit : ∀ᶠ n in atTop, ∀ᵐ X ∂iidLaw (densLaw f) n,
      NearMax (w n) (δ n) (lsScore X p) (fit n X))
    (ht : ∀ q : ℝ, |q| ≤ 1/4 → ConvergesProb (iidLaw (densLaw f))
      (fun n X => w n * (empiricalBase f X + empValue f (w n) p q X)) (profile f c p q)) :
    ConvergesProb (iidLaw (densLaw f))
      (fun n => scaledLoss f (fit n) ((n:ℝ)^(2/3:ℝ))) (miseConstant f c p) ∧
    Tendsto (fun n => ∫ X, |scaledLoss f (fit n) ((n:ℝ)^(2/3:ℝ)) X - miseConstant f c p|
      ∂iidLaw (densLaw f) n) atTop (𝓝 0) := by
  have := hf.prob
  have hμ : ∀ n, IsProbabilityMeasure (iidLaw (densLaw f) n) := by
    intro n; unfold iidLaw; infer_instance
  let P := iidLaw (densLaw f)
  have hw' := width_window hc zero_lt_one hw
  have hs : ConvergesProb P (fun n X => w n * (n * histLoss f X (fit n X)))
      (profileLoss f c p) := by
    apply secant_prob P (F := fun n q X =>
      w n * (empiricalBase f X + empValue f (w n) p q X)) ht (profile_deriv hf c hp) hd
    filter_upwards [hw', hfit] with n hn hn'
    filter_upwards [hn'] with X hX q
    exact (mul_le_mul_of_nonneg_left
      (add_le_add_right (empValue_secant hf hn.2.1 hX q) (empiricalBase f X)) hn.2.1.le).trans
        (le_of_eq (by ring))
  have hprob : ConvergesProb P (fun n => scaledLoss f (fit n) ((n:ℝ)^(2/3:ℝ)))
      (miseConstant f c p) := by
    rw [convergesProb_iff] at hs ⊢
    apply (hs.div (hw.comp (probFilter_fst P)) hc.ne').congr'
    refine probFilter_ae P (P := fun n X =>
      w n * (n * histLoss f X (fit n X)) / ((n:ℝ)^(1/3:ℝ) * w n) =
      scaledLoss f (fit n) ((n:ℝ)^(2/3:ℝ)) X) ?_
    filter_upwards [hw'] with n hn
    filter_upwards with X
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by linarith [hn.1])
    change w n * (n * histLoss f X (fit n X)) / ((n:ℝ)^(1/3:ℝ) * w n) =
      (n:ℝ)^(2/3:ℝ) * histLoss f X (fit n X)
    have heq : (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) = n := by
      rw [← Real.rpow_add hn', show (2/3:ℝ)+1/3 = 1 by norm_num, Real.rpow_one]
    rw [div_eq_iff (mul_pos (by positivity) hn.2.1).ne']
    linear_combination -w n * histLoss f X (fit n X) * heq
  refine ⟨hprob,?_⟩
  obtain ⟨M,hM,hR⟩ := h1_expected_rate hf hc hw (T := p+1) (by positivity)
  apply l1_of_prob P hM _ hprob
  filter_upwards [hR,hm,hfit,hd',hd.eventually_lt_const zero_lt_one] with n hn hm' hf' hd0 hd1
  exact hn p (δ n) hp hd0 (by linarith) _ hm' hf'

end OracleCount.Penalised
