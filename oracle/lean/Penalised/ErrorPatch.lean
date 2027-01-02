module
public import Penalised.SumSecant
import Mathlib.Tactic

/-! Integrated differentiation and the two-sided Brownian secant on a patch. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {a b p : ℝ} {f : ℝ → ℝ}

def patchLoss (f : ℝ → ℝ) (a b c p : ℝ) :=
  ∫ x in Ioc a b, f x * lossConstant (localSlope f c x) p

theorem patch_deriv (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1) (c : ℝ) (hp : 0 ≤ p) :
    HasDerivAt (patchLimit f a b c p) (patchLoss f a b c p) 0 := by
  let F := fun q x => f x * Local.H (localSlope f c x) p q
  let D := fun q x => (F q x - F 0 x) / q
  let B := fun x => f x * Local.slopeCap (localSlope f c x) p
  have hB : IntegrableOn B (Ioc a b) := by
    apply IntegrableOn.mono_set _ (Ioc_subset_Ioc ha hb)
    apply weighted_int hf c (F := fun a => Local.slopeCap a p)
      (by unfold Local.slopeCap; fun_prop) (K := p+3600*Local.V)
    intro a
    rw [Real.norm_of_nonneg (Local.slopeCap_nonneg a hp)]
    unfold Local.slopeCap
    linarith
  have hq : ∀ᶠ q : ℝ in 𝓝[≠] 0, |q| ≤ 1/4 :=
    ((continuous_abs.continuousAt.tendsto.eventually_lt_const
      (show |(0:ℝ)| < 1/4 by norm_num)).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  have hi (q : ℝ) (h : |q| ≤ 1/4) : IntegrableOn (F q) (Ioc a b) :=
    (profile_int hf c hp (by linarith)).mono_set (Ioc_subset_Ioc ha hb)
  have hz := hi 0 (by norm_num)
  apply Local.zero_slope.mpr
  unfold patchLoss
  apply Tendsto.congr' (f₁ := fun q => ∫ x in Ioc a b, D q x)
  · filter_upwards [hq] with q h
    unfold D
    rw [integral_div,integral_sub (hi q h) hz]
    rfl
  apply tendsto_integral_filter_of_dominated_convergence B _ _ hB
  · filter_upwards with x
    exact Local.zero_slope.mp (((Local.brownian_deriv (localSlope f c x) hp).2).const_mul (f x))
  · filter_upwards [hq] with q h
    exact (((hi q h).sub hz).div_const q).aestronglyMeasurable
  · filter_upwards [hq] with q h
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hn := hf.nonneg x (Icc_subset_Icc ha hb (Ioc_subset_Icc_self hx))
    unfold D F B
    rw [← mul_sub,mul_div_assoc,norm_mul,Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (Local.H_slope_bound _ hp h) hn

theorem patch_secant_limit {f : ℝ → ℝ} {c p ε : ℝ} {w : ℕ → ℝ}
    (hf : H1Density f) (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0<c) (hp : 0≤p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (he : 0 < ε) :
    ∀ᶠ q : ℝ in 𝓝[≠] 0, ∀ᶠ J : ℕ in atTop,
      ∀ {k : ℕ → ℕ} {x : (n : ℕ) → Fin (k n) → ℝ}, CoversPatch a b w J x →
      ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {P : Fin (k n) → Ω → Path}, (∀ i, HasLaw (P i) wiener μ) →
        iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ →
        MSEBound μ (rawSecant f n (x n) (w n) c p q J P)
          (patchLoss f a b c p / c) ε := by
  have ht : Tendsto (fun q => (patchLimit f a b c p q-patchLimit f a b c p 0)/(q*c))
      (𝓝[≠] 0) (𝓝 (patchLoss f a b c p / c)) := by
    simpa only [div_div_eq_mul_div,div_mul_eq_div_div] using
      (zero_slope.mp (patch_deriv hf ha hb c hp)).div_const c
  have hd := (ht.sub_const (patchLoss f a b c p / c)).pow 2
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0)] at hd
  have hsmall : ∀ᶠ q : ℝ in 𝓝[≠] 0, |q| ≤ 1/2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : -(1/2:ℝ) < 0) (by norm_num : (0:ℝ)<1/2))] with q h
    exact (abs_lt.mpr h).le
  filter_upwards [self_mem_nhdsWithin,hsmall,hd.eventually_lt_const (by positivity : 0 < ε/4)]
    with q hne hq hd'
  change q ≠ 0 at hne
  have hn := mul_ne_zero hne hc.ne'
  have htol : 0 < ε/4*(q*c)^2/4 := by have := sq_pos_of_ne_zero hn; positivity
  filter_upwards [optimized_sum_limit hf ha hb hc hp hq hw htol,
    optimized_sum_limit hf ha hb hc hp (by norm_num : |(0:ℝ)| ≤ 1/2) hw htol] with J h1 h2 k x hx
  filter_upwards [h1 hx,h2 hx] with n hY hZ Ω m μ inst P hP hi
  have h := MSEBound.diff_div hn (hY hP hi) (hZ hP hi)
  unfold rawSecant
  simp only [rawSum_sub]
  exact h.shift (by linarith)

end OracleCount.Penalised.Local
