module
public import Penalised.SumLimit
import Mathlib.Tactic

/-! Tilt-independent random baselines drop out before the secant limit.
Both tilts are evaluated on the same collection of paths. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

theorem MSEBound.diff_div {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} {a b ε t : ℝ} (ht : t ≠ 0)
    (hy : MSEBound μ Y a (ε*t^2/4)) (hz : MSEBound μ Z b (ε*t^2/4)) :
    MSEBound μ (fun ω => (Y ω-Z ω)/t) ((a-b)/t) ε := by
  have hm : MemLp (fun ω => (Y ω-Z ω)/t) 2 μ := by
    simpa only [div_eq_mul_inv,mul_comm,Pi.sub_apply] using
      (hy.1.sub hz.1).const_mul t⁻¹
  refine ⟨hm,?_⟩
  simp_rw [← sub_div,div_pow]
  rw [integral_div,div_le_iff₀ (sq_pos_of_ne_zero ht)]
  have h₁ := (hy.int a).const_mul (2:ℝ)
  have h₂ := (hz.int b).const_mul (2:ℝ)
  have h₃ : Integrable (fun ω => ((Y ω-Z ω)-(a-b))^2) μ :=
    ((hy.1.sub hz.1).sub (memLp_const _)).integrable_sq
  refine (integral_mono h₃ (h₁.add h₂) ?_).trans ?_
  · intro ω
    simp only [Pi.add_apply]
    linarith [sq_nonneg (Y ω-a+(Z ω-b))]
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  linarith [hy.2,hz.2]

def rawSecant {Ω : Type} (f : ℝ → ℝ) (n : ℕ) {k : ℕ} (x : Fin k → ℝ)
    (w c p q : ℝ) (J : ℕ) (P : Fin k → Ω → Path) (ω : Ω) :=
  let R := fun u => rawSum (f ∘ x) (fun i => blockSlope f n (x i) w J) w p u J P ω
  (R q - R 0)/(q*c)

theorem rawSecant_limit {f : ℝ → ℝ} {c p ε : ℝ} {w : ℕ → ℝ}
    (hf : H1Density f) (hc : 0<c) (hp : 0≤p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (he : 0 < ε) :
    ∀ᶠ q : ℝ in 𝓝[≠] 0, ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {P : Fin (gridCount 0 1 (w n) J) → Ω → Path}, (∀ i, HasLaw (P i) wiener μ) →
        iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ →
        MSEBound μ (rawSecant f n (fullGrid (w n) J) (w n) c p q J P)
          (miseConstant f c p) ε := by
  have ht : Tendsto (fun q => (profile f c p q-profile f c p 0)/(q*c))
      (𝓝[≠] 0) (𝓝 (miseConstant f c p)) := by
    simpa only [miseConstant,div_div_eq_mul_div,div_mul_eq_div_div] using
      (zero_slope.mp (profile_deriv hf c hp)).div_const c
  have hd := (ht.sub_const (miseConstant f c p)).pow 2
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
  filter_upwards [full_sum_limit hf hc hp hq hw htol,
    full_sum_limit hf hc hp (by norm_num : |(0:ℝ)| ≤ 1/2) hw htol] with J h1 h2
  filter_upwards [h1,h2] with n hY hZ Ω m μ inst P hP hi
  have h := MSEBound.diff_div hn (hY hP hi) (hZ hP hi)
  unfold rawSecant
  simp only [rawSum_sub]
  exact h.shift (by linarith)

end OracleCount.Penalised.Local
