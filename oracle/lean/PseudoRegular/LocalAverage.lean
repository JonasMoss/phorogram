module

public import PseudoRegular.StageD
public import Budget.OrderPlace
import Mathlib.Tactic

/-! # Lower bound for run block means with two prices

Following Budget.OrderPrices, allow both the local price and mesh to vary.
The block price eventually stabilizes at almost every point. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk Budget

variable {T : ℕ} {f g τ : ℝ → ℝ}

/-- The lowest price attained in the closed block. -/
def localPrice (u v s t : ℝ) (N J : ℕ) :=
  lowPrice (placePrice u v s t) ((J:ℝ)/N) (((J:ℝ)+1)/N)

theorem localPrice_mem (u v s t : ℝ) (N J : ℕ) :
    localPrice u v s t N J = s ∨ localPrice u v s t N J = t := by
  let I := Icc ((J:ℝ)/N) (((J:ℝ)+1)/N)
  have hi : I.Nonempty := nonempty_Icc.mpr (by gcongr; linarith)
  have h : placePrice u v s t '' I ⊆ {s,t} := by
    rintro _ ⟨x,_,rfl⟩
    by_cases hx : x ∈ Ico u v
    · simp [placePrice_in hx]
    · simp [placePrice_out hx]
  have hfin : (placePrice u v s t '' I).Finite := (finite_singleton t |>.insert s).subset h
  simpa only [mem_insert_iff,mem_singleton_iff,localPrice,lowPrice,I] using h (hfin.isCompact.sInf_mem (hi.image _))

private theorem mixed_limit {M : ℝ} (hP : PriceFn τ M) (hD : Dens f g) (hT : 0 < T) (k : ℝ → ℕ) (hk : ∀ r, 0 < k r)
    {θ : ℕ → ℕ → ℝ} (h0 : ∀ n J, 0 ≤ θ n J) (hM : ∀ n J, θ n J ≤ M)
    (hθ : ∀ᵐ x ∂unitVol, ∀ᶠ n : ℕ in atTop, θ n ⌊(blocks T n:ℝ) * x⌋₊ = τ x) :
    Tendsto (fun n : ℕ => (∑ J ∈ Finset.range (blocks T n),
      ∫ X, blockU (θ n J) f X (blocks T n) (T*k (θ n J)) J ∂iidLaw (densLaw f) n) / blocks T n) atTop
        (𝓝 (∫ x in (0:ℝ)..1, runRisk (τ x) |g x| (f x) (1/(k (τ x))) (T*k (τ x)))) := by
  let V (n J : ℕ) : ℝ := ∫ X, blockU (θ n J) f X (blocks T n) (T*k (θ n J)) J ∂iidLaw (densLaw f) n
  have hN (n : ℕ) : 0 < blocks T (n+1) := blocks_pos hT n.succ_pos
  have hf : Integrable f unitVol :=
    ((hD.cont.intervalIntegrable 0 1).1 : IntegrableOn f (Ioc 0 1) volume)
  have hg : Integrable (fun x => g x ^ 2) unitVol :=
    ((hD.sq 0 1).1 : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume)
  have hG : ∫ x, ((T:ℝ)^3 * g x ^ 2 + f x + M) ∂unitVol =
      (T:ℝ)^3 * (∫ x in (0:ℝ)..1, g x ^ 2) + 1 + M := by
    have h1 := hD.mass
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [integral_add (f := fun x => (T:ℝ)^3 * g x ^ 2 + f x) ((hg.const_mul _).add hf)
      (integrable_const M), unit_const,
      integral_add (hg.const_mul _) hf, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
    exact congrArg (· + M) (congrArg _ h1)
  have h := pratt (μ := unitVol) (φ := fun n x => V (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊)
    (G := fun n x => oneBin f g (blocks T (n+1)) (n+1) ⌊(blocks T (n+1):ℝ) * x⌋₊ + M)
    (φ' := fun x => runRisk (τ x) |g x| (f x) (1/(k (τ x))) (T*k (τ x)))
    (G' := fun x => (T:ℝ)^3 * g x ^ 2 + f x + M)
    (fun n => (step_measurable _ _).aestronglyMeasurable)
    (fun n => (step_integrable _ _).add (integrable_const M))
    (((hg.const_mul _).add hf).add (integrable_const M))
    (fun n => ae_of_all _ fun x => integral_nonneg fun X => blockU_nonneg (h0 _ _) _ _ _ _ _)
    (fun n => (ae_hasDeriv hD).mono fun x hx =>
      (integral_blockU_le (h0 _ _) hD n.succ_pos (Nat.mul_pos hT (hk _)) (floor_lt hx.1 (hN n))).trans
        (add_le_add le_rfl (hM _ _)))
    (by
      filter_upwards [ae_hasDeriv hD, hθ] with x hx h1
      have h3 : Tendsto (fun n => V n ⌊(blocks T n:ℝ) * x⌋₊) atTop
          (𝓝 (runRisk (τ x) |g x| (f x) (1/(k (τ x))) (T*k (τ x)))) := by
        refine (blockU_limit_at (hP.nonneg x) hD hT (hk _) hx.1 hx.2.1).congr' ?_
        filter_upwards [h1] with n h2
        simp only [V, h2]
      exact h3.comp (tendsto_add_atTop_nat 1))
    ((ae_hasDeriv hD).mono fun x hx =>
      ((oneBin_tendsto hD hT hx.1 hx.2.2).add_const M).comp
        (tendsto_add_atTop_nat 1)) (by
      rw [hG]
      simp only [fun n => integral_add (step_integrable (oneBin f g (blocks T (n+1)) (n+1))
        (blocks T (n+1))) (integrable_const M), unit_const,
        fun n => oneBin_integral hD (hN n) (n+1)]
      exact ((((scale_cube_tendsto hT).mul_const _).add_const 1).add_const M).comp
        (tendsto_add_atTop_nat 1))
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  exact SharpRisk.step_integral (V (n+1)) (hN n)

private theorem mixed_ge {M : ℝ} (hP : PriceFn τ M) (hD : Dens f g) (hT : 0 < T) (k : ℝ → ℕ) (hk : ∀ r, 0 < k r) :
    ∫ x in (0:ℝ)..1, runD f g (τ x) x ≤
      (∫ x in (0:ℝ)..1, runRisk (τ x) |g x| (f x) (1/(k (τ x))) (T*k (τ x))) / T := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  rw [le_div_iff₀ hT', run_unit_integral, run_unit_integral, ← integral_mul_const]
  refine integral_mono ((hP.int _ fun s hs => runD_integrable hD hs).mul_const _)
    (hP.int (fun s x => runRisk s |g x| (f x) (1/(k s)) (T*k s)) fun s hs =>
      ((run_major hD s).const_mul (T:ℝ)).mono' (riskU_aemeas hD s _ _).aestronglyMeasurable
        (ae_of_all _ (riskU_le hD hs (hk s) T))) fun x => ?_
  have hk' : (0:ℝ) < k (τ x) := by exact_mod_cast hk (τ x)
  refine le_of_eq_of_le ?_ (runRisk_ge (hP.nonneg x) (abs_nonneg (g x)) (hD.nonneg x)
    (one_div_pos.mpr hk') (Nat.mul_pos hT (hk _)))
  rw [runD]; push_cast; field_simp

theorem local_average (hD : Dens f g) (u v : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {T : ℕ} (hT : 0 < T) (k : ℝ → ℕ) (hk : ∀ r, 0 < k r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∫ x, runD f g (placePrice u v s t x) x ∂unitVol) - ε ≤
      (∑ J ∈ Finset.range (blocks T n), ∫ X, blockU (localPrice u v s t (blocks T n) J)
        f X (blocks T n) (T*k (localPrice u v s t (blocks T n) J)) J ∂iidLaw (densLaw f) n) /
      scale n := by
  have hP := placePrice_fn hs ht u v
  let θ := fun n J => localPrice u v s t (blocks T n) J
  have hθ : ∀ᵐ x ∂unitVol, ∀ᶠ n : ℕ in atTop,
      θ n ⌊(blocks T n:ℝ) * x⌋₊ = placePrice u v s t x := by
    simpa only [θ,localPrice,sub_zero,add_zero] using
      lowPrice_limit hP hT (κ := fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
  have h := (blocks_ratio T).mul (mixed_limit (θ := θ) hP hD hT k hk
    (fun _ _ => lowPrice_nonneg hP _ _) (fun _ _ => lowPrice_max hP _ _) hθ)
  rw [one_div_mul_eq_div] at h
  have hle := mixed_ge hP hD hT k hk
  rw [run_unit_integral] at hle
  filter_upwards [h.eventually_const_lt ((sub_lt_self _ he).trans_le hle),
    eventually_gt_atTop 0] with n hn hn'
  have : (blocks T n : ℝ) ≠ 0 := by exact_mod_cast (blocks_pos hT hn').ne'
  refine hn.le.trans_eq ?_
  exact (show ∀ b : ℝ, (blocks T n : ℝ) / scale n * (b / blocks T n) = b / scale n from
    fun b => by field_simp) _

end OracleCount.PseudoRegular
