module

public import Information.DuoNoise
public import SharpRisk.BlockCounts
public import SharpRisk.Weak
import Mathlib.Tactic
import Mathlib.Probability.CentralLimitTheorem

@[expose] public section

/-! # The mean maximum of sums of independent blocks of noise -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace OracleCount.Information
open SharpRisk
variable {ν L : ℕ}

/-- Largest coordinate. -/
def top (x : Fin (ν+1) → ℝ) : ℝ := univ.sup' univ_nonempty x

/-- Mean maximum of ν+1 independent standard normal variables. -/
def emax (ν : ℕ) : ℝ := ∫ g : ℕ → ℝ, top (fun i : Fin (ν+1) => g i) ∂gaussLaw

theorem le_top (x : Fin (ν+1) → ℝ) (i : Fin (ν+1)) : x i ≤ top x := le_sup' x (mem_univ i)

theorem top_le {x : Fin (ν+1) → ℝ} {c : ℝ} (h : ∀ i, x i ≤ c) : top x ≤ c :=
  sup'_le _ _ fun i _ => h i

theorem top_smul (x : Fin (ν+1) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    top (fun i => c * x i) = c * top x := by
  refine le_antisymm (top_le fun i => mul_le_mul_of_nonneg_left (le_top x i) hc) ?_
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (ν+1))) x
  rw [top, hi]
  exact le_top (fun i => c * x i) i

theorem top_continuous : Continuous (top (ν := ν)) :=
  Continuous.finset_sup'_apply _ fun i _ => continuous_apply i

theorem abs_top_le (x : Fin (ν+1) → ℝ) : |top x| ≤ ∑ i, |x i| := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (ν+1))) x
  rw [top, hi]
  exact single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ i)

theorem top_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Fin (ν+1) → ℝ}
    (h : ∀ i, Integrable (fun ω => X ω i) μ) : Integrable (fun ω => top (X ω)) μ := by
  have hm : AEMeasurable X μ := aemeasurable_pi_iff.mpr fun i => (h i).aemeasurable
  exact (integrable_finsetSum univ fun i _ => (h i).abs).mono'
    (top_continuous.measurable.comp_aemeasurable hm).aestronglyMeasurable
    (ae_of_all _ fun ω => abs_top_le _)

/-- Law of one block. -/
abbrev blockLaw (L : ℕ) : Measure (Fin L → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
abbrev seqLaw (L : ℕ) : Measure (ℕ → Fin L → ℝ) := Measure.infinitePi fun _ => blockLaw L

theorem seqLaw_eq {τ : ℕ → Fin L → ℕ} (hτ : Function.Injective fun p : ℕ × Fin L => τ p.1 p.2) :
    gaussLaw.map (fun g m l => g (τ m l)) = seqLaw L := by
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1) hτ
  have h2 := Measure.infinitePi_map_curry (ι := ℕ) (κ := Fin L) (X := ℝ)
    (μ := fun _ _ => gaussianReal 0 1)
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop)] at h2
  exact h2

theorem blockLaw_eq : gaussLaw.map (fun g (l : Fin L) => g l) = blockLaw L :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1)
    Fin.val_injective

theorem limit_law {s : ℝ} (hs : 0 ≤ s) :
    gaussLaw.map (limitVec s (ν+1)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin (ν+1))) (s • (1 : Matrix _ _ ℝ)) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [limitVec_charFun hs, charFun_multivariateGaussian (Matrix.PosSemidef.one.smul hs)]
  congr 1
  simp [Matrix.smul_mulVec, dotProduct, pow_two, mul_sum]
  ring_nf

/-- The central limit theorem for the mean maximum. -/
theorem clt_top {V : (Fin L → ℝ) → Fin (ν+1) → ℝ} (hV : ∀ i, Measurable fun x => V x i)
    (hN : ∀ i, Nice fun g => V (fun l => g l) i)
    (h0 : ∀ i, ∫ g : ℕ → ℝ, V (fun l => g l) i ∂gaussLaw = 0) {s : ℝ} (hs : 0 ≤ s)
    (hc : ∀ i j, ∫ g : ℕ → ℝ, V (fun l => g l) i * V (fun l => g l) j ∂gaussLaw =
      if i = j then s else 0)
    {τ : ℕ → ℕ → Fin L → ℕ} (hτ : ∀ M, Function.Injective fun p : ℕ × Fin L => τ M p.1 p.2) :
    Tendsto (fun M : ℕ => ∫ g : ℕ → ℝ, (√M)⁻¹ * top (fun i => ∑ m ∈ range M,
      V (fun l => g (τ M m l)) i) ∂gaussLaw) atTop (𝓝 (√s * emax ν)) := by
  have hr : Measurable fun (g : ℕ → ℝ) (l : Fin L) => g l := by fun_prop
  have tr {F : (Fin L → ℝ) → ℝ} (hF : Measurable F) :
      ∫ x, F x ∂blockLaw L = ∫ g : ℕ → ℝ, F (fun l => g l) ∂gaussLaw := by
    rw [← blockLaw_eq, integral_map hr.aemeasurable hF.aestronglyMeasurable]
  have hL2 (i) : MemLp (fun x => V x i) 2 (blockLaw L) := by
    rw [← blockLaw_eq, memLp_map_measure_iff (hV i).aestronglyMeasurable hr.aemeasurable]
    exact_mod_cast hN i 2 two_ne_zero
  let X (m : ℕ) (ω : ℕ → Fin L → ℝ) : EuclideanSpace ℝ (Fin (ν+1)) := WithLp.toLp 2 (V (ω m))
  have hVm : Measurable fun x => (WithLp.toLp 2 (V x) : EuclideanSpace ℝ (Fin (ν+1))) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 hV)
  have hX (m) : Measurable (X m) := hVm.comp (measurable_pi_apply m)
  have ev (m : ℕ) : (seqLaw L).map (fun ω => ω m) = blockLaw L := Measure.infinitePi_map_eval _ m
  have tr2 (m : ℕ) {F : (Fin L → ℝ) → ℝ} (hF : Measurable F) :
      ∫ ω, F (ω m) ∂seqLaw L = ∫ x, F x ∂blockLaw L := by
    rw [← ev m, integral_map (measurable_pi_apply m).aemeasurable hF.aestronglyMeasurable]
  have hXi (m i) : MemLp (fun ω => X m ω i) 2 (seqLaw L) := by
    have := hL2 i
    rw [← ev m] at this
    exact this.comp_of_map (measurable_pi_apply m).aemeasurable
  have hX2 (m) : MemLp (X m) 2 (seqLaw L) := MemLp.of_eval_piLp (hXi m)
  have m0 (m i) : ∫ ω, X m ω i ∂seqLaw L = 0 := by
    have := tr2 m (hV i)
    rw [tr (hV i), h0] at this
    exact this
  have m2 (m i j) : ∫ ω, X m ω i * X m ω j ∂seqLaw L = if i = j then s else 0 := by
    have := tr2 m ((hV i).mul (hV j))
    rw [tr ((hV i).mul (hV j)), ← hc i j] at *
    exact this
  have hind : iIndepFun X (seqLaw L) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => blockLaw L)
      (X := fun _ x => (WithLp.toLp 2 (V x) : EuclideanSpace ℝ (Fin (ν+1)))) fun _ => hVm
  have hid (m : ℕ) : IdentDistrib (X m) (X 0) (seqLaw L) (seqLaw L) := by
    refine ⟨(hX m).aemeasurable, (hX 0).aemeasurable, ?_⟩
    have e (m) : (seqLaw L).map (X m) = (blockLaw L).map
        (fun x => (WithLp.toLp 2 (V x) : EuclideanSpace ℝ (Fin (ν+1)))) := by
      rw [← ev m, Measure.map_map hVm (measurable_pi_apply m)]; rfl
    rw [e, e]
  have hY : HasLaw (limitVec s (ν+1))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (ν+1))) (s • (1 : Matrix _ _ ℝ)))
      gaussLaw := ⟨(limitVec_measurable _ _).aemeasurable, limit_law hs⟩
  have hclt := (tendstoInDistribution_inv_sqrt_smul_sum hY
    (by
      ext i
      rw [eval_integral_piLp fun i => (hXi 0 i).integrable (by norm_num)]
      exact m0 0 i)
    (fun i j => by
      rw [covariance_eq_sub (hXi 0 i) (hXi 0 j), m0, m0]
      have := m2 0 i j
      simp only [Pi.mul_apply, mul_zero, sub_zero, this, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one])
    (hX2 0) hind hid).tendsto
  let Z (M : ℕ) (ω : ℕ → Fin L → ℝ) : EuclideanSpace ℝ (Fin (ν+1)) :=
    (√M)⁻¹ • ∑ k ∈ range M, X k ω
  have hZ (M) : Measurable (Z M) := by
    have h := Finset.measurable_sum (range M) fun k _ => hX k
    exact h.const_smul ((√(M:ℝ))⁻¹)
  let φ (v : EuclideanSpace ℝ (Fin (ν+1))) : ℝ := top (fun i => v i)
  let S (v : EuclideanSpace ℝ (Fin (ν+1))) : ℝ := ∑ i, v i ^ 2
  have hφ : Continuous φ := top_continuous.comp (by fun_prop)
  have hS : Continuous S := by unfold S; fun_prop
  have hS0 (v) : 0 ≤ S v := sum_nonneg fun _ _ => sq_nonneg _
  have hb (v) : |φ v| ≤ (ν+1) + S v := by
    refine (abs_top_le _).trans ?_
    calc ∑ i, |v i| ≤ ∑ i, (1 + v i ^ 2) :=
          sum_le_sum fun i _ => by nlinarith [sq_nonneg (|v i| - 1), sq_abs (v i), abs_nonneg (v i)]
      _ = _ := by simp [sum_add_distrib, S]
  have hZi (M i) : MemLp (fun ω => Z M ω i) 2 (seqLaw L) := by
    have : (fun ω => Z M ω i) = fun ω => (√M)⁻¹ * ∑ k ∈ range M, X k ω i := by
      ext ω; simp [Z]
    rw [this]
    exact (memLp_finsetSum _ fun k _ => hXi k i).const_mul _
  have hSi (M) : Integrable (fun ω => S (Z M ω)) (seqLaw L) :=
    integrable_finsetSum _ fun i _ => (hZi M i).integrable_sq
  have hSe (M : ℕ) (hM : 0 < M) : ∫ ω, S (Z M ω) ∂seqLaw L = (ν+1)*s := by
    unfold S
    rw [integral_finsetSum _ fun i _ => (hZi M i).integrable_sq]
    have hvv (i : Fin (ν+1)) : ∫ ω, Z M ω i ^ 2 ∂seqLaw L = s := by
      have hv : Var[∑ k ∈ range M, fun ω => X k ω i; seqLaw L] = M*s := by
        rw [IndepFun.variance_sum (fun k _ => hXi k i) fun a _ b _ hab =>
          (hind.indepFun hab).comp (φ := fun v : EuclideanSpace ℝ (Fin (ν+1)) => v i)
            (ψ := fun v : EuclideanSpace ℝ (Fin (ν+1)) => v i) (by fun_prop) (by fun_prop)]
        rw [sum_congr rfl fun k _ => (by
          rw [variance_of_integral_eq_zero (hXi k i).aemeasurable (m0 k i)]
          have := m2 k i i
          simpa [pow_two] using this : Var[fun ω => X k ω i; seqLaw L] = s)]
        simp
      have he : ∫ ω, (∑ k ∈ range M, X k ω i) ∂seqLaw L = 0 := by
        rw [integral_finsetSum _ fun k _ => (hXi k i).integrable (by norm_num)]
        exact sum_eq_zero fun k _ => m0 k i
      rw [variance_of_integral_eq_zero (memLp_finsetSum' _ fun k _ => hXi k i).aemeasurable
        (by simpa only [Finset.sum_apply] using he)] at hv
      have e (ω) : Z M ω i ^ 2 = (M:ℝ)⁻¹ * (∑ k ∈ range M, fun ω => X k ω i) ω ^ 2 := by
        simp only [Z, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt M.cast_nonneg]
        simp
      simp only [e]
      rw [integral_const_mul, hv]
      field_simp
    simp [hvv]
  have hSν : ∫ v, S v ∂(gaussLaw.map (limitVec s (ν+1))) = (ν+1)*s ∧
      Integrable S (gaussLaw.map (limitVec s (ν+1))) := by
    have e (g : ℕ → ℝ) : S (limitVec s (ν+1) g) = ∑ i : Fin (ν+1), s * g i ^ 2 := by
      simp [S, limitVec, mul_pow, Real.sq_sqrt hs]
    have hi (i : Fin (ν+1)) : Integrable (fun g : ℕ → ℝ => s * g i ^ 2) gaussLaw :=
      ((nice_coord i).pow 2).int.const_mul s
    constructor
    · rw [integral_map (limitVec_measurable _ _).aemeasurable hS.aestronglyMeasurable]
      simp only [e]
      rw [integral_finsetSum _ fun i _ => hi i]
      simp only [integral_const_mul, coord_moment, mom_two]
      simp
    · rw [integrable_map_measure hS.aestronglyMeasurable (limitVec_measurable _ _).aemeasurable]
      exact (integrable_finsetSum _ fun i _ => hi i).congr (ae_of_all _ fun g => (e g).symm)
  have key := weak_dominated (hclt.comp (tendsto_add_atTop_nat 1))
    (φ := fun v => φ v + ((ν+1) + S v)) (G := fun v => 2*((ν+1) + S v))
    (by fun_prop) (by fun_prop) (fun v => by linarith [neg_abs_le (φ v), hb v])
    (fun v => by linarith [le_abs_self (φ v), hb v])
    (fun M => by
      change Integrable _ ((seqLaw L).map (Z (M+1)))
      rw [integrable_map_measure (by fun_prop) (hZ _).aemeasurable]
      exact ((integrable_const _).add (hSi (M+1))).const_mul 2)
    (by
      change Integrable _ (gaussLaw.map _)
      exact ((integrable_const _).add hSν.2).const_mul 2)
    (b := fun _ => 2*((ν+1) + (ν+1)*s))
    (fun M => by
      change ∫ x, _ ∂((seqLaw L).map (Z (M+1))) ≤ _
      rw [integral_map (hZ _).aemeasurable (by fun_prop), integral_const_mul,
        integral_add (integrable_const _) (hSi _), hSe _ M.succ_pos]
      simp)
    (by
      change Tendsto _ _ (𝓝 (∫ x, _ ∂(gaussLaw.map (limitVec s (ν+1)))))
      rw [integral_const_mul, integral_add (integrable_const _) hSν.2, hSν.1]
      simp)
  have hφZ (M) : Integrable (fun ω => φ (Z M ω)) (seqLaw L) :=
    top_integrable fun i => (hZi M i).integrable (by norm_num)
  have hφν : Integrable φ (gaussLaw.map (limitVec s (ν+1))) :=
    ((integrable_const _).add hSν.2).mono' hφ.aestronglyMeasurable (ae_of_all _ hb)
  have k1 (M : ℕ) : ∫ x, (φ x + ((ν+1) + S x)) ∂((seqLaw L).map (Z (M+1))) =
      ∫ ω, φ (Z (M+1) ω) ∂seqLaw L + ((ν+1) + (ν+1)*s) := by
    rw [integral_map (hZ _).aemeasurable (by fun_prop), integral_add (hφZ _)
      ((integrable_const _).fun_add (hSi _)), integral_add (integrable_const _) (hSi _),
      hSe _ M.succ_pos]
    simp
  have k2 : ∫ x, (φ x + ((ν+1) + S x)) ∂(gaussLaw.map (limitVec s (ν+1))) =
      √s * emax ν + ((ν+1) + (ν+1)*s) := by
    rw [integral_add hφν ((integrable_const _).fun_add hSν.2),
      integral_add (integrable_const _) hSν.2, hSν.1,
      integral_map (limitVec_measurable _ _).aemeasurable hφ.aestronglyMeasurable]
    have hφg (g : ℕ → ℝ) : φ (limitVec s (ν+1) g) = √s * top (fun i : Fin (ν+1) => g i) := by
      rw [← top_smul _ (Real.sqrt_nonneg s)]; simp [φ, limitVec]
    simp only [hφg]
    rw [integral_const_mul, emax]
    simp
  have key2 := (tendsto_congr k1).mp (k2 ▸ key)
  have key3 := key2.sub_const ((ν+1) + (ν+1)*s)
  simp only [add_sub_cancel_right] at key3
  refine ((tendsto_add_atTop_iff_nat (f := fun M => ∫ ω, φ (Z M ω) ∂seqLaw L) 1).mp key3).congr
    fun M => ?_
  rw [← seqLaw_eq (hτ M), integral_map (measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun l =>
      measurable_pi_apply (τ M m l)).aemeasurable (show Measurable fun ω => φ (Z M ω) from hφ.measurable.comp (hZ M)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only
  rw [← top_smul _ (by positivity)]
  simp [φ, Z, X]

end OracleCount.Information
