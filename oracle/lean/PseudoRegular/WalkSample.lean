module

public import PseudoRegular.BlockApprox
public import PseudoRegular.ThinLocal
public import PriceLimit.OneScale
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open Real SharpRisk PriceLimit SharpCount.Mesh
local notation "I" => unitInterval
local notation "Path" => C(unitInterval, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {a d : ℝ} {j : ℕ}

def walkSample (W : ℝ≥0 → Ω → ℝ) (d : ℝ) (ω : Ω) (i : ℕ) : ℝ :=
  (√d)⁻¹ * (W (((i:ℝ)+1)*d).toNNReal ω - W (i*d).toNNReal ω)

theorem walkSample_law (h : IsBrownianReal W P) (hd : 0 < d) :
    HasLaw (walkSample W d) gaussLaw P := by
  have := h.isGaussianProcess.isProbabilityMeasure
  let t := fun i : ℕ => ((i:ℝ)*d).toNNReal
  have ht : Monotone t := by intro i j hij; unfold t; gcongr
  let Y := fun (i : ℕ) ω => W (t (i+1)) ω - W (t i) ω
  have h0 := h.toIsPreBrownianReal
  have hi : iIndepFun Y P := by
    refine iIndepFun_iff_finset.mpr fun S => ?_
    let f := fun i : S => (⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩ :
      Fin (S.sup id + 1))
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg Fin.val he)
    have hf1 := (h0.hasIndepIncrements (S.sup id+1) (fun i => t i.val)
      (fun _ _ hij => ht hij)).precomp (g := f) hf
    exact hf1

  have hY (i : ℕ) : HasLaw (fun ω => (√d)⁻¹ * Y i ω) (gaussianReal 0 1) P := by
    have h1 := h0.hasLaw_sub (t (i+1)) (t i)
    have he : (nnDist (t (i+1)).val (t i).val : ℝ) = d := by
      rw [coe_nnDist,Real.dist_eq]
      change |(t (i+1) : ℝ) - (t i : ℝ)| = d
      rw [abs_of_nonneg (sub_nonneg.mpr
        (show (t i : ℝ) ≤ (t (i+1) : ℝ) from ht (Nat.le_succ _)))]
      simp only [t,Real.coe_toNNReal _ (by positivity : 0 ≤ ((i+1:ℕ):ℝ)*d),
        Real.coe_toNNReal _ (by positivity : 0 ≤ (i:ℝ)*d)]
      push_cast
      ring
    convert gaussianReal_const_mul h1 (√d)⁻¹ using 2
    · simp
    refine NNReal.eq ?_
    simp only [NNReal.coe_mul,NNReal.coe_mk,inv_pow,Real.sq_sqrt hd.le,he,NNReal.coe_one]
    field_simp
  have hZ := hi.comp (fun _ z => (√d)⁻¹*z) fun _ => measurable_const_mul _
  have hfun : walkSample W d = fun ω i => (√d)⁻¹ * Y i ω := by
    funext ω i
    simp [Y,t,walkSample]
  rw [hfun]
  refine ⟨AEMeasurable.of_eval fun i => (hY i).aemeasurable,?_⟩
  refine ((iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun i => (hY i).aemeasurable).mp hZ).trans ?_
  unfold gaussLaw
  exact congrArg Measure.infinitePi (funext fun i => (hY i).map_eq)

theorem walkSample_path (h : IsBrownianReal W P) (hd : 0 < d) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, path d (walkSample W d ω) k = W (k*d).toNNReal ω := by
  filter_upwards [h.eval_zero_ae_eq_zero] with ω hw k
  induction k with
  | zero => simp [path,hw]
  | succ k ih =>
    unfold path at ih ⊢
    rw [Finset.sum_range_succ,mul_add,ih]
    rw [walkSample,mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr hd)]
    simp

theorem blockTimes_index (u : blockTimes j) :
    ∃ k : ℕ, k ≤ 4^j ∧ (4:ℝ)^j * u.val.val = k := by
  rcases u.property with h|h|⟨_,h⟩|⟨_,k,_,h⟩
  · exact ⟨0,Nat.zero_le _,by rw [h]; simp⟩
  · exact ⟨4^j,le_rfl,by rw [h]; simp⟩
  · exact (h () (mem_univ _)).elim
  have he : (4:ℝ)^j * u.val.val = k := by
    rw [h,skeletonPoint,skeletonShift,skeletonWidth]
    simp only [Bool.false_eq_true,ite_false,zero_add]
    rw [← pow_mul,mul_comm j, pow_mul, ← mul_assoc, mul_right_comm, ← mul_pow]
    norm_num
  have hn : 0 ≤ k := by
    have : (0:ℝ) ≤ k := he ▸ mul_nonneg (by positivity) u.val.property.1
    exact_mod_cast this
  refine ⟨k.toNat,?_,by rw [he,← Int.cast_natCast,Int.toNat_of_nonneg hn]⟩
  have hk : (k:ℝ) ≤ 4^j := he ▸ mul_le_of_le_one_right (by positivity) u.val.property.2
  exact Int.toNat_le.mpr (by exact_mod_cast hk)

def blockIndex (u : blockTimes j) := (blockTimes_index u).choose

def sampledValues (j : ℕ) (d : ℝ) (g : ℕ → ℝ) (u : blockTimes j) : ℝ :=
  (√((4:ℝ)^j*d))⁻¹ * path d g (blockIndex u)

theorem sampledValues_meas (j : ℕ) (d : ℝ) : Measurable (sampledValues j d) :=
  Measurable.of_eval fun _ => measurable_const.mul (path_measurable d _)

theorem sampledValues_dep (j : ℕ) (d : ℝ) :
    DependsOn (sampledValues j d) (Iio (4^j)) := by
  intro g g' hg
  ext u
  exact congrArg ((√((4:ℝ)^j*d))⁻¹ * ·) (path_dep d (blockTimes_index u).choose_spec.1 hg)

def normWindow (h : IsBrownianReal W P) (a τ : ℝ) (ω : Ω) : Path :=
  (√τ)⁻¹ • windowMk h a τ ω

theorem normWindow_meas (h : IsBrownianReal W P) (a τ : ℝ) : Measurable (normWindow h a τ) :=
  (continuous_const (y := (√τ)⁻¹) |>.smul (continuous_id (X := Path))).measurable.comp (windowMk_meas h a τ)

theorem normWindow_law (h : IsBrownianReal W P) (ha : 0 ≤ a) (hd : 0 < d) :
    HasLaw (normWindow h a d) unitBrownianLaw P := by
  refine ⟨(normWindow_meas h _ _).aemeasurable,?_⟩
  have hsm (r : ℝ) : Measurable (fun x : Path => r • x) := by fun_prop
  change P.map ((fun x : Path => (√d)⁻¹ • x) ∘ windowMk h a d) = _
  rw [← Measure.map_map (hsm _) (windowMk_meas h _ _),
    windowMk_law h ha hd,unitBrownianLaw_eq h,Measure.map_map
      (hsm _) (hsm _)]
  simp [Function.comp_def,inv_smul_smul₀ (sqrt_pos.mpr hd).ne',Measure.map_id']

theorem sampledValues_ae (h : IsBrownianReal W P) (hd : 0 < d) (j n : ℕ) :
    ∀ᵐ ω ∂P, sampledValues j d (shft n (walkSample W d ω)) =
      blockValues j (normWindow h (n*d) ((4:ℝ)^j*d) ω) := by
  filter_upwards [walkSample_path h hd,windowMk_ae h (n*d) ((4:ℝ)^j*d)] with ω hw hv
  ext u
  have he : n*d + (4:ℝ)^j*d*u.val.val = ((n + blockIndex u : ℕ):ℝ)*d := by
    push_cast
    rw [add_mul, ← (show (4:ℝ)^j * u.val.val = blockIndex u from (blockTimes_index u).choose_spec.2)]
    ring
  have h1 := path_shft d n (blockIndex u) (walkSample W d ω)
  rw [hw, hw] at h1
  simp only [sampledValues,blockValues,normWindow,smul_apply,
    smul_eq_mul,hv,he,h1,add_sub_cancel_left]

theorem sampledValues_law (hd : 0 < d) (j : ℕ) :
    gaussLaw.map (sampledValues j d) = unitBrownianLaw.map (blockValues j) := by
  have h := canonical_brownian
  rw [← (walkSample_law h hd).map_eq,
    AEMeasurable.map_map_of_aemeasurable
      ((sampledValues_meas j d).aemeasurable) (walkSample_law h hd).aemeasurable]
  rw [← (normWindow_law h (show (0:ℝ) ≤ (0:ℕ)*d by simp)
    (show 0 < (4:ℝ)^j*d by positivity)).map_eq,Measure.map_map (blockValues_meas j)
      (normWindow_meas h _ _)]
  apply Measure.map_congr
  filter_upwards [sampledValues_ae h hd j 0] with ω hω
  have hs (g : ℕ → ℝ) : shft 0 g = g := by ext; simp [shft]
  rwa [hs] at hω

end OracleCount.PseudoRegular
