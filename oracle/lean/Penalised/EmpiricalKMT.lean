module
public import HaarRisk.KmtEndpoints
public import HaarRisk.UniformQuantile
public import PaperLib.Probability.Concentration.TusnadyDyadicCoupling
import Mathlib.Tactic

/-! One sample size at a time, couple the strict-left sample process to a
Brownian bridge at the population CDF. Rightmost quantiles handle flat pieces.
The rational-time reduction follows HaarRisk.KmtAdapter. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised
open HaarRisk GeneralPilot

def bridgeAt (W : ℝ≥0 → ℝ) (t : ℝ) := W t.toNNReal - t * W 1

private abbrev RatUnit := {q : ℚ // (0:ℝ) ≤ q ∧ (q:ℝ) ≤ 1}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {U : ℕ → Ω → ℝ}
private theorem uniformTime_eq : uniformTime = volume.restrict (Icc (0:ℝ) 1) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc


/-- Measurable versions of finitely many coordinates have the iid sample law. -/
private theorem exists_sample (hi : iIndepFun U P)
    (hU : ∀ k, HasLaw (U k) (volume.restrict (Icc (0:ℝ) 1)) P) (n : ℕ) :
    ∃ V : Ω → Fin n → ℝ, MeasurePreserving V P (iidLaw uniformTime n) ∧
      ∀ᵐ ω ∂P, ∀ i : Fin n, V ω i = U i ω := by
  let V : Ω → Fin n → ℝ := fun ω i => (hU i).aemeasurable.mk _ ω
  have hV : ∀ᵐ ω ∂P, ∀ i : Fin n, V ω i = U i ω :=
    ae_all_iff.mpr fun i => (hU i).aemeasurable.ae_eq_mk.symm
  refine ⟨V,⟨measurable_pi_iff.mpr fun i => (hU i).aemeasurable.measurable_mk,?_⟩,hV⟩
  have he : V =ᵐ[P] fun ω (i : Fin n) => U i ω := hV.mono fun ω hω => funext hω
  have hj : iIndepFun (fun i : Fin n => U i) P := hi.precomp Fin.val_injective
  have hm := iIndepFun.map_fun_eq_pi_map (f := fun i : Fin n => U i)
    (fun i => (hU i).aemeasurable) hj
  rw [Measure.map_congr he,hm,iidLaw,uniformTime_eq]
  simp only [(hU _).map_eq]

omit [MeasurableSpace Ω] in
private theorem count_eq {n : ℕ} {ω : Ω} {V : Fin n → ℝ} (h : ∀ i, V i = U i ω) (t : ℝ) :
    (n:ℝ)⁻¹ * ∑ k ∈ Finset.range n, (Iic t).indicator (fun _ => (1:ℝ)) (U k ω) =
      rightCDF V t := by
  rw [Finset.sum_range,rightCDF,inv_mul_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h i]; rfl

private theorem right_mem {n : ℕ} (V : Fin n → ℝ) (t : ℝ) : rightCDF V t ∈ Icc (0:ℝ) 1 := by
  have h : ∀ i, (if V i ≤ t then (1:ℝ) else 0) ∈ Icc (0:ℝ) 1 := fun i => by
    split_ifs <;> simp
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) n.cast_nonneg,?_⟩
  refine div_le_one_of_le₀ ?_ n.cast_nonneg
  exact (Finset.sum_le_sum fun i _ => (h i).2).trans (by simp)

omit [MeasurableSpace Ω] in
private theorem bridge_eq (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (q : RatUnit) :
    brownianBridge 1 W ⟨(q.val : ℝ), q.property.1⟩ ω =
      bridgeAt (fun s => W s ω) q.val := by
  have he : (q.val : ℝ).toNNReal = ⟨(q.val : ℝ), q.property.1⟩ :=
    NNReal.coe_injective (Real.coe_toNNReal _ q.property.1)
  rw [brownianBridge_of_le zero_lt_one (show (⟨(q.val : ℝ), q.property.1⟩ : ℝ≥0) ≤ 1 from q.property.2), NNReal.coe_one, div_one, bridgeAt, he]
  rfl

omit [MeasurableSpace Ω] in
private theorem rat_bound {n : ℕ} (hn : 1 ≤ n) {ω : Ω} {V : Fin n → ℝ}
    (hv : ∀ i, V i = U i ω) (hu : ∀ i, V i ∈ Icc (0:ℝ) 1)
    {W : ℝ≥0 → Ω → ℝ} (hc : Continuous (W · ω)) (h0 : W 0 ω = 0)
    {d : ℝ} (hd : 0 ≤ d)
    (ht : (⨆ q : RatUnit, |√(n:ℝ) *
      (((n:ℝ)⁻¹ * ∑ k ∈ Finset.range n,
       (Iic (q.val:ℝ)).indicator (fun _ => (1:ℝ)) (U k ω)) - (q.val:ℝ)) -
      brownianBridge 1 W ⟨(q.val:ℝ), q.property.1⟩ ω|) ≤ d / √(n:ℝ))
    {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    |n * (leftCDF V t - t) - √(n:ℝ) * bridgeAt (fun s => W s ω) t| ≤ d := by
  let B := bridgeAt (fun s => W s ω)
  have hb : Continuous B := by
    unfold B bridgeAt
    exact (hc.comp continuous_real_toNNReal).sub (continuous_id.mul continuous_const)
  rcases h.1.eq_or_lt with hz | hz
  · have he : leftCDF V 0 = 0 := by
      unfold leftCDF
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right (hu i).1.not_gt,zero_div]
    simpa [← hz,he,bridgeAt,h0] using hd
  let F : RatUnit → ℝ := fun q => |√(n:ℝ)*(rightCDF V q.val - q.val) - B q.val|
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have hbd : BddAbove (range F) := by
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hb.continuousOn (s := Icc (0:ℝ) 1))
    refine ⟨√(n:ℝ)*1+M,?_⟩
    rintro _ ⟨q,rfl⟩
    refine (abs_sub _ _).trans (add_le_add ?_ (hM _ q.2))
    rw [abs_mul,abs_of_pos hr]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have := right_mem V q.val
    rw [abs_le]
    exact ⟨by linarith [this.1,q.2.2],by linarith [this.2,q.2.1]⟩
  simp_rw [count_eq hv,bridge_eq] at ht
  refine left_of_rat (b := B) ⟨hz,h.2⟩ hb.continuousWithinAt ?_
  intro q hq
  have hv' : F ⟨q,hq⟩ ≤ d / √(n:ℝ) := (le_ciSup hbd _).trans ht
  rw [le_div_iff₀ hr,mul_comm] at hv'
  rw [show (n:ℝ)*(rightCDF V q - q) - √(n:ℝ)*B q =
      √(n:ℝ)*(√(n:ℝ)*(rightCDF V q - q) - B q) by
        rw [mul_sub (√(n:ℝ)),← mul_assoc,Real.mul_self_sqrt hn'.le],
      abs_mul,abs_of_pos hr]
  exact hv'

theorem exists_density_kmt {f : ℝ → ℝ} (hf : H1Density f) :
    ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∃ lam > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : Ω → Fin n → ℝ) (W : ℝ≥0 → Ω → ℝ),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧ IsBrownianReal W μ ∧
        ∀ x : ℝ, 0 ≤ x →
          μ.real {ω | ∃ t ∈ Icc (0:ℝ) 1, C * Real.log n + x <
            |(n:ℝ) * (leftCDF (X ω) t - prim (ext f) t) -
              √(n:ℝ) * bridgeAt (fun s => W s ω) (prim (ext f) t)|} ≤ K * Real.exp (-lam*x) := by
  obtain ⟨C,hC,K,hK,lam,hl,Ω,_,μ,_,U,W,hi,hU,hW,ht⟩ := tusnady_empirical_bridge_coupling
  refine ⟨C,hC,K,hK,lam,hl,fun n hn => ?_⟩
  obtain ⟨V,hV,hVe⟩ := exists_sample hi hU n
  refine ⟨Ω,inferInstance,μ,inferInstance,quantSample f ∘ V,W n,
    (quantSample_law hf n).comp hV,hW n,fun x hx => ?_⟩
  apply le_trans _ (ht n hn x hx)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hVe,hV.quasiMeasurePreserving.ae (uniformTime_mem n),
    (hW n).cont,(hW n).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hv hu hc h0
  rintro ⟨t,ht',he⟩
  rw [Function.comp_apply,quantSample_left hf hu ht'] at he
  apply lt_of_not_ge
  intro hle
  have hm : prim (ext f) t ∈ Icc (0:ℝ) 1 :=
    ⟨prim_zero.symm.trans_le (hf.dens.mono ht'.1),
      (hf.dens.mono ht'.2).trans_eq hf.dens.prim_one⟩
  exact he.not_ge (rat_bound hn hv hu hc h0
    (add_nonneg (mul_nonneg hC.le (Real.log_natCast_nonneg n)) hx) hle hm)

end OracleCount.Penalised
