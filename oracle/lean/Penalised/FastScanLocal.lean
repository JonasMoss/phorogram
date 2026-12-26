module
public import Penalised.FastScanCapped
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Compact scan with the two duration cutoffs in the original time units. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanLocal
open Filter Topology MeasureTheory ProbabilityTheory Set Real ScanBlocks ScanSteps ScanCapped
open OracleCount.Penalised.Local
open scoped NNReal

def exceed (L x z J : ℝ) (g : ℝ → ℝ) : Set Path :=
  {W | ∃ t ∈ Icc 0 J, ∃ u ∈ Icc (width L) (1/L^6),
    threshold L x (g t) < (W (z+t/L+u) - W (z+t/L))^2/u}

theorem joint_open (L x z J : ℝ) :
    IsOpen {p : Path × Path | p.2 ∈ exceed L x z J p.1} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro p ⟨t,ht,u,hu,h⟩
  exact ⟨{q : Path × Path | threshold L x (q.1 t) <
    (q.2 (z+t/L+u) - q.2 (z+t/L))^2/u}, fun q hq => ⟨t,ht,u,hu,hq⟩,
    isOpen_lt (by unfold threshold; fun_prop) (by fun_prop),h⟩

theorem rescale {L z : ℝ} (hL : 0 < L) (hz : 0 ≤ z) (x J : ℝ) (g : ℝ → ℝ) :
    wiener.real (exceed L x z J g) =
      wiener.real (window (event L x 0 (ScanCapped.cap L)) 0 J g) := by
  let q := width L
  have hq : 0 < q := exp_pos _
  have hm := scaledPath_aemeasurable wiener_brownian hz hq
  unfold Measure.real
  conv_rhs => rw [← scaledPath_map wiener_brownian hz hq,
    Measure.map_apply_of_aemeasurable hm (window_open ..).measurableSet]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [scaledPath_ae wiener_brownian hz hq] with W hw
  let U := scaledPath (fun t : ℝ≥0 => fun X : Path => X t) z q W
  have aux (t d : ℝ) (ht : 0 ≤ t) (hd : 1 ≤ d) :
      (U (0+horizon t L+d) - U (0+horizon t L))^2 / d =
      (W (z+t/L+q*d) - W (z+t/L))^2/(q*d) := by
    have hp : 0 ≤ horizon t L := by unfold horizon width; positivity
    have hp' : 0 ≤ horizon t L + d := by linarith
    have h₁ : z+q*horizon t L = z+t/L := by
      change z+q*(t/(L*q)) = z+t/L
      field_simp
    have h₂ : z+q*(horizon t L+d) = z+t/L+q*d := by rw [mul_add,← add_assoc,h₁]
    unfold U
    rw [zero_add,hw _ hp',hw _ hp,Real.coe_toNNReal _ (by positivity : 0 ≤ z+q*(horizon t L+d)),
      Real.coe_toNNReal _ (by positivity : 0 ≤ z+q*horizon t L),h₁,h₂,← sub_div,
      sub_sub_sub_cancel_right,div_pow,sq_sqrt hq.le,div_div]
  constructor
  · rintro ⟨t,ht,u,⟨hu,hv⟩,he⟩
    have hd : 1 ≤ u/q := (le_div_iff₀ hq).mpr (by simpa)
    refine ⟨t,ht,u/q,hd,?_,?_⟩
    · rw [ScanCapped.cap,← div_div]
      exact div_le_div_of_nonneg_right hv hq.le
    rw [aux _ _ ht.1 hd,mul_div_cancel₀ _ hq.ne']
    exact he
  rintro ⟨t,ht,d,hd,hd',he⟩
  refine ⟨t,ht,q*d,⟨le_mul_of_one_le_right hq.le hd,?_⟩,?_⟩
  · rw [ScanCapped.cap,← div_div] at hd'
    rw [mul_comm]
    exact (le_div_iff₀ hq).mp hd'
  rw [aux _ _ ht.1 hd] at he
  exact he

/-- Deterministic compact scan formula, including both duration restrictions. -/
theorem compact_limit {L x z : ℕ → ℝ} {J : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hz : ∀ᶠ n in atTop, 0 ≤ z n) (hj : 0 < J)
    {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} (hg : ContinuousOn g (Icc 0 J))
    (hG : TendstoUniformlyOn G g atTop (Icc 0 J)) :
    Tendsto (fun n => wiener.real (exceed (L n) (x n) (z n) J (G n))/rare (x n))
      atTop (𝓝 (cStar * ∫ t in (0:ℝ)..J, rare (g t))) := by
  refine (capped_limit hL hx hs (a := fun _ => 0)
    (Eventually.of_forall fun _ => le_rfl) hj hg hG).congr' ?_
  filter_upwards [hz,hL.eventually (eventually_gt_atTop 0)] with n hn hp
  rw [rescale hp hn]


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def joint (L x z J : ℝ) (G : Ω → Path) : Set (Ω × Path) :=
  {p | p.2 ∈ exceed L x z J (G p.1)}

theorem joint_meas (L x z J : ℝ) {G : Ω → Path} (hm : Measurable G) :
    MeasurableSet (joint L x z J G) :=
  ((hm.comp measurable_fst).prodMk measurable_snd) (joint_open L x z J).measurableSet

omit [IsProbabilityMeasure μ] in
theorem average (L x z J : ℝ) {G : Ω → Path} (hm : Measurable G) :
    (μ.prod wiener).real (joint L x z J G) =
    ∫ ω, wiener.real (exceed L x z J (G ω)) ∂μ := by
  rw [measureReal_def,Measure.prod_apply (joint_meas _ _ _ _ hm)]
  exact (integral_toReal (measurable_measure_prodMk_left
    (ν := wiener) (joint_meas _ _ _ _ hm)).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)).symm

/-- A random offset independent of the scanning path. Only a fixed lower bound
and almost sure uniform convergence on the start interval are needed. -/
theorem random_limit {L x z : ℕ → ℝ} {J b : ℝ}
    (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0))
    (hz : ∀ᶠ n in atTop, 0 ≤ z n) (hj : 0 < J)
    {g : Ω → Path} {G : ℕ → Ω → Path} (hm : ∀ n, Measurable (G n))
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 J, b ≤ G n ω t)
    (hG : ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n => ⇑(G n ω)) (g ω) atTop (Icc 0 J)) :
    Tendsto (fun n => (μ.prod wiener).real (joint (L n) (x n) (z n) J (G n))/rare (x n))
      atTop (𝓝 (cStar * ∫ ω, ∫ t in (0:ℝ)..J, rare (g ω t) ∂volume ∂μ)) := by
  let P := fun (n : ℕ) (f : ℝ → ℝ) =>
    wiener.real (exceed (L n) (x n) (z n) J f) / rare (x n)
  have hconst : Tendsto (fun n => P n (fun _ => b)) atTop
      (𝓝 (cStar * ∫ _ in (0:ℝ)..J, rare b)) :=
    compact_limit hL hx hs hz hj continuousOn_const
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
        Eventually.of_forall fun _ _ _ => by simpa)
  obtain ⟨K,hK⟩ := hconst.bddAbove_range
  have ht : Tendsto (fun n => ∫ ω, P n (G n ω) ∂μ) atTop
      (𝓝 (∫ ω, cStar * ∫ t in (0:ℝ)..J, rare (g ω t) ∂volume ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall fun n => ?_) ?_ (integrable_const K) ?_
    · exact ((measurable_measure_prodMk_left (ν := wiener)
        (joint_meas (L n) (x n) (z n) J (hm n))).ennreal_toReal.div_const
        (rare (x n))).aestronglyMeasurable
    · filter_upwards [hb] with n hn
      filter_upwards [hn] with ω hω
      have hp : 0 ≤ rare (x n) := (exp_pos _).le
      rw [Real.norm_of_nonneg (show 0 ≤ P n (G n ω) from div_nonneg measureReal_nonneg hp)]
      refine le_trans ?_ (hK (mem_range_self n))
      refine div_le_div_of_nonneg_right (measureReal_mono ?_) hp
      rintro W ⟨t,ht,u,hu,he⟩
      exact ⟨t,ht,u,hu,lt_of_le_of_lt (add_le_add_right (hω t ht) _) he⟩
    filter_upwards [hG] with ω hω
    exact compact_limit hL hx hs hz hj (g ω).continuous.continuousOn hω
  rw [integral_const_mul] at ht
  refine ht.congr fun n => ?_
  unfold P
  rw [integral_div,average _ _ _ _ (hm n)]

end OracleCount.Penalised.Extreme.Fast.ScanLocal
