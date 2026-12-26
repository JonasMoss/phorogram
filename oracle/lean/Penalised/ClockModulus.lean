module
public import Penalised.Mean
import Mathlib.Tactic

/-! Mean-square continuity of the Brownian path modulus on a fixed horizon. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def clockPairs (J : ℕ) (d : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (0:ℝ) J ∧ z.2 ∈ Icc (0:ℝ) J ∧ |z.1 - z.2| ≤ max d 0}

instance (J : ℕ) (d : ℝ) : Nonempty (clockPairs J d) :=
  ⟨⟨(0,0), by simp [clockPairs]⟩⟩

def modulus (J : ℕ) (d : ℝ) (W : Path) : ℝ :=
  ⨆ z : clockPairs J d, |W z.val.1 - W z.val.2|

private theorem pair_bound (J : ℕ) (d : ℝ) (W : Path) (z : clockPairs J d) :
    |W z.val.1 - W z.val.2| ≤ 2 * amount W 0 J := by
  have h₁ := level_le W le_rfl z.2.1.1 z.2.1.2
  have h₂ := level_le W le_rfl z.2.2.1.1 z.2.2.1.2
  refine (abs_sub_le _ (W ⌊(0:ℝ)⌋₊) _).trans ?_
  rw [abs_sub_comm (W ⌊(0:ℝ)⌋₊),two_mul]
  exact add_le_add h₁ h₂

private theorem pair_bdd (J : ℕ) (d : ℝ) (W : Path) :
    BddAbove (range fun z : clockPairs J d => |W z.val.1 - W z.val.2|) := by
  refine ⟨2 * amount W 0 J, ?_⟩
  rintro _ ⟨z,rfl⟩
  exact pair_bound J d W z

theorem modulus_bound (W : Path) {J : ℕ} {d x y : ℝ} (hx : x ∈ Icc (0:ℝ) J)
    (hy : y ∈ Icc (0:ℝ) J) (hd : |x-y| ≤ d) : |W x - W y| ≤ modulus J d W :=
  le_ciSup (pair_bdd J d W) ⟨(x,y),hx,hy,hd.trans (le_max_left _ _)⟩

theorem modulus_nonneg (J : ℕ) (d : ℝ) (W : Path) : 0 ≤ modulus J d W := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (clockPairs J d))
  exact (abs_nonneg _).trans (le_ciSup (pair_bdd J d W) z)

theorem modulus_measurable (J : ℕ) (d : ℝ) : Measurable (modulus J d) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_ciSup
    (f := fun (z : clockPairs J d) (W : Path) => |W z.val.1 - W z.val.2|)
    (pair_bdd J d) fun z => (by fun_prop : Continuous _).lowerSemicontinuous

theorem modulus_limit (J : ℕ) (W : Path) :
    Tendsto (fun d => modulus J d W) (𝓝 0) (𝓝 0) := by
  have h := isCompact_Icc.uniformContinuousOn_of_continuous
    (W.continuous.continuousOn (s := Icc (0:ℝ) J))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp h (ε/2) (by positivity)
  filter_upwards [gt_mem_nhds hδ] with d hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (modulus_nonneg J d W)]
  refine lt_of_le_of_lt (ciSup_le fun z : clockPairs J d => ?_) (half_lt_self hε)
  have ht : dist z.val.1 z.val.2 < δ := by
    rw [Real.dist_eq]
    exact z.2.2.2.trans_lt (max_lt hd hδ)
  simpa only [Real.dist_eq] using (hc _ z.2.1 _ z.2.2.1 ht).le

private theorem amount_sq_int (J : ℕ) : Integrable (fun W => (2 * amount W 0 J)^2) wiener := by
  have hm (i : ℕ) : Integrable (fun W => stepOsc W i ^ 2) wiener :=
    (stationary_shift i).integrable_comp_of_integrable sq_integrable
  have hi (i : ℕ) : MemLp (fun W => stepOsc W i) 2 wiener := by
    exact memLp_two_iff_integrable_sq (by
      have h := Real.continuous_sqrt.comp_aestronglyMeasurable (hm i).aestronglyMeasurable
      simpa only [Function.comp_def, Real.sqrt_sq (step_nonneg _ _)] using h) |>.mpr (hm i)
  have hs : MemLp (fun W => amount W 0 J) 2 wiener :=
    memLp_finsetSum _ (fun i _ => hi i)
  exact (hs.const_mul 2).integrable_sq

theorem modulus_sq_int (J : ℕ) (d : ℝ) :
    Integrable (fun W => modulus J d W ^ 2) wiener := by
  refine (amount_sq_int J).mono' ((modulus_measurable J d).pow_const (2:ℕ)).aestronglyMeasurable ?_
  filter_upwards with W
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (modulus_nonneg J d W) (ciSup_le (pair_bound J d W)) 2

theorem modulus_sq_limit (J : ℕ) :
    Tendsto (fun d => ∫ W, modulus J d W ^ 2 ∂wiener) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun d => ∫ W, modulus J d W ^ 2 ∂wiener) (𝓝 0)
      (𝓝 (∫ _W : Path, (0:ℝ) ∂wiener)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _
      _ (amount_sq_int J)
    · exact ae_of_all _ fun W => by simpa using (modulus_limit J W).pow 2
    · exact Eventually.of_forall fun d => (modulus_sq_int J d).aestronglyMeasurable
    filter_upwards with d
    filter_upwards with W
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (modulus_nonneg J d W) (ciSup_le (pair_bound J d W)) 2
  simpa using h

end OracleCount.Penalised.Local
