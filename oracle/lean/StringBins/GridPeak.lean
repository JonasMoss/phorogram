import StringBins.Unique
import Mathlib.Tactic

/-! # The event `Peaked` on a mesh

`GridPeak` is the event `Peaked` on the mesh (j-m)/l with a margin γ and a bounded slope. For small γ
and all fine meshes its probability in the Gaussian model of `TautString` is not much smaller than
that of `Peaked` (`grid_prob`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.StringBins
open StringShare TautString SharpRisk MeshExcess
open OracleCount.Penalised.Local (Path)

variable {w : Path} {γ γ' r δ : ℝ} {m l K : ℕ} {H : ℕ → ℝ}

/-- The point j of the mesh. -/
def pt (m l j : ℕ) : ℝ := ((j:ℝ)-m)/l

/-- For some line, a mesh point in (-r,r) is higher over it by γ than all mesh points outside. -/
def GridPeak (γ r : ℝ) (m l : ℕ) (H : ℕ → ℝ) : Prop :=
  ∃ u, |u| ≤ 1/γ ∧ ∃ i ≤ 2*m, |pt m l i| < r ∧ ∀ j ≤ 2*m, r ≤ |pt m l j| →
    H j - u*pt m l j + γ < H i - u*pt m l i

theorem GridPeak.anti (h : GridPeak γ r m l H) (h0 : 0 < γ') (h1 : γ' ≤ γ) : GridPeak γ' r m l H := by
  obtain ⟨u, hu, i, hi, hi', h⟩ := h
  exact ⟨u, hu.trans (one_div_le_one_div_of_le h0 h1), i, hi, hi', fun j hj hj' => by
    linarith [h j hj hj']⟩

theorem GridPeak.shift {H' : ℕ → ℝ} {c : ℝ} (hc : ∀ j ≤ 2*m, H j = H' j + c) :
    GridPeak γ r m l H ↔ GridPeak γ r m l H' := by
  unfold GridPeak
  refine exists_congr fun u => and_congr_right fun _ => exists_congr fun i => and_congr_right fun hi =>
    and_congr_right fun _ => forall₃_congr fun j hj _ => ?_
  rw [hc j hj, hc i hi]
  constructor <;> intro h <;> linarith

theorem gridPeak_open (γ r : ℝ) (m l : ℕ) : IsOpen {v | GridPeak γ r m l (hillVec m l 0 v)} := by
  have e : {v | GridPeak γ r m l (hillVec m l 0 v)} = ⋃ u ∈ {u : ℝ | |u| ≤ 1/γ},
      ⋃ i ∈ {i : ℕ | i ≤ 2*m ∧ |pt m l i| < r}, ⋂ j ∈ Finset.range (2*m+1),
        {v | r ≤ |pt m l j| → hillVec m l 0 v j - u*pt m l j + γ < hillVec m l 0 v i - u*pt m l i} := by
    ext v
    simp only [GridPeak, mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop, and_assoc]
  rw [e]
  refine isOpen_biUnion fun u _ => isOpen_biUnion fun i _ => isOpen_biInter_finset fun j _ => ?_
  by_cases hj : r ≤ |pt m l j|
  · simp only [hj, true_imp_iff]
    exact isOpen_lt (((hillVec_continuous m l 0 j).sub continuous_const).add continuous_const)
      ((hillVec_continuous m l 0 i).sub continuous_const)
  · simp only [hj, false_imp_iff, ofPred_true]; exact isOpen_univ

theorem gridPeak_limit (g : ℕ → ℝ) : GridPeak γ r m l (hillVec m l 0 (limitVec 1 (2*m) g)) ↔
    GridPeak γ r m l (hill m l 0 g) :=
  GridPeak.shift (c := 0) fun j hj => by rw [hillVec_limit m l 0 g hj, add_zero]

theorem gridPeak_meas : MeasurableSet {g : ℕ → ℝ | GridPeak γ r m l (hill m l 0 g)} := by
  have h : Measurable fun g : ℕ → ℝ => limitVec 1 (2*m) g := limitVec_measurable _ _
  have := h (gridPeak_open γ r m l).measurableSet
  have e : {g : ℕ → ℝ | GridPeak γ r m l (hill m l 0 g)} =
      (fun g => limitVec 1 (2*m) g) ⁻¹' {v | GridPeak γ r m l (hillVec m l 0 v)} := by
    ext g; exact (gridPeak_limit g).symm
  rw [e]; exact this

/-- On the mesh the process w(t) - t² has the law of the Gaussian model. -/
theorem grid_law (hl : 0 < l) : motion {w | GridPeak γ r m l fun j => V w (pt m l j)} =
    gaussLaw {g | GridPeak γ r m l (hill m l 0 g)} := by
  rw [← (twoSided_peak right_brownian left_brownian sides_indep).grid 0 m l hl (GridPeak γ r m l)
    gridPeak_meas fun Y Y' c h => GridPeak.shift h]
  refine measure_congr ?_
  filter_upwards [two_eq] with w h
  refine iff_of_eq (congrArg (GridPeak γ r m l) (funext fun j => ?_))
  rw [h, zero_add]; rfl

theorem peaked_grid (hr : 0 < r) (hrK : r ≤ K) (h : Peaked r w) : ∃ k : ℕ, ∀ l ≥ k+1,
    GridPeak (1/((k:ℝ)+1)) r (K*l) l fun j => V w (pt (K*l) l j) := by
  obtain ⟨c, z, hz, h⟩ := h
  have hcont : Continuous fun y => V w y - c*y := (V_cont w).sub (continuous_const_mul c)
  have hJ : IsCompact (Icc (-(K:ℝ)) K ∩ {y | r ≤ |y|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hK : (0:ℝ) < K := hr.trans_le hrK
  obtain ⟨y₀, hy₀, hmax⟩ := hJ.exists_isMaxOn
    ⟨K, ⟨by linarith, le_rfl⟩, by change r ≤ |(K:ℝ)|; rwa [abs_of_pos hK]⟩ hcont.continuousOn
  set g := V w z - c*z - (V w y₀ - c*y₀)
  have hg : 0 < g := sub_pos.2 (h y₀ hy₀.2)
  have h1 : ∀ᶠ s in 𝓝 z, |s| < r ∧ V w z - c*z - g/2 < V w s - c*s :=
    ((continuous_abs.tendsto z).eventually_lt_const hz).and
      ((hcont.tendsto z).eventually_const_lt (by linarith))
  obtain ⟨d, hd, h1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨k, hk⟩ := exists_nat_gt (max |c| (max (2/g) (1/d)))
  have k1 : |c| < k := (le_max_left _ _).trans_lt hk
  have k2 : 2/g < k := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hk
  have k3 : 1/d < k := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hk
  have hk0 : (0:ℝ) < k := (abs_nonneg c).trans_lt k1
  have e1 : 1/((k:ℝ)+1) < g/2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hg] at k2
    linarith
  refine ⟨k, fun l hl => ⟨c, by rw [one_div_one_div]; linarith, ⌊(z+K)*l⌋₊, ?_, ?_⟩⟩
  · have hl' : (0:ℝ) ≤ l := l.cast_nonneg
    refine Nat.floor_le_of_le ?_
    push_cast
    have := (abs_lt.1 hz).2
    nlinarith
  have hl0 : (k:ℝ)+1 ≤ l := by exact_mod_cast hl
  have hl' : (0:ℝ) < l := by linarith
  have hzK : 0 ≤ z + K := by linarith [(abs_lt.1 hz).1]
  set i := ⌊(z+K)*l⌋₊
  have f1 : (i:ℝ) ≤ (z+K)*l := Nat.floor_le (by positivity)
  have f2 : (z+K)*l < i + 1 := Nat.lt_floor_add_one _
  have hp : pt (K*l) l i ≤ z ∧ z < pt (K*l) l i + 1/l := by
    unfold pt; push_cast
    rw [← add_div, div_le_iff₀ hl', lt_div_iff₀ hl']
    constructor <;> linarith
  have hld : 1/(l:ℝ) < d := by
    rw [div_lt_iff₀ hl']
    rw [div_lt_iff₀ hd] at k3
    nlinarith
  obtain ⟨g1, g2⟩ := h1 (y := pt (K*l) l i) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hp.1, hp.2])
  refine ⟨g1, fun j hj hj' => ?_⟩
  have hj2 : (j:ℝ) ≤ 2*(K*l) := by exact_mod_cast hj
  have hj3 : pt (K*l) l j ∈ Icc (-(K:ℝ)) K := by
    unfold pt; push_cast
    rw [mem_Icc, le_div_iff₀ hl', div_le_iff₀ hl']
    constructor <;> linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  have h3 := hmax (show pt (K*l) l j ∈ Icc (-(K:ℝ)) K ∩ {y | r ≤ |y|} from ⟨hj3, hj'⟩)
  simp only [mem_ofPred_eq] at h3
  beta_reduce
  simp only [g] at e1 g2
  linarith

/-- **From the path to fine meshes.** -/
theorem grid_prob (hr : 0 < r) (hrK : r ≤ K) (hδ : 0 < δ) : ∃ γ > 0, ∀ᶠ l : ℕ in atTop,
    motion.real {w | Peaked r w} - δ ≤ gaussLaw.real {g | GridPeak γ r (K*l) l (hill (K*l) l 0 g)} := by
  let A (k : ℕ) : Set Path := {w | ∀ l ≥ k+1, GridPeak (1/((k:ℝ)+1)) r (K*l) l fun j => V w (pt (K*l) l j)}
  have hA : Monotone A := by
    intro k k' hk w hw l hl
    refine (hw l (by omega)).anti (by positivity) (one_div_le_one_div_of_le (by positivity) ?_)
    have : (k:ℝ) ≤ k' := by exact_mod_cast hk
    linarith
  have h1 := tendsto_measure_iUnion_atTop (μ := motion) hA
  have h2 : motion.real {w | Peaked r w} ≤ motion.real (⋃ k, A k) :=
    measureReal_mono fun w hw => mem_iUnion.2 (peaked_grid hr hrK hw)
  have h3 : Tendsto (fun k => motion.real (A k)) atTop (𝓝 (motion.real (⋃ k, A k))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  obtain ⟨k, hk⟩ := (h3.eventually_const_lt (show motion.real (⋃ k, A k) - δ < _ by linarith)).exists
  refine ⟨1/((k:ℝ)+1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (k+1)] with l hl
  have h4 : motion.real (A k) ≤ gaussLaw.real {g | GridPeak (1/((k:ℝ)+1)) r (K*l) l
      (hill (K*l) l 0 g)} := by
    rw [measureReal_def gaussLaw, ← grid_law (by omega)]
    exact measureReal_mono fun w hw => hw l hl
  linarith

end OracleCount.StringBins
