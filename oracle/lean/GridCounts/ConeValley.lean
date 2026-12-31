module
public import PseudoRegular.SegmentLaw
import Mathlib.Tactic

/-! # A cone at the bottom of a continuous valley

Lemma 1 of oracle/notes/ratio-one-general.md, step 1. A tube around a
V-shaped path puts the minimum in the middle half. The additional cone
condition is closed by compactness of the time axis.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)

def valley (x : ℝ) := 1024 * |x-1/2| - 512

def valleyEvent : Set Path := {f | ∀ x : unitInterval, |f x - valley x| ≤ 1}

def sharp (l : ℝ) : Set Path :=
  {f | ∃ t : unitInterval, ∀ x : unitInterval, f t + l * |(x:ℝ)-t| ≤ f x}

theorem valley_meas : MeasurableSet valleyEvent := by
  unfold valleyEvent
  rw [ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).measurableSet

theorem sharp_closed (l : ℝ) : IsClosed (sharp l) := by
  let E := {p : Path × unitInterval | ∀ x : unitInterval,
    p.1 p.2 + l * |(x:ℝ)-p.2| ≤ p.1 x}
  have hc : IsClosed E := by
    unfold E
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  have he : sharp l = Prod.fst '' E := by
    ext f
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨(f,t),ht,rfl⟩
    · rintro ⟨⟨f,t⟩,h,rfl⟩
      exact ⟨t,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace E hc

theorem valley_bounds {f : Path} (hf : f ∈ valleyEvent) (x : unitInterval) :
    |f x| ≤ 513 := by
  have h : |(x:ℝ)-1/2| ≤ 1/2 :=
    abs_le.mpr ⟨by linarith [x.property.1],by linarith [x.property.2]⟩
  have hx := abs_le.mp (hf x)
  unfold valley at hx
  exact abs_le.mpr ⟨by linarith [abs_nonneg ((x:ℝ)-1/2)], by linarith⟩

theorem valley_depth {f : Path} {t : unitInterval} (hf : f ∈ valleyEvent)
    (ht : ∀ x, f t ≤ f x) : f t + 2 ≤ f 0 ∧ f t + 2 ≤ f 1 := by
  let mid : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have hm := abs_le.mp (hf mid)
  have hl := abs_le.mp (hf 0)
  have hr := abs_le.mp (hf 1)
  norm_num [valley, mid] at hm hl hr
  constructor <;> linarith [ht mid]

/-- If a continuous function has a cone of a fixed slope on increasingly
fine meshes, a subsequence of tips gives a cone on the whole interval. -/
theorem sharp_of_mesh {f : Path} {l : ℝ} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop)
    (h : ∀ n, ∃ t : unitInterval, ∀ x : unitInterval,
      (∃ j : ℕ, j ≤ N n ∧ x.val = j / (N n : ℝ)) → f t + l * |(x:ℝ)-t| ≤ f x) :
    f ∈ sharp l := by
  choose t ht using h
  obtain ⟨a,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq t
  refine ⟨a,fun x => ?_⟩
  let m := fun n => N (φ n)
  let j := fun n => ⌊x.val * m n⌋₊
  have hj (n) : j n ≤ m n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) x.property.2)
  let z := fun n => (⟨(j n : ℝ) / m n, by
    refine ⟨by positivity, ?_⟩
    by_cases hn : m n = 0
    · simp [hn]
    exact (div_le_one (by positivity : 0 < (m n:ℝ))).mpr (by exact_mod_cast hj n)⟩ : unitInterval)
  have hz : Tendsto z atTop (𝓝 x) := tendsto_subtype_rng.mpr
    ((tendsto_nat_floor_mul_div_atTop x.property.1).comp
      (tendsto_natCast_atTop_atTop.comp (hN.comp hφ.tendsto_atTop)))
  have hu := (continuous_subtypeVal.tendsto x).comp hz
  have hv := (continuous_subtypeVal.tendsto a).comp ha
  exact le_of_tendsto_of_tendsto' (((f.continuous.tendsto a).comp ha).add
    (tendsto_const_nhds.mul (hu.sub hv).abs)) ((f.continuous.tendsto x).comp hz)
    (fun n => ht (φ n) (z n) ⟨j n,hj n,rfl⟩)

end OracleCount.GridCone
