module

public import PseudoRegular.ThinLocal
public import PseudoRegular.PathLaw
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter Real TopologicalSpace
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
variable {a d N : ℝ}

open SharpRisk SharpCount.Mesh PriceLimit

private def gridExceeds (n : ℕ) (y : ℝ) : Set (Fin n → ℝ) :=
  {g | ∃ k ≤ n, y < |path (1/n) (extendGrid g) k|}

private theorem gridExceeds_meas (n : ℕ) (y : ℝ) : MeasurableSet (gridExceeds n y) := by
  have he : Measurable (extendGrid (m := n)) := by
    refine Measurable.of_eval fun i => ?_
    unfold extendGrid
    split <;> fun_prop
  have h : gridExceeds n y = ⋃ k ∈ Finset.range (n+1),
      {g | y < |path (1/n) (extendGrid g) k|} := by ext; simp [gridExceeds]
  rw [h]
  refine Finset.measurableSet_biUnion _ fun k _ => ?_
  simp only [← Real.norm_eq_abs]
  exact measurableSet_lt measurable_const ((path_measurable _ _).comp he).norm

private theorem gridExceeds_prob {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1).real (gridExceeds n y) ≤
      2*exp (-y^2/2) := by
  rw [← gaussLaw_fin,measureReal_def,Measure.map_apply (by fun_prop) (gridExceeds_meas n y)]
  have h := path_max (by positivity : 0 < (1:ℝ)/n) hn hy
  rw [mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0)] at h
  rw [mul_one] at h
  refine le_trans (measureReal_mono ?_) h
  rintro g ⟨k,hk,he⟩
  refine ⟨k,hk,?_⟩
  have heq : path (1/n) (extendGrid (fun i : Fin n => g i)) k = path (1/n) g k := by
    unfold path
    congr 1
    exact Finset.sum_congr rfl fun i hi => dite_eq_left ((Finset.mem_range.mp hi).trans_le hk)
  rwa [heq] at he

private theorem gridExceeds_value {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (w : ℝ → ℝ) :
    path (1/n) (extendGrid (gridNoise n w)) k = w (k/n)-w 0 := by
  have he : ∑ i ∈ Finset.range k, extendGrid (gridNoise n w) i =
      √n * (w (k/n)-w 0) := by
    rw [Finset.range_eq_Ico,← show w ((0:ℕ)/ (n:ℝ)) = w 0 by simp,
      ← Finset.sum_Ico_sub (fun j : ℕ => w ((j:ℝ)/n)) (Nat.zero_le k),Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => dite_eq_left ((Finset.mem_Ico.mp hi).2.trans_le hk)
  rw [path,he,one_div,Real.sqrt_inv,inv_mul_cancel_left₀ (by positivity : √(n:ℝ) ≠ 0)]

private theorem gridExceeds_ae (h : IsBrownianReal W P) {y : ℝ} (hy : 0 ≤ y) :
    ∀ᵐ ω ∂P, y < ‖windowMk h 0 1 ω‖ →
      ∀ᶠ n in atTop, gridNoise n (fun t => W t.toNNReal ω) ∈ gridExceeds n y := by
  filter_upwards [windowMk_ae h 0 1,h.cont] with ω hw hc hω
  have he : ∃ u : I, y < |windowMk h 0 1 ω u| := by
    by_contra! hn
    exact hω.not_ge ((ContinuousMap.norm_le _ hy).mpr fun u => by
      rw [Real.norm_eq_abs]
      exact hn u)
  obtain ⟨u,hu⟩ := he
  rw [hw,one_mul,zero_add] at hu
  let k := fun n : ℕ => ⌊u.val*n⌋₊
  have ht : Tendsto (fun n => (k n : ℝ)/n) atTop (𝓝 u.val) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) u.property.1).comp tendsto_natCast_atTop_atTop
  have hm := (((hc.comp continuous_real_toNNReal).continuousAt.tendsto.comp ht).sub_const
      (W (0:ℝ).toNNReal ω)).abs
  filter_upwards [eventually_gt_atTop 0,hm.eventually_const_lt hu] with n hn ht'
  have hk : k n ≤ n := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg n) u.property.2)
  refine ⟨k n,hk,?_⟩
  rw [gridExceeds_value hn hk]
  exact ht'

private theorem unitBrownian_max_lt (h : IsBrownianReal W P) {y : ℝ} (hy : 0 ≤ y) :
    unitBrownianLaw.real {X | y < ‖X‖} ≤ 2*exp (-y^2/2) := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let S := fun n => (fun ω => gridNoise n (fun t => W t.toNNReal ω)) ⁻¹' gridExceeds n y
  let A := fun m : ℕ => ⋂ n ≥ m, S n
  have ha : Monotone A := by
    intro i j hij ω hω
    exact mem_iInter₂.mpr (fun n hn => mem_iInter₂.mp hω _ (hij.trans hn))
  have hs (m : ℕ) : P (A m) ≤ ENNReal.ofReal (2*exp (-y^2/2)) := by
    refine (measure_mono (show A m ⊆ S (m+1) from iInter₂_subset _ (Nat.le_succ m))).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ (S (m+1)))]
    apply ENNReal.ofReal_le_ofReal
    have hgrid := gridLaw_brownian h.toIsPreBrownianReal (m+1) (Nat.succ_pos m)
    change P.real (S (m+1)) ≤ _
    exact (hgrid.measureReal_eq (gridExceeds_meas _ _)).trans_le (gridExceeds_prob (Nat.succ_pos m) hy)
  rw [← unitBrownianLaw_mk h,measureReal_def,Measure.map_apply (windowMk_meas h 0 1)
    (show MeasurableSet {X : Path | y < ‖X‖} from measurableSet_lt measurable_const measurable_id.norm)]
  have he := gridExceeds_ae h hy
  have hm : windowMk h 0 1 ⁻¹' {X | y < ‖X‖} ≤ᵐ[P] ⋃ m, A m := by
    filter_upwards [he] with ω heω hω
    obtain ⟨m,hm⟩ := eventually_atTop.mp (heω hω)
    exact mem_iUnion.mpr ⟨m,mem_iInter₂.mpr hm⟩
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono_ae hm).trans ?_)).trans_eq (ENNReal.toReal_ofReal (by positivity))
  rw [ha.measure_iUnion]
  exact iSup_le hs

theorem unitBrownian_max {y : ℝ} (hy : 0 ≤ y) :
    unitBrownianLaw.real {X | y ≤ ‖X‖} ≤ 2*exp (-y^2/2) := by
  rcases hy.eq_or_lt with rfl|hy
  · simp
  have hc : Continuous (fun t : ℝ => 2*exp (-t^2/2)) := by fun_prop
  refine ge_of_tendsto (hc.continuousWithinAt (s := Iio y) (x := y)) ?_
  filter_upwards [Ioo_mem_nhdsLT hy] with t ht
  exact (measureReal_mono fun _ h => ht.2.trans_le h).trans (unitBrownian_max_lt canonical_brownian ht.1.le)

end OracleCount.PseudoRegular
