module

public import Count.TubePath

/-! A central crossing window with a bounded terminal increment.
The Poisson sample size may differ from its mean n. -/

open MeasureTheory Set ProbabilityTheory Real Filter
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

def CoreEvent (n : ℕ) (T p d η β : ℝ) (w : Batch) : Prop :=
  GoodCrossings η β (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) w)

theorem CoreEvent.endpoint {n : ℕ} {T p d η β : ℝ} {w : Batch}
    (h : CoreEvent n T p d η β w) (hi : Function.Injective w.2)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (hd : 0 < d) (hd1 : d ≤ 1) :
    |batchZ n T w (p+d) - batchZ n T w p| ≤ 129 := by
  have hb := div_pos hd hT
  have he : windowCell (p/T) (d/T) 1 0 = zone T p (p+d) := by
    simp [zone,windowCell,add_div]
  have hs := cellData_sum (τ := windowJumps (p/T) (d/T)) (w := w) (n := 1)
    (by decide) (fun _ ht => windowJumps_mem hb ht) 1
  simp only [Finset.sum_range_one,Nat.cast_one,div_one,
    window_cellData_eq _ hb (show 0 < 1 by decide),ite_eq_left hi,he] at hs
  have hpost := h.1 1 (right_mem_Icc.mpr zero_le_one)
  have eq : batchZ n T w (p+d) - batchZ n T w p =
      postState (1/√((n:ℝ)*(d/T))) (windowJumps (p/T) (d/T) w) 1 * √d := by
    rw [batchZ_inc hT hn (by linarith),postState,← hs,block_sqrt hT hn]
    field_simp
    ring_nf
    rw [sq_sqrt hd.le]
    ring
  rw [eq,abs_mul,abs_of_nonneg (sqrt_nonneg d)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sqrt_le_one.mpr hd1)).trans hpost

def CoreLaw (η β d : ℝ) : Prop :=
  ∃ N : ℝ, ∀ (n : ℕ) (T p : ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 → 0 ≤ p → p+d ≤ T →
    ∃ E : Set Batch, MeasurableSet[regionField (zone T p (p+d))] E ∧
      1/512 ≤ (batchLaw n).real E ∧ ∀ w ∈ E, CoreEvent n T p d η β w ∧
        |batchZ n T w (p+d) - batchZ n T w p| ≤ 129

theorem core_law : ∃ η β : ℝ, 0 < η ∧ 0 < β ∧ ∀ d : ℝ, 0 < d → d ≤ 1 → CoreLaw η β d := by
  obtain ⟨η,β,ε,hη,hβ,hε,h⟩ := window_crossings
  refine ⟨η,β,hη,hβ,?_⟩
  intro d hd hd1
  refine ⟨(1 + 1/ε)/√d,?_⟩
  intro n T p hT1 hN hn hp hpt
  have hT : 0 < T := by linarith
  have H := (div_le_iff₀ (sqrt_pos.mpr hd)).mp hN
  have h1 : 1 ≤ T*√d := by linarith [show 0 < 1/ε by positivity]
  have h2 : 1/ε < T*√d := by linarith
  let e := 1/√((n:ℝ)*(d/T))
  have he : 0 < e := by unfold e; rw [block_sqrt hT hn]; positivity
  have he1 : e ≤ 1 := by unfold e; rw [block_sqrt hT hn]; exact (div_le_one (by positivity)).mpr h1
  have he2 : e < ε := by
    unfold e
    rw [block_sqrt hT hn,div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hε).mp h2
  have hr : ((n:ℝ≥0):ℝ)*(d/T) = 1/e^2 := by
    unfold e
    rw [NNReal.coe_natCast,one_div,one_div,inv_pow,inv_inv,
      sq_sqrt (by positivity : 0 ≤ (n:ℝ)*(d/T))]
  have hb := div_pos hd hT
  obtain ⟨E,hm,hp',hE⟩ := h n (p/T) (d/T) e (by positivity) hb
    (by rw [← add_div]; exact (div_le_one hT).mpr hpt) he he1 hr he2
  have hm' : MeasurableSet[regionField (zone T p (p+d))] E := by
    rw [zone,add_div]
    exact window_region _ hb _ hm
  refine ⟨E ∩ {w | Function.Injective w.2},hm'.inter (region_simple _),?_,?_⟩
  · refine hp'.trans_eq (measureReal_congr ?_)
    filter_upwards [poissonSample_injective (μ := uniformTime) n] with w hw
    simp [hw]
  · rintro w ⟨hw,hi⟩
    have hg : CoreEvent n T p d η β w := hE w hw
    exact ⟨hg,hg.endpoint hi hT hn hd hd1⟩

end OracleCount
