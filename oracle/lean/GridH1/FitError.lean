module

public import GridH1.Counts
public import GridH1.Level
public import GridCounts.GridEnergy

/-! # The fit error in windows of Q grid cells

By Cauchy-Schwarz the integral of (histogram - f) over any part of a window of Q cells is small,
unless n times the loss inside the window is above one. There are at most Q n loss such windows. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop}

/-- The loss inside one grid cell. -/
def cellErr (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (G e : ℕ) : ℝ :=
  ∫ z in ((e:ℝ)/G)..(((e+1:ℕ):ℝ)/G), (histogram X B z - f z)^2

def fitErr (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (l r : ℝ) : ℝ :=
  (n:ℝ)*∫ z in l..r, (histogram X B z - f z)

theorem hist_part (h : PartitionOn allowed B) (X : Fin n → ℝ) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : IntervalIntegrable (histogram X B) volume l r := by
  refine (h.histogram_integrable X).mono_set ?_
  rw [uIcc_of_le hlr, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr

theorem error_part (h : PartitionOn allowed B) (hf : Continuous f) (X : Fin n → ℝ) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    IntervalIntegrable (fun z => histogram X B z - f z) volume l r ∧
      IntervalIntegrable (fun z => (histogram X B z - f z)^2) volume l r := by
  refine ⟨(hist_part h X hl hlr hr).sub (hf.intervalIntegrable l r), ?_⟩
  refine ((h.integrate X (fun c z => (c - f z) ^ 2) (by intro c; fun_prop)).1).mono_set ?_
  rw [uIcc_of_le hlr, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr

theorem cellErr_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (G e : ℕ) : 0 ≤ cellErr f X B G e :=
  intervalIntegral.integral_nonneg (grid_le G (Nat.le_succ e)) fun _ _ => sq_nonneg _

theorem cellErr_sum (h : PartitionOn allowed B) (hf : Continuous f) (hG : 0 < G) (e q : ℕ)
    (hq : e+q ≤ G) : ∑ j ∈ Finset.range q, cellErr f X B G (e+j) =
      ∫ z in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), (histogram X B z - f z)^2 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  exact intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun z => (histogram X B z - f z)^2) (a := fun j : ℕ => ((e+j:ℕ):ℝ)/G) (n := q)
    fun j hj => (error_part h hf X (by positivity) (grid_le G (by omega))
      ((div_le_one hG').mpr (by exact_mod_cast (by omega : e+(j+1) ≤ G)))).2

theorem cellErr_total (h : PartitionOn allowed B) (hf : Continuous f) (hG : 0 < G) :
    ∑ e ∈ Finset.range G, cellErr f X B G e = lossOf f X B := by
  have hG' : (G:ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  have h1 := cellErr_sum (X := X) h hf hG 0 G (by omega)
  simp only [Nat.zero_add, Nat.cast_zero, zero_div, div_self hG'] at h1
  rw [h1]; exact h.histLoss_cont X hf

/-- Cauchy-Schwarz on a window. -/
theorem fitErr_sq (h : PartitionOn allowed B) (hf : Continuous f) (hG : 0 < G) {e q : ℕ}
    (hq : e+q ≤ G) {x y : ℝ} (hx : (e:ℝ)/G ≤ x) (hxy : x ≤ y) (hy : y ≤ ((e+q:ℕ):ℝ)/G) :
    fitErr f X B x y^2 ≤ (n:ℝ)/G*q*(n*∑ j ∈ Finset.range q, cellErr f X B G (e+j)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h0 : 0 ≤ (e:ℝ)/G := by positivity
  have h1 : ((e+q:ℕ):ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hq)
  rw [cellErr_sum h hf hG e q hq]
  rcases hxy.eq_or_lt with rfl | hlt
  · unfold fitErr
    rw [intervalIntegral.integral_same, mul_zero, zero_pow two_ne_zero]
    have : 0 ≤ ∫ z in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), (histogram X B z - f z)^2 :=
      intervalIntegral.integral_nonneg (hx.trans hy) fun _ _ => sq_nonneg _
    positivity
  obtain ⟨i1, i2⟩ := error_part h hf X (h0.trans hx) hxy (hy.trans h1)
  have hc := integral_cauchy hlt i1 i2
  have hmono : ∫ z in x..y, (histogram X B z - f z)^2 ≤
      ∫ z in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), (histogram X B z - f z)^2 :=
    intervalIntegral.integral_mono_interval hx hxy hy (ae_of_all _ fun _ => sq_nonneg _)
      (error_part h hf X h0 (hx.trans (hxy.trans hy)) h1).2
  have hw : y-x ≤ q/G := by
    have : ((e+q:ℕ):ℝ)/G = (e:ℝ)/G+q/G := by push_cast; ring
    linarith
  have hnn : 0 ≤ ∫ z in x..y, (histogram X B z - f z)^2 :=
    intervalIntegral.integral_nonneg hxy fun _ _ => sq_nonneg _
  unfold fitErr
  rw [mul_pow]
  calc _ ≤ (n:ℝ)^2*((q/G)*∫ z in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), (histogram X B z - f z)^2) := by
        refine mul_le_mul_of_nonneg_left (hc.trans ?_) (sq_nonneg _)
        exact mul_le_mul hw hmono hnn (by positivity)
    _ = _ := by ring

/-- Windows of Q cells with much loss. -/
def steepAt (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (G Q : ℕ) : Finset ℕ :=
  (Finset.range G).filter fun e => e+Q ≤ G ∧
    1 < (n:ℝ)*∑ j ∈ Finset.range Q, cellErr f X B G (e+j)

theorem steepAt_card (h : PartitionOn allowed B) (hf : Continuous f) (hG : 0 < G) (Q : ℕ) :
    ((steepAt f X B G Q).card:ℝ) ≤ Q*(n*lossOf f X B) := by
  let S := steepAt f X B G Q
  calc (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ e ∈ S, (n:ℝ)*∑ j ∈ Finset.range Q, cellErr f X B G (e+j) :=
      Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2.2.le
    _ = n*∑ j ∈ Finset.range Q, ∑ e ∈ S, cellErr f X B G (e+j) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ n*∑ _ ∈ Finset.range Q, lossOf f X B := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (Nat.cast_nonneg n)
      rw [← cellErr_total (X := X) h hf hG,
        ← Finset.sum_image (f := cellErr f X B G) (g := fun e => e+j)
          fun a _ b _ hab => Nat.add_right_cancel hab]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => cellErr_nonneg f X B G e
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_filter.mp he).2.1
      have := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    _ = _ := by simp; ring

/-- The drift changes by the local fluctuation minus the local fit error. -/
theorem drift_part (h : PartitionOn allowed B) (hf : Continuous f) (X : Fin n → ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : drift X B y - drift X B x =
      ((n:ℝ)*leftCDF X y - n*prim f y - (n*leftCDF X x - n*prim f x)) - fitErr f X B x y := by
  unfold drift fitErr
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hist_part h X le_rfl hx (hxy.trans hy)) (hist_part h X hx hxy hy),
    intervalIntegral.integral_sub (hist_part h X hx hxy hy) (hf.intervalIntegrable x y),
    ← prim_sub hf]
  ring

end OracleCount.GridH1
