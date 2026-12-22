module

public import GridCounts.Strip
public import GridCounts.CellMax

/-! The integrated squared error, split over the grid cells, controls the
difference between the fit and the density over windows of Q cells. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop}

def cellError (X : Fin n → ℝ) (B : Bins) (G e : ℕ) : ℝ :=
  ∫ z in ((e:ℝ)/G)..(((e+1:ℕ):ℝ)/G), (histogram X B z - density z)^2

def fitError (X : Fin n → ℝ) (B : Bins) (l r : ℝ) : ℝ :=
  (n:ℝ)*∫ z in l..r, (histogram X B z - density z)

theorem PartitionOn.error_intervals (h : PartitionOn allowed B) (X : Fin n → ℝ) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    IntervalIntegrable (fun z => histogram X B z - density z) volume l r ∧
    IntervalIntegrable (fun z => (histogram X B z - density z)^2) volume l r := by
  have hf : Continuous density := by unfold density; fun_prop
  have hs : uIcc l r ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hlr,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr
  exact ⟨((h.histogram_integrable X).mono_set hs).sub (hf.intervalIntegrable l r),(h.loss_integrable X).mono_set hs⟩

theorem cellError_nonneg (hG : 0 < G) (e : ℕ) : 0 ≤ cellError X B G e := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  refine intervalIntegral.integral_nonneg ?_ fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right (by push_cast; linarith) hG'.le

theorem PartitionOn.cellError_sum (h : PartitionOn allowed B) (hG : 0 < G) (e q : ℕ) (hq : e+q ≤ G) :
    ∑ j ∈ Finset.range q, cellError X B G (e+j) =
      ∫ z in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), (histogram X B z - density z)^2 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun z => (histogram X B z - density z)^2) (a := fun j : ℕ => ((e+j:ℕ):ℝ)/G) (n := q) (by
      intro j hj
      refine (h.error_intervals X (by positivity) (div_le_div_of_nonneg_right ?_ hG'.le)
        ((div_le_one hG').mpr ?_)).2
      · exact_mod_cast (by omega : e+j ≤ e+(j+1))
      · exact_mod_cast (by omega : e+(j+1) ≤ G))
  exact h1

theorem PartitionOn.cellError_total (h : PartitionOn allowed B) (hG : 0 < G) :
    ∑ e ∈ Finset.range G, cellError X B G e = totalLoss X B := by
  have hG' : (G:ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  have h1 := h.cellError_sum (X := X) hG 0 G (by omega)
  simp only [Nat.zero_add,Nat.cast_zero,zero_div,div_self hG'] at h1
  rw [h1,h.totalLoss_eq]

/-- Cauchy–Schwarz on a window. -/
theorem PartitionOn.fitError_sq (h : PartitionOn allowed B) (hG : 0 < G) {e q : ℕ} (hq : e+q ≤ G) {x y : ℝ}
    (hx : (e:ℝ)/G ≤ x) (hxy : x ≤ y) (hy : y ≤ ((e+q:ℕ):ℝ)/G) :
    fitError X B x y^2 ≤ (n:ℝ)/G*q*(n*∑ j ∈ Finset.range q, cellError X B G (e+j)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h0 : 0 ≤ (e:ℝ)/G := by positivity
  have h1 : ((e+q:ℕ):ℝ)/G ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hq)
  rw [h.cellError_sum hG e q hq]
  rcases hxy.eq_or_lt with rfl|hlt
  · unfold fitError
    rw [intervalIntegral.integral_same,mul_zero,zero_pow two_ne_zero]
    have : 0 ≤ ∫ z in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), (histogram X B z - density z)^2 :=
      intervalIntegral.integral_nonneg (hx.trans hy) fun _ _ => sq_nonneg _
    positivity
  obtain ⟨i1,i2⟩ := h.error_intervals X (h0.trans hx) hxy (hy.trans h1)
  have hc := integral_cauchy hlt i1 i2
  have hmono : ∫ z in x..y, (histogram X B z - density z)^2 ≤
      ∫ z in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), (histogram X B z - density z)^2 :=
    intervalIntegral.integral_mono_interval hx hxy hy (ae_of_all _ fun _ => sq_nonneg _)
      (h.error_intervals X h0 (hx.trans (hxy.trans hy)) h1).2
  have hw : y-x ≤ q/G := by
    have : ((e+q:ℕ):ℝ)/G = (e:ℝ)/G+q/G := by push_cast; ring
    linarith
  have hnn : 0 ≤ ∫ z in x..y, (histogram X B z - density z)^2 :=
    intervalIntegral.integral_nonneg hxy fun _ _ => sq_nonneg _
  unfold fitError
  rw [mul_pow]
  calc _ ≤ (n:ℝ)^2*((q/G)*∫ z in ((e:ℝ)/G)..(((e+q:ℕ):ℝ)/G), (histogram X B z - density z)^2) := by
        refine mul_le_mul_of_nonneg_left (hc.trans ?_) (sq_nonneg _)
        exact mul_le_mul hw hmono hnn (by positivity)
    _ = _ := by ring

/-- Windows of Q cells over which the fit differs much from the density. -/
def steepStarts (X : Fin n → ℝ) (B : Bins) (G Q : ℕ) (a : ℝ) : Finset ℕ :=
  (Finset.range G).filter fun e => e+Q ≤ G ∧ a < |fitError X B ((e:ℝ)/G) (((e+Q:ℕ):ℝ)/G)|

theorem PartitionOn.steep_le (h : PartitionOn allowed B) (hG : 0 < G) (hn : 0 < n) {Q : ℕ} (hQ : 0 < Q) :
    ((steepStarts X B G Q (√((n:ℝ)/G)*√(Q:ℝ))).card:ℝ) ≤ Q*(n*totalLoss X B) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  let S := steepStarts X B G Q (√((n:ℝ)/G)*√(Q:ℝ))
  have h1 (e : ℕ) (he : e ∈ S) : 1 ≤ (n:ℝ)*∑ j ∈ Finset.range Q, cellError X B G (e+j) := by
    obtain ⟨_,h2,h3⟩ := Finset.mem_filter.mp he
    have h4 := h.fitError_sq (X := X) hG h2 le_rfl
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right e Q) hG'.le) le_rfl
    have h5 : (√((n:ℝ)/G)*√(Q:ℝ))^2 ≤ fitError X B ((e:ℝ)/G) (((e+Q:ℕ):ℝ)/G)^2 := by
      rw [← sq_abs (fitError _ _ _ _)]
      exact pow_le_pow_left₀ (by positivity) h3.le 2
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt hQ'.le] at h5
    have h6 := h5.trans h4
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact h6) (by positivity : 0 < (n:ℝ)/G*Q)
  calc (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ e ∈ S, (n:ℝ)*∑ j ∈ Finset.range Q, cellError X B G (e+j) := Finset.sum_le_sum h1
    _ = n*∑ j ∈ Finset.range Q, ∑ e ∈ S, cellError X B G (e+j) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ n*∑ _ ∈ Finset.range Q, totalLoss X B := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hn'.le
      rw [← h.cellError_total (X := X) hG,← Finset.sum_image (f := cellError X B G) (g := fun e => e+j)
        fun a _ b _ hab => Nat.add_right_cancel hab]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => cellError_nonneg hG e
      intro x hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_filter.mp he).2.1
      have := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    _ = _ := by simp; ring

/-- The drift changes by the local fluctuation minus the local fit error. -/
theorem PartitionOn.drift_sub (h : PartitionOn allowed B) (X : Fin n → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    drift X B y - drift X B x = ((n:ℝ)*leftCDF X y - n*cdf y - (n*leftCDF X x - n*cdf x)) - fitError X B x y := by
  have hf : Continuous density := by unfold density; fun_prop
  have hs {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : IntervalIntegrable (histogram X B) volume l r := by
    refine (h.histogram_integrable X).mono_set ?_
    rw [uIcc_of_le hlr,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr
  unfold drift fitError
  rw [← intervalIntegral.integral_add_adjacent_intervals (hs le_rfl hx (hxy.trans hy)) (hs hx hxy hy),
    intervalIntegral.integral_sub (hs hx hxy hy) (hf.intervalIntegrable x y),integral_density]
  ring

end OracleCount
