module

public import GridMiddle.Replacement

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

/-- Only upward steps of the residual need a bound. -/
theorem first_hit {f : ℕ → ℝ} {i j : ℕ} {d : ℝ} (hij : i ≤ j)
    (hi : f i < d) (hj : d ≤ f j)
    (step : ∀ k, i ≤ k → k < j → f (k+1) - f k ≤ d) :
    ∃ k ∈ Ioc i j, f k ∈ Icc d (2*d) := by
  classical
  have ex : ∃ k, i ≤ k ∧ d ≤ f k := ⟨j,hij,hj⟩
  let k := Nat.find ex
  have hk : i ≤ k ∧ d ≤ f k := Nat.find_spec ex
  have hkj : k ≤ j := Nat.find_min' ex ⟨hij,hj⟩
  have hik := hk.1.lt_of_ne (by intro he; rw [he] at hi; exact hi.not_ge hk.2)
  have prev : f (k-1) < d := lt_of_not_ge fun h =>
    Nat.find_min ex (show k-1 < k by omega) ⟨by omega,h⟩
  have h := step (k-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  exact ⟨k,⟨hik,hkj⟩,hk.2,by linarith⟩

/-- Empirical left counts can only decrease the increment of P-N. -/
theorem grid_hit_offset {n G i j : ℕ} {X : Fin n → ℝ} {B : Bins} {C d : ℝ}
    {offset : ℝ} (h : PartitionOn (OnGrid G) B) (hG : 0 < G) (hij : i ≤ j) (hjG : j ≤ G)
    (hc : ∀ x ∈ Ico ((i:ℝ)/G) ((j:ℝ)/G), histogram X B x ≤ C)
    (hd : C*((n:ℝ)/G) ≤ d)
    (hi : offset - drift X B ((i:ℝ)/G) < d) (hj : d ≤ offset - drift X B ((j:ℝ)/G)) :
    ∃ k ∈ Ioc i j, offset - drift X B ((k:ℝ)/G) ∈ Icc d (2*d) := by
  refine first_hit (f := fun k => offset - drift X B ((k:ℝ)/G)) hij hi hj ?_
  intro k hik hkj
  have hg : (0:ℝ) < G := by exact_mod_cast hG
  have mono : Monotone (fun k : ℕ => (k:ℝ)/G) := fun a b hab =>
    div_le_div_of_nonneg_right (by exact_mod_cast hab) hg.le
  have h1 := mono hik
  have h2 := mono (Nat.le_succ k)
  have h3 := mono (show k+1 ≤ j from hkj)
  have h4 : (j:ℝ)/G ≤ 1 := (div_le_one hg).mpr (by exact_mod_cast hjG)
  have ht {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
      IntervalIntegrable (histogram X B) volume x y := by
    apply (h.histogram_integrable X).mono_set
    rw [uIcc_of_le hxy,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hx hy
  have ha := ht (by positivity) h2 (h3.trans h4)
  have hb := intervalIntegral.integral_mono_on_of_le_Ioo h2 ha
    (intervalIntegrable_const (c := C)) (fun x hx => hc x ⟨h1.trans hx.1.le,hx.2.trans_le h3⟩)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  dsimp only [drift]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ht le_rfl (by positivity) (h2.trans (h3.trans h4))) ha]
  have hm := mul_le_mul_of_nonneg_left (leftCDF_mono X h2) (Nat.cast_nonneg (α := ℝ) n)
  have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)
  push_cast at hb' hm ⊢
  simp only [add_div] at hb' hm ⊢
  rw [div_eq_mul_inv (n:ℝ)] at hd
  simp only [one_div] at hb' hm ⊢
  linarith only [hb',hm,hd]

theorem grid_hit {n G i j : ℕ} {X : Fin n → ℝ} {B : Bins} {C d : ℝ}
    (h : GridMinimizer X G B) (hG : 0 < G) (hij : i ≤ j) (hjG : j ≤ G)
    (hc : ∀ x ∈ Ico ((i:ℝ)/G) ((j:ℝ)/G), histogram X B x ≤ C)
    (hd : C*((n:ℝ)/G) ≤ d)
    (hi : -drift X B ((i:ℝ)/G) < d) (hj : d ≤ -drift X B ((j:ℝ)/G)) :
    ∃ k ∈ Ioc i j, -drift X B ((k:ℝ)/G) ∈ Icc d (2*d) := by
  simpa only [zero_sub] using grid_hit_offset (offset := 0) h.valid hG hij hjG hc hd
    (by simpa only [zero_sub] using hi) (by simpa only [zero_sub] using hj)

/-- A small residual stays below the tube threshold throughout the
interior of a low-oscillation run, in the direction of increasing sites. -/
theorem no_upcrossing {n G i j : ℕ} {X : Fin n → ℝ} {B : Bins} {L R A C : ℝ}
    (h : GridMinimizer X G B) (hX : ∀ i, 0 ≤ X i) (hn : 0 < n) (hG : 0 < G)
    (hL : 0 ≤ L) (hR : R ≤ 1) (kL : IsKnot B L) (kR : IsKnot B R)
    (gR : OnGrid G R) (hA : 0 < A) (hij : i ≤ j) (hjG : j ≤ G)
    (hlA : L ≤ (i:ℝ)/G-A/n) (hrA : (j:ℝ)/G+A/n ≤ R)
    (osc : ∀ x ∈ Ico L R, ∀ y ∈ Ico L R,
      |histogram X B x - histogram X B y| ≤ A/n/128)
    (hc : ∀ x ∈ Ico ((i:ℝ)/G) ((j:ℝ)/G), histogram X B x ≤ C)
    (hd : C*((n:ℝ)/G) ≤ A^2/(16*n))
    (hi : -drift X B ((i:ℝ)/G) < A^2/(16*n)) :
    -drift X B ((j:ℝ)/G) < A^2/(16*n) := by
  by_contra! hj
  obtain ⟨k,⟨hik,hkj⟩,hk⟩ := grid_hit h hG hij hjG hc hd hi hj
  exact tube_drift h hX hn hL hR kL kR gR ⟨k,hkj.trans hjG,rfl⟩ hA
    (hlA.trans (by gcongr)) (le_trans (by gcongr) hrA) osc hk

end OracleCount.GridMiddle
