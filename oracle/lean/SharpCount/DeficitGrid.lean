module

public import SharpCount.Basic
import Mathlib.Tactic

/-! # Windows where the slope of the pilot is bad

If the bound W is large near y, then it is large on a whole cell of a grid of mesh about 1/T. There
are few such cells when the integral of min(1,W) is small. The points close to y then have their
times in a few windows of length one. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

/-- The cell of a grid that contains y. -/
theorem exists_cell {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ j < m, (j:ℝ)/m ≤ y ∧ y ≤ ((j:ℝ)+1)/m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rcases hy.2.lt_or_eq with h | h
  · have h0 : 0 ≤ m*y := mul_nonneg hm'.le hy.1
    refine ⟨⌊m*y⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt h0]; nlinarith
    · rw [div_le_iff₀ hm', mul_comm y]; exact Nat.floor_le h0
    · rw [le_div_iff₀ hm', mul_comm y]; exact (Nat.lt_floor_add_one _).le
  · refine ⟨m-1, by omega, ?_, ?_⟩
    · rw [h, div_le_one hm']; exact_mod_cast Nat.sub_le m 1
    · rw [h, le_div_iff₀ hm', Nat.cast_sub hm]; push_cast; linarith

/-- Few cells have a large lower bound for W. -/
theorem cells_card {W : ℝ → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) {m : ℕ} (hm : 0 < m) (J : Finset ℕ) (hJ : J ⊆ Finset.range m)
    (h : ∀ j ∈ J, ∀ z ∈ Icc ((j:ℝ)/m) (((j:ℝ)+1)/m), κ ≤ W z) :
    κ*J.card ≤ m*∫ x in (0:ℝ)..1, min 1 (W x) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h0 (x : ℝ) : 0 ≤ min 1 (W x) := le_min zero_le_one (hW0 x)
  have hi (a b : ℝ) : IntervalIntegrable (fun x => min 1 (W x)) volume a b := by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
      (measurable_const.min hW).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [Real.norm_of_nonneg (h0 x), norm_one]; exact min_le_left _ _
  have hle (j : ℕ) : (j:ℝ)/m ≤ ((j+1:ℕ):ℝ)/m := by gcongr; exact Nat.le_succ j
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)/m)
    (n := m) (f := fun x => min 1 (W x)) (μ := volume) fun j _ => hi _ _
  simp only [Nat.cast_zero, zero_div, div_self hm'.ne'] at h1
  rw [← h1]
  have h2 : (J.card:ℝ)*(κ/m) ≤ ∑ j ∈ J, ∫ x in (j:ℝ)/m..((j+1:ℕ):ℝ)/m, min 1 (W x) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
    have e : κ/m = ∫ _ in (j:ℝ)/m..((j+1:ℕ):ℝ)/m, κ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [e]
    refine intervalIntegral.integral_mono_on (hle j) intervalIntegrable_const (hi _ _)
      fun z hz => le_min hκ1 (h j hj z ?_)
    push_cast at hz; exact hz
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg hJ fun j _ _ =>
    intervalIntegral.integral_nonneg_of_forall (μ := volume) (hle j) h0
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hm'.le
  refine le_trans (le_of_eq ?_) h4
  field_simp

/-- The windows of length one in time T F that hold all points close to a point where W is large. -/
theorem exists_windows {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hf0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x)
    {hi : ℝ} (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {T : ℝ}
    (hT : 1 ≤ T) {W : ℝ → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) :
    ∃ S : Finset ℝ, (S.card:ℝ) ≤ (3*hi+1)*(2/κ)*T*∫ x in (0:ℝ)..1, min 1 (W x) ∧
      ∀ y ∈ Icc (0:ℝ) 1, (∀ z ∈ Icc (0:ℝ) 1, |y-z| ≤ 1/T → κ ≤ W z) →
      ∀ x ∈ Icc (0:ℝ) 1, |x-y| ≤ 1/T → ∃ s ∈ S, T*prim f x ∈ Icc s (s+1) := by
  classical
  have hT0 : 0 < T := by linarith
  have hi0 : 0 ≤ hi := (hf0 0 ⟨le_rfl, zero_le_one⟩).trans (hhi 0 ⟨le_rfl, zero_le_one⟩)
  -- increments of the distribution function
  have inc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      prim f a ≤ prim f b ∧ prim f b ≤ prim f a + hi*(b-a) := by
    have hI (c d : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) :
        IntervalIntegrable f volume c d :=
      (hf.mono (uIcc_subset_Icc hc hd)).intervalIntegrable
    have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.trans hb⟩
    have hb' : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab, hb⟩
    have e : prim f b - prim f a = ∫ x in a..b, f x :=
      intervalIntegral.integral_interval_sub_left (hI _ _ h00 hb') (hI _ _ h00 ha')
    have h1 : 0 ≤ ∫ x in a..b, f x := intervalIntegral.integral_nonneg hab fun x hx =>
      hf0 x ⟨ha.trans hx.1, hx.2.trans hb⟩
    have h2 : (∫ x in a..b, f x) ≤ ∫ _ in a..b, hi :=
      intervalIntegral.integral_mono_on hab (hI _ _ ha' hb') intervalIntegrable_const
        fun x hx => hhi x ⟨ha.trans hx.1, hx.2.trans hb⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    constructor <;> linarith
  set m := ⌈T⌉₊
  have hm1 : T ≤ m := Nat.le_ceil T
  have hm2 : (m:ℝ) ≤ 2*T := by linarith [(Nat.ceil_lt_add_one hT0.le).le]
  have hm' : (0:ℝ) < m := by linarith
  have hm : 0 < m := by exact_mod_cast hm'
  let J : Finset ℕ := (Finset.range m).filter fun j : ℕ =>
    ∀ z ∈ Icc ((j:ℝ)/m) (((j:ℝ)+1)/m), κ ≤ W z
  let b (j : ℕ) := T*prim f (max 0 ((j:ℝ)/m - 1/T))
  refine ⟨(J ×ˢ Finset.range (⌊3*hi⌋₊+1)).image fun p : ℕ × ℕ => b p.1 + p.2, ?_,
    fun y hy hyW x hx hxy => ?_⟩
  · have h1 := cells_card hW hW0 hκ hκ1 hm J (Finset.filter_subset _ _)
      fun j hj => (Finset.mem_filter.mp hj).2
    have hI : 0 ≤ ∫ x in (0:ℝ)..1, min 1 (W x) :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun x => le_min zero_le_one (hW0 x)
    have h2 : (((J ×ˢ Finset.range (⌊3*hi⌋₊+1)).image fun p : ℕ × ℕ => b p.1 + p.2).card:ℝ) ≤
        J.card*(⌊3*hi⌋₊+1) := by
      have := Finset.card_image_le (s := J ×ˢ Finset.range (⌊3*hi⌋₊+1))
        (f := fun p : ℕ × ℕ => b p.1 + p.2)
      rw [Finset.card_product, Finset.card_range] at this
      exact_mod_cast this
    have h3 : (⌊3*hi⌋₊:ℝ) ≤ 3*hi := Nat.floor_le (by positivity)
    have h4 : (J.card:ℝ) ≤ 2/κ*T*∫ x in (0:ℝ)..1, min 1 (W x) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_right hm2 hI)
    calc _ ≤ _ := h2
      _ ≤ (2/κ*T*∫ x in (0:ℝ)..1, min 1 (W x))*(3*hi+1) := by gcongr
      _ = _ := by ring
  · obtain ⟨j, hj, j1, j2⟩ := exists_cell hm hy
    have hmT : 1/(m:ℝ) ≤ 1/T := one_div_le_one_div_of_le hT0 hm1
    have e1 : ((j:ℝ)+1)/m = (j:ℝ)/m + 1/m := add_div _ _ _
    have hjJ : j ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, fun z hz => hyW z ⟨?_, ?_⟩ ?_⟩
      · exact (by positivity : (0:ℝ) ≤ (j:ℝ)/m).trans hz.1
      · refine hz.2.trans ?_
        rw [div_le_one hm']; exact_mod_cast hj
      · rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
    obtain ⟨x1, x2⟩ := abs_le.mp hxy
    have hl : max 0 ((j:ℝ)/m - 1/T) ≤ x := max_le hx.1 (by linarith)
    obtain ⟨i1, i2⟩ := inc (le_max_left _ _) hl hx.2
    have hlen : x - max 0 ((j:ℝ)/m - 1/T) ≤ 3*(1/T) := by
      linarith [le_max_right (0:ℝ) ((j:ℝ)/m - 1/T)]
    have h5 : 0 ≤ T*prim f x - b j := by
      have := mul_le_mul_of_nonneg_left i1 hT0.le
      simp only [b]; linarith
    have h6 : T*prim f x - b j ≤ 3*hi := by
      have h7 := mul_le_mul_of_nonneg_left (i2.trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hlen hi0) _)) hT0.le
      have e2 : T*(prim f (max 0 ((j:ℝ)/m - 1/T)) + hi*(3*(1/T))) = b j + 3*hi := by
        simp only [b]; field_simp
      linarith
    refine ⟨b j + ⌊T*prim f x - b j⌋₊, Finset.mem_image.mpr ⟨(j, ⌊T*prim f x - b j⌋₊),
      Finset.mem_product.mpr ⟨hjJ, Finset.mem_range.mpr ?_⟩, rfl⟩, ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.floor_le_floor h6)
    · linarith [Nat.floor_le h5]
    · linarith [Nat.lt_floor_add_one (T*prim f x - b j)]

end OracleCount.SharpCount
