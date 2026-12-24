module

public import SlopeSeries.Quad

/-! # Gram and Schmidt on [0,1]

`orthoOf g` orthonormalizes g₀, g₁, ... in L²[0,1], as the program does. `quad_system`: for 1, x, x² and
the cosines the result is a `System`. `cos_system`: so are the cosines alone. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeSeries
open GeneralPilot SharpRisk FrequencyRule SlopeRule
variable {g : ℕ → ℝ → ℝ}

/-- g_i minus its projection on the earlier functions, divided by its norm. -/
def orthoOf (g : ℕ → ℝ → ℝ) (i : ℕ) : ℝ → ℝ :=
  let u : ℝ → ℝ := fun x => g i x - ∑ j : Fin i, (∫ t in (0:ℝ)..1, g i t * orthoOf g j t) * orthoOf g j x
  fun x => u x / √(∫ t in (0:ℝ)..1, u t ^ 2)
termination_by i
decreasing_by all_goals exact j.2

/-- g_i minus its projection on the earlier functions. -/
def resid (g : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  g i x - ∑ j ∈ Finset.range i, (∫ t in (0:ℝ)..1, g i t * orthoOf g j t) * orthoOf g j x

theorem orthoOf_eq (g : ℕ → ℝ → ℝ) (i : ℕ) :
    orthoOf g i = fun x => resid g i x / √(∫ t in (0:ℝ)..1, resid g i t ^ 2) := by
  have e : resid g i = fun x => g i x - ∑ j : Fin i,
      (∫ t in (0:ℝ)..1, g i t * orthoOf g j t) * orthoOf g j x := by
    funext x
    rw [resid, Finset.sum_range fun j => (∫ t in (0:ℝ)..1, g i t * orthoOf g j t) * orthoOf g j x]
  rw [e, orthoOf]

/-- What one step of the induction gives. -/
structure Step (g : ℕ → ℝ → ℝ) (i : ℕ) : Prop where
  comb : ∃ t : ℕ → ℝ, ∀ N, i < N → ∀ x, orthoOf g i x = ∑ j ∈ Finset.range N, t j * g j x
  pos : 0 < ∫ t in (0:ℝ)..1, resid g i t ^ 2
  one : ∫ x in (0:ℝ)..1, orthoOf g i x ^ 2 = 1
  orth : ∀ j < i, ∫ x in (0:ℝ)..1, orthoOf g j x * orthoOf g i x = 0

theorem step (hg : ∀ i, Continuous (g i)) (hi : ∀ (i : ℕ) (t : ℕ → ℝ),
    ∫ x in (0:ℝ)..1, (∑ j ∈ Finset.range (i+1), t j * g j x) ^ 2 = 0 → t i = 0) (i : ℕ) : Step g i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  choose! T hT using fun k (hk : k < i) => (ih k hk).comb
  have hc (k : ℕ) (hk : k < i) : Continuous (orthoOf g k) := by
    have : orthoOf g k = fun x => ∑ j ∈ Finset.range i, T k j * g j x := funext (hT k hk i hk)
    rw [this]; fun_prop
  set c := fun k => ∫ t in (0:ℝ)..1, g i t * orthoOf g k t with hcdef
  let s (j : ℕ) : ℝ := if j = i then 1 else if j < i then -∑ k ∈ Finset.range i, c k * T k j else 0
  have hs : ∀ N, i < N → ∀ x, resid g i x = ∑ j ∈ Finset.range N, s j * g j x := by
    intro N hN x
    have h1 : ∑ j ∈ Finset.range N, s j * g j x = ∑ j ∈ Finset.range (i+1), s j * g j x := by
      refine (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
      have : i < j := by simpa using hj
      simp only [s]
      rw [ite_eq_right this.ne', ite_eq_right this.not_gt, zero_mul]
    rw [h1, Finset.sum_range_succ]
    have h2 : ∑ j ∈ Finset.range i, s j * g j x =
        -∑ k ∈ Finset.range i, c k * orthoOf g k x := by
      rw [← Finset.sum_neg_distrib]
      have h3 (j) (hj : j ∈ Finset.range i) : s j * g j x =
          ∑ k ∈ Finset.range i, -(c k * (T k j * g j x)) := by
        have hj := Finset.mem_range.mp hj
        simp only [s]
        rw [ite_eq_right hj.ne, ite_eq_left hj, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl h3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hT k (Finset.mem_range.mp hk) i
        (Finset.mem_range.mp hk)]
    have h4 : s i = 1 := by simp [s]
    rw [h2, h4, resid]; ring
  have hrc : Continuous (resid g i) := by
    have : resid g i = fun x => ∑ j ∈ Finset.range (i+1), s j * g j x :=
      funext (hs _ (Nat.lt_succ_self i))
    rw [this]; fun_prop
  have hpos : 0 < ∫ t in (0:ℝ)..1, resid g i t ^ 2 := by
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
      fun h0 => ?_
    have h1 : ∫ x in (0:ℝ)..1, (∑ j ∈ Finset.range (i+1), s j * g j x) ^ 2 = 0 := by
      refine Eq.trans ?_ h0.symm
      exact intervalIntegral.integral_congr fun x _ => by
        simp only [hs _ (Nat.lt_succ_self i) x]
    have h2 := hi i s h1
    simp [s] at h2
  have hr := Real.sq_sqrt hpos.le
  have hr0 : √(∫ t in (0:ℝ)..1, resid g i t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨⟨fun j => s j / √(∫ t in (0:ℝ)..1, resid g i t ^ 2), fun N hN x => ?_⟩, hpos, ?_, ?_⟩
  · rw [orthoOf_eq]
    simp only
    rw [hs N hN x, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [orthoOf_eq]
    simp only [div_pow, intervalIntegral.integral_div, hr]
    exact div_self hpos.ne'
  · intro j hj
    rw [orthoOf_eq g i]
    simp only [mul_div_assoc', intervalIntegral.integral_div]
    rw [div_eq_zero_iff]; left
    have hcj := hc j hj
    have e : ∀ x, orthoOf g j x * resid g i x = g i x * orthoOf g j x -
        ∑ k ∈ Finset.range i, c k * (orthoOf g j x * orthoOf g k x) := fun x => by
      rw [resid, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by simp only [c]; ring
    simp_rw [e]
    have i1 (k) (hk : k ∈ Finset.range i) : IntervalIntegrable
        (fun x => c k * (orthoOf g j x * orthoOf g k x)) volume 0 1 :=
      (continuous_const.mul (hcj.mul (hc k (Finset.mem_range.mp hk)))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => ∑ k ∈ Finset.range i,
        c k * (orthoOf g j x * orthoOf g k x)) volume 0 1 := by
      refine Continuous.intervalIntegrable (continuous_finsetSum _ fun k hk => ?_) _ _
      exact continuous_const.mul (hcj.mul (hc k (Finset.mem_range.mp hk)))
    have i3 : IntervalIntegrable (fun x => g i x * orthoOf g j x) volume 0 1 :=
      ((hg i).mul hcj).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i3 i2,
      intervalIntegral.integral_finsetSum i1, Finset.sum_eq_single j]
    · have h1 := (ih j hj).one
      simp only [sq] at h1
      rw [intervalIntegral.integral_const_mul, h1, mul_one, sub_eq_zero]
    · intro k hk hkj
      rw [intervalIntegral.integral_const_mul]
      rcases lt_or_gt_of_ne hkj with h | h
      · have := (ih j hj).orth k h
        simp_rw [mul_comm (orthoOf g k _)] at this
        rw [this, mul_zero]
      · rw [(ih k (Finset.mem_range.mp hk)).orth j h, mul_zero]
    · exact fun h => absurd (Finset.mem_range.mpr hj) h

theorem step_ortho (h : ∀ i, Step g i) (j k : ℕ) :
    ∫ x in (0:ℝ)..1, orthoOf g j x * orthoOf g k x = if j = k then 1 else 0 := by
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · rw [ite_eq_right hjk.ne, (h k).orth j hjk]
  · have := (h j).one
    simp only [sq] at this
    rw [ite_eq_left rfl, this]
  · rw [ite_eq_right hjk.ne']
    have := (h j).orth k hjk
    simp_rw [mul_comm (orthoOf g k _)] at this
    exact this

/-- The functions are combinations of the orthonormal ones. -/
theorem step_inv (h : ∀ i, Step g i) {i N : ℕ} (hN : i < N) :
    ∃ t : ℕ → ℝ, ∀ x, g i x = ∑ j ∈ Finset.range N, t j * orthoOf g j x := by
  set r := √(∫ t in (0:ℝ)..1, resid g i t ^ 2) with hrdef
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (h i).pos).ne'
  let t (j : ℕ) : ℝ := if j = i then r else if j < i then ∫ t in (0:ℝ)..1, g i t * orthoOf g j t else 0
  refine ⟨t, fun x => ?_⟩
  have h1 : ∑ j ∈ Finset.range N, t j * orthoOf g j x = ∑ j ∈ Finset.range (i+1), t j * orthoOf g j x := by
    refine (Finset.sum_subset (Finset.range_mono hN) fun j _ hj => ?_).symm
    have : i < j := by simpa using hj
    simp only [t]
    rw [ite_eq_right this.ne', ite_eq_right this.not_gt, zero_mul]
  have h2 : t i = r := by simp [t]
  have h3 : r * orthoOf g i x = resid g i x := by
    rw [orthoOf_eq]; simp only; rw [← hrdef]; field_simp
  have h4 : ∑ j ∈ Finset.range i, t j * orthoOf g j x =
      ∑ j ∈ Finset.range i, (∫ t in (0:ℝ)..1, g i t * orthoOf g j t) * orthoOf g j x := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    simp only [t]
    rw [ite_eq_right hj.ne, ite_eq_left hj]
  rw [h1, Finset.sum_range_succ, h2, h3, h4, resid]; ring

/-! ### The two systems -/

/-- 1, x, x² and the cosines, orthonormalized in this order. -/
def quadBasis : ℕ → ℝ → ℝ := orthoOf quadCos

theorem quad_step (i : ℕ) : Step quadCos i := by
  refine step (fun i => (quadCos_smooth i).continuous) (fun i t h => ?_) i
  let t' (j : ℕ) := if j < i+1 then t j else 0
  have e (x : ℝ) : quadSum i t' x = ∑ j ∈ Finset.range (i+1), t j * quadCos j x := by
    rw [quadSum, ← Finset.sum_subset (Finset.range_mono (by omega : i+1 ≤ i+3))]
    · exact Finset.sum_congr rfl fun j hj => by
        simp only [t']; rw [ite_eq_left (Finset.mem_range.mp hj)]
    · intro j _ hj
      simp only [t']; rw [ite_eq_right (by simpa using hj), zero_mul]
  have h1 := quad_indep (m := i) t' (by simp_rw [e]; exact h) i (by omega)
  simpa [t'] using h1

theorem quad_system : System quadBasis 2 820 := by
  have hs := quad_step
  have hsm (k : ℕ) : ContDiff ℝ 1 (quadBasis k) := by
    obtain ⟨t, ht⟩ := (hs k).comb
    have : quadBasis k = fun x => ∑ j ∈ Finset.range (k+1), t j * quadCos j x :=
      funext (ht _ (Nat.lt_succ_self k))
    rw [this]
    exact ContDiff.sum fun j _ => contDiff_const.mul (quadCos_smooth j)
  refine ⟨by norm_num, ?_, hsm, step_ortho hs, ?_, ?_⟩
  · have e : resid quadCos 0 = fun _ => 1 := by funext x; simp [resid, quadCos]
    rw [quadBasis, orthoOf_eq, e]; simp
  · filter_upwards [eventually_ge_atTop 3] with i hi b
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i-2, by omega⟩
    choose T hT using fun k => (hs k).comb
    let t (j : ℕ) := ∑ k ∈ Finset.Icc 1 (m+2), b k * T k j
    have e : quadSum m t = fun x => ∑ k ∈ Finset.Icc 1 (m+2), b k * quadBasis k x := by
      funext x
      simp only [quadSum, t, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [quadBasis, hT k (m+3) (by have := (Finset.mem_Icc.mp hk).2; omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e1 : slopeOf quadBasis (m+2) b = deriv (quadSum m t) := by
      funext x
      rw [e]
      exact (HasDerivAt.fun_sum (u := Finset.Icc 1 (m+2)) (A := fun k x => b k * quadBasis k x)
        (A' := fun k => b k * deriv (quadBasis k) x) (x := x) fun k _ =>
        (((hsm k).differentiable one_ne_zero x).hasDerivAt).const_mul _).deriv.symm
    have e2 : ∫ x in (0:ℝ)..1, quadSum m t x ^ 2 = ∑ k ∈ Finset.Icc 1 (m+2), b k ^ 2 := by
      rw [e]
      exact ortho_sq (fun k _ => (hsm k).continuous) (fun j _ k _ => step_ortho hs j k) b
    have h1 := quad_bernstein (m := m) (by omega) t
    rw [e2] at h1
    rw [e1]
    have h2 : 0 ≤ ∑ k ∈ Finset.Icc 1 (m+2), b k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine h1.trans ?_
    gcongr
    exact_mod_cast Nat.le_add_right m 2
  · rintro m (_ | k) hk
    · obtain ⟨t, ht⟩ := step_inv hs (show 0 < m+2+1 by omega)
      exact ⟨t, fun x => by rw [cosB_zero]; exact ht x⟩
    · exact step_inv hs (show k+3 < m+2+1 by omega)

theorem cos_system : System cosB 0 10 := by
  refine ⟨by norm_num, funext cosB_zero, cosB_smooth, cosB_ortho, .of_forall fun m b => ?_, ?_⟩
  · have e : slopeOf cosB m b = fun x => ∑ k ∈ Finset.Icc 1 m, -(Real.pi * k) * b k * sinB k x := by
      funext x
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(cosB_deriv (Finset.mem_Icc.mp hk).1 x).deriv]; ring
    rw [e, ortho_sq (fun k _ => sinB_cont k) (sin_ortho m), Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have h1 := weight_le (m := 0) (M := m) (k := k)
      (Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hk))
    rw [mul_pow, neg_sq]
    gcongr
  · intro m k hk
    refine ⟨fun j => if j = k then 1 else 0, fun x => ?_⟩
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]

end OracleCount.SlopeSeries
