module

public import H1Counts.Local
public import TailCounts.Chains
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue

/-! A density on [0,1] that is a rescaled copy of f on a given interval [u,v], with the masses of f
on the two sides. Outside the copy it is a power function on each side. -/

open MeasureTheory Set Filter
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount
variable {f : ℝ → ℝ} {u v b l m : ℝ}

/-- An increasing function on [0,l] with prescribed end value and integral. -/
theorem ramp (hb : 0 < b) (hl : 0 < l) (hm : 0 < m) (hml : m ≤ b*l/2) :
    ∃ h h' : ℝ → ℝ, Continuous h' ∧ (∀ x, HasDerivAt h (h' x) x) ∧ h 0 = 0 ∧ h l = b ∧
      (∀ x, 0 < x → 0 < h x) ∧ (∫ x in (0:ℝ)..l, h x) = m := by
  let k := b*l/m-1
  have hk : 1 ≤ k := by
    have : 2 ≤ b*l/m := by rw [le_div_iff₀ hm]; linarith
    unfold k; linarith
  refine ⟨fun x => b*(x/l)^k, fun x => b*(1/l*k*(x/l)^(k-1)), ?_, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · have : Continuous fun x : ℝ => (x/l)^(k-1) :=
      (continuous_id.div_const l).rpow_const fun _ => .inr (by linarith)
    fun_prop
  · exact (((hasDerivAt_id x).div_const l).rpow_const (.inr hk)).const_mul b
  · simp [Real.zero_rpow (by linarith : k ≠ 0)]
  · simp [div_self hl.ne']
  · intro x hx; positivity
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div (fun x => x^k) hl.ne',
      zero_div, div_self hl.ne', integral_rpow (.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith), smul_eq_mul]
    have : k+1 = b*l/m := by unfold k; ring
    rw [this]; field_simp; ring

theorem exists_embedding (hf : SquareDensity f) (hac : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hsq : Integrable fun x => deriv f x ^ 2) (huv : u < v) (hpos : ∀ x ∈ Icc u v, 0 < f x)
    (hL : 0 < ∫ x in Iic u, f x) (hR : 0 < ∫ x in Ioi v, f x) :
    ∃ (φ γ : ℝ → ℝ) (W : ℝ), Dens φ γ ∧ 0 < W ∧ 1/2+(v-u)/W < 1 ∧
      (∀ x ∈ Icc u v, φ (1/2+(x-u)/W) = W*f x) ∧ (∀ y ∈ Ioo (0:ℝ) 1, 0 < φ y) ∧
      prim φ (1/2) = ∫ x in Iic u, f x := by
  set mL := ∫ x in Iic u, f x
  set mR := ∫ x in Ioi v, f x
  have hfu := hpos u ⟨le_rfl, huv.le⟩
  have hfv := hpos v ⟨huv.le, le_rfl⟩
  let W := max (4*(v-u)) (max (4*mL/f u) (8*mR/f v))
  have w1 : 4*(v-u) ≤ W := le_max_left _ _
  have w2 : 4*mL ≤ W*f u := (div_le_iff₀ hfu).mp ((le_max_left _ _).trans (le_max_right _ _))
  have w3 : 8*mR ≤ W*f v := (div_le_iff₀ hfv).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hW : 0 < W := by linarith
  let t := 1/2+(v-u)/W
  have ht1 : 1/2 < t := by have := sub_pos.mpr huv; unfold t; linarith [show 0 < (v-u)/W by positivity]
  have ht2 : t ≤ 3/4 := by
    have : (v-u)/W ≤ 1/4 := by rw [div_le_iff₀ hW]; linarith
    unfold t; linarith
  obtain ⟨h, h', c1, d1, z1, e1, p1, i1⟩ := ramp (b := W*f u) (l := 1/2) (m := mL) (by positivity)
    (by norm_num) hL (by linarith)
  obtain ⟨k, k', c2, d2, z2, e2, p2, i2⟩ := ramp (b := W*f v) (l := 1-t) (m := mR) (by positivity)
    (by linarith) hR (by nlinarith [mul_pos hW hfv])
  have pt (x : ℝ) (hx : x ∈ Icc (1/2) t) : u+W*(x-1/2) ∈ Icc u v := by
    have h1 : W*(x-1/2) ≤ W*((v-u)/W) := by gcongr; linarith [hx.2, show t = 1/2+(v-u)/W from rfl]
    rw [mul_div_cancel₀ _ hW.ne'] at h1
    exact ⟨by have := mul_nonneg hW.le (sub_nonneg.mpr hx.1); linarith, by linarith⟩
  let j : ℝ → ℝ := fun x => W*f (u+W*(x-1/2))
  let j' : ℝ → ℝ := fun x => W^2*deriv f (u+W*(x-1/2))
  have hdiffi (a b) : IntervalIntegrable (deriv f) volume a b := (hac a b).intervalIntegrable_deriv
  have comp {F : ℝ → ℝ} (hF : ∀ a b, IntervalIntegrable F volume a b) (a b : ℝ) :
      IntervalIntegrable (fun x => F (u+W*(x-1/2))) volume a b := by
    have h1 := ((hF (u+W*(a-1/2)) (u+W*(b-1/2))).comp_add_left (u-W/2)).comp_mul_left (c := W)
    refine (h1.congr ?_ : _) |>.mono_set ?_
    · exact fun x _ => by congr 1; ring
    · have g1 : (u+W*(a-1/2)-(u-W/2))/W = a := by field_simp; ring
      have g2 : (u+W*(b-1/2)-(u-W/2))/W = b := by field_simp; ring
      rw [g1, g2]
  have hj'i (a b) : IntervalIntegrable j' volume a b := (comp hdiffi a b).const_mul _
  have hj'2 (a b) : IntervalIntegrable (fun x => j' x ^ 2) volume a b := by
    simp only [j', mul_pow]
    exact (comp (fun a b => hsq.intervalIntegrable) a b).const_mul _
  have hjftc (a b : ℝ) : j b - j a = ∫ x in a..b, j' x := by
    have g1 := (hac (u+W*(a-1/2)) (u+W*(b-1/2))).integral_deriv_eq_sub
    have g2 := intervalIntegral.smul_integral_comp_add_mul (a := a) (b := b) (deriv f) W (u-W/2)
    have g3 (x : ℝ) : u-W/2+W*x = u+W*(x-1/2) := by ring
    simp only [g3, smul_eq_mul] at g2
    simp only [j', j]
    rw [intervalIntegral.integral_const_mul, pow_two, mul_assoc, g2, g1]; ring
  -- the pieces
  let γ : ℝ → ℝ := fun x => (Ioc 0 (1/2)).indicator h' x + (Ioc (1/2) t).indicator j' x +
    (Ioc t 1).indicator (fun x => -k' (1-x)) x
  have c3 : Continuous fun x => -k' (1-x) := by fun_prop
  have onIoc {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : IntervalIntegrable F volume a b) :
      Integrable ((Ioc a b).indicator F) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hF)
  have hγ : Integrable γ := ((onIoc (by norm_num) (c1.intervalIntegrable _ _)).add
    (onIoc ht1.le (hj'i _ _))).add (onIoc (by linarith) (c3.intervalIntegrable _ _))
  have g1 (x) (hx : x ∈ Ioc 0 (1/2)) : γ x = h' x := by
    have a1 : x ∉ Ioc (1/2) t := fun h => by linarith [h.1, hx.2]
    have a2 : x ∉ Ioc t 1 := fun h => by linarith [h.1, hx.2]
    simp only [γ, indicator_of_mem hx, indicator_of_notMem a1, indicator_of_notMem a2, add_zero]
  have g2 (x) (hx : x ∈ Ioc (1/2) t) : γ x = j' x := by
    have a1 : x ∉ Ioc 0 (1/2) := fun h => by linarith [h.2, hx.1]
    have a2 : x ∉ Ioc t 1 := fun h => by linarith [h.1, hx.2]
    simp only [γ, indicator_of_mem hx, indicator_of_notMem a1, indicator_of_notMem a2, add_zero,
      zero_add]
  have g3 (x) (hx : x ∈ Ioc t 1) : γ x = -k' (1-x) := by
    have a1 : x ∉ Ioc 0 (1/2) := fun h => by linarith [h.2, hx.1]
    have a2 : x ∉ Ioc (1/2) t := fun h => by linarith [h.2, hx.1]
    simp only [γ, indicator_of_mem hx, indicator_of_notMem a1, indicator_of_notMem a2, zero_add]
  have g4 (x) (hx : x ≤ 0 ∨ 1 < x) : γ x = 0 := by
    have a0 : x ∉ Ioc 0 (1/2) := fun h => by rcases hx with hx | hx <;> linarith [h.1, h.2]
    have a1 : x ∉ Ioc (1/2) t := fun h => by rcases hx with hx | hx <;> linarith [h.1, h.2]
    have a2 : x ∉ Ioc t 1 := fun h => by rcases hx with hx | hx <;> linarith [h.1, h.2]
    simp only [γ, indicator_of_notMem a0, indicator_of_notMem a1, indicator_of_notMem a2, add_zero]
  have hγ2 : Integrable fun x => γ x ^ 2 := by
    have : (fun x => γ x ^ 2) = fun x => (Ioc 0 (1/2)).indicator (fun x => h' x ^ 2) x +
        (Ioc (1/2) t).indicator (fun x => j' x ^ 2) x +
        (Ioc t 1).indicator (fun x => (-k' (1-x))^2) x := by
      funext x
      by_cases a0 : x ∈ Ioc 0 (1/2)
      · have a1 : x ∉ Ioc (1/2) t := fun h => by linarith [h.1, a0.2]
        have a2 : x ∉ Ioc t 1 := fun h => by linarith [h.1, a0.2]
        rw [g1 x a0, indicator_of_mem a0, indicator_of_notMem a1, indicator_of_notMem a2]; ring
      by_cases a1 : x ∈ Ioc (1/2) t
      · have a2 : x ∉ Ioc t 1 := fun h => by linarith [h.1, a1.2]
        rw [g2 x a1, indicator_of_notMem a0, indicator_of_mem a1, indicator_of_notMem a2]; ring
      by_cases a2 : x ∈ Ioc t 1
      · rw [g3 x a2, indicator_of_notMem a0, indicator_of_notMem a1, indicator_of_mem a2]; ring
      · simp only [γ]
        rw [indicator_of_notMem a0, indicator_of_notMem a1, indicator_of_notMem a2,
          indicator_of_notMem a0, indicator_of_notMem a1, indicator_of_notMem a2]; ring
    rw [this]
    exact ((onIoc (by norm_num) ((c1.pow 2).intervalIntegrable _ _)).add
      (onIoc ht1.le (hj'2 _ _))).add (onIoc (by linarith) ((c3.pow 2).intervalIntegrable _ _))
  let φ : ℝ → ℝ := fun x => ∫ y in (0:ℝ)..x, γ y
  have hφ (a b : ℝ) : φ b - φ a = ∫ x in a..b, γ x :=
    intervalIntegral.integral_interval_sub_left hγ.intervalIntegrable hγ.intervalIntegrable
  have φ0 : φ 0 = 0 := intervalIntegral.integral_same
  have congr {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, γ x = F x) :
      (∫ x in a..b, γ x) = ∫ x in a..b, F x :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => h x (by
      rwa [uIoc_of_le hab] at hx))
  have v1 (x) (hx : x ∈ Icc 0 (1/2)) : φ x = h x := by
    have a1 := hφ 0 x
    rw [congr hx.1 (F := h') fun y hy => g1 y ⟨hy.1, hy.2.trans hx.2⟩,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d1 y) (c1.intervalIntegrable _ _),
      φ0, z1] at a1
    linarith
  have v2 (x) (hx : x ∈ Icc (1/2) t) : φ x = j x := by
    have a1 := hφ (1/2) x
    rw [congr hx.1 (F := j') fun y hy => g2 y ⟨hy.1, hy.2.trans hx.2⟩, ← hjftc,
      v1 _ ⟨by norm_num, le_rfl⟩, e1] at a1
    have : j (1/2) = W*f u := by simp only [j]; rw [sub_self, mul_zero, add_zero]
    linarith
  have hut : u+W*(t-1/2) = v := by unfold t; field_simp; ring
  have v3 (x) (hx : x ∈ Icc t 1) : φ x = k (1-x) := by
    have a1 := hφ t x
    have a2 : (∫ y in t..x, -k' (1-y)) = k (1-x) - k (1-t) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => by
        have := (d2 (1-y)).comp y ((hasDerivAt_id y).const_sub 1)
        simpa using this) (c3.intervalIntegrable _ _)
    rw [congr hx.1 (F := fun x => -k' (1-x)) fun y hy => g3 y ⟨hy.1, hy.2.trans hx.2⟩, a2,
      v2 _ ⟨ht1.le, le_rfl⟩, e2] at a1
    have : j t = W*f v := by simp only [j]; rw [hut]
    linarith
  have v4 (x) (hx : x ≤ 0) : φ x = 0 := by
    have a1 := hφ x 0
    rw [congr hx (F := fun _ => 0) fun y hy => g4 y (.inl hy.2), φ0] at a1
    simpa using a1
  have v5 (x) (hx : 1 ≤ x) : φ x = 0 := by
    have a1 := hφ 1 x
    rw [congr hx (F := fun _ => 0) fun y hy => g4 y (.inr hy.1), v3 1 ⟨by linarith, le_rfl⟩,
      sub_self, z2] at a1
    simpa using a1
  have hp (y) (hy : y ∈ Ioo (0:ℝ) 1) : 0 < φ y := by
    rcases le_total y (1/2) with a | a
    · rw [v1 y ⟨hy.1.le, a⟩]; exact p1 y hy.1
    rcases le_total y t with a' | a'
    · rw [v2 y ⟨a, a'⟩]; exact mul_pos hW (hpos _ (pt y ⟨a, a'⟩))
    · rw [v3 y ⟨a', hy.2.le⟩]; exact p2 _ (by linarith [hy.2])
  have hcont : Continuous φ := hγ.continuous_primitive 0
  have m1 : (∫ x in (0:ℝ)..1/2, φ x) = mL := by
    rw [← i1]
    exact intervalIntegral.integral_congr fun x hx => v1 x (by rwa [uIcc_of_le (by norm_num)] at hx)
  have hfi : Integrable f := hf.integrable
  have m2 : (∫ x in (1/2:ℝ)..t, φ x) = ∫ x in u..v, f x := by
    rw [intervalIntegral.integral_congr (g := j) fun x hx => v2 x (by rwa [uIcc_of_le ht1.le] at hx)]
    have a2 := intervalIntegral.smul_integral_comp_add_mul (a := 1/2) (b := t) f W (u-W/2)
    have a3 (x : ℝ) : u-W/2+W*x = u+W*(x-1/2) := by ring
    simp only [a3, smul_eq_mul, sub_self, mul_zero, add_zero, hut] at a2
    simp only [j]
    rw [intervalIntegral.integral_const_mul, a2]
  have m3 : (∫ x in t..1, φ x) = mR := by
    rw [intervalIntegral.integral_congr (g := fun x => k (1-x)) fun x hx => v3 x (by
      rwa [uIcc_of_le (by linarith)] at hx), intervalIntegral.integral_comp_sub_left k 1, sub_self, i2]
  refine ⟨φ, γ, W, ⟨hcont, fun x => ?_, fun a b => hγ.intervalIntegrable,
    fun a b => hγ2.intervalIntegrable, fun a b => hφ a b, ?_⟩, hW, show t < 1 by linarith, fun x hx => ?_, hp, m1⟩
  · rcases le_or_gt x 0 with a | a
    · rw [v4 x a]
    rcases le_or_gt 1 x with a' | a'
    · rw [v5 x a']
    · exact (hp x ⟨a, a'⟩).le
  · have ci (a b) : IntervalIntegrable φ volume a b := hcont.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (ci 0 t) (ci t 1),
      ← intervalIntegral.integral_add_adjacent_intervals (ci 0 (1/2)) (ci (1/2) t), m1, m2, m3]
    have a1 := intervalIntegral.integral_Iic_sub_Iic (a := u) (b := v) (μ := volume)
      hfi.integrableOn hfi.integrableOn
    have a2 := intervalIntegral.integral_Iic_add_Ioi (b := v) (μ := volume)
      hfi.integrableOn hfi.integrableOn
    rw [hf.total] at a2
    linarith
  · have a1 : 1/2+(x-u)/W ∈ Icc (1/2) t := by
      constructor
      · have := div_nonneg (sub_nonneg.mpr hx.1) hW.le; linarith
      · have : (x-u)/W ≤ (v-u)/W := by gcongr; exact hx.2
        unfold t; linarith
    rw [v2 _ a1]
    simp only [j]
    congr 2; field_simp; ring

end OracleCount
