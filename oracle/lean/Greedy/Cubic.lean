import Greedy.Shares
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Greedy children have equal shares up to the third power of the width

Theorem 2, second part, of oracle/entries/greedy.md, and Theorem 1(d) of oracle/notes/greedy-one-bin.md.
Expand f and |f'|^(2/3) at the middle of the bin. The best cut and the point that halves the integral of
|f'|^(2/3) agree up to the fourth power of the width. -/

open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace GreedyShares
variable {f g : ℝ → ℝ} {a c u A D M : ℝ}

/-- F 0, F 1, … are successive derivatives on S. -/
def Chain (F : ℕ → ℝ → ℝ) (S : Set ℝ) (n : ℕ) : Prop :=
  ∀ k < n, ∀ x ∈ S, HasDerivWithinAt (F k) (F (k+1) x) S x

theorem step {H H' : ℝ → ℝ} {z x : ℝ} {k : ℕ} (hM : 0 ≤ M) (hz : z ∈ Icc A D) (hx : x ∈ Icc A D)
    (hd : ∀ y ∈ Icc A D, HasDerivWithinAt H (H' y) (Icc A D) y)
    (hb : ∀ y ∈ Icc A D, |H' y| ≤ M*|y-z|^k) (h0 : H z = 0) : |H x| ≤ M*|x-z|^(k+1) := by
  have hs : uIcc z x ⊆ Icc A D := uIcc_subset_Icc hz hx
  have := (convex_uIcc z x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := H) (f' := H')
    (C := M*|x-z|^k) (fun y hy => (hd y (hs hy)).mono hs) (fun y hy => (hb y (hs hy)).trans (by
      gcongr M*?_^k
      exact abs_sub_left_of_mem_uIcc hy)) left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this.trans_eq (by ring)

theorem Chain.tail {F : ℕ → ℝ → ℝ} {S : Set ℝ} {n : ℕ} (h : Chain F S (n+1)) : Chain (fun k => F (k+1)) S n :=
  fun k hk => h (k+1) (by omega)

section Taylor
variable {F : ℕ → ℝ → ℝ} {z x : ℝ}

theorem taylor1 (h : Chain F (Icc A D) 1) (hM : ∀ y ∈ Icc A D, |F 1 y| ≤ M) (hz : z ∈ Icc A D) (hx : x ∈ Icc A D) :
    |F 0 x - F 0 z| ≤ M*|x-z| := by
  have := step (H := fun x => F 0 x - F 0 z) (k := 0) ((abs_nonneg _).trans (hM z hz)) hz hx
    (fun y hy => (h 0 (by omega) y hy).sub_const _) (by simpa using hM) (sub_self _)
  simpa using this

theorem taylor2 (h : Chain F (Icc A D) 2) (hM : ∀ y ∈ Icc A D, |F 2 y| ≤ M) (hz : z ∈ Icc A D) (hx : x ∈ Icc A D) :
    |F 0 x - (F 0 z + F 1 z*(x-z))| ≤ M*|x-z|^2 := by
  refine step (H := fun x => F 0 x - (F 0 z + F 1 z*(x-z))) (H' := fun y => F 1 y - F 1 z) (k := 1)
    ((abs_nonneg _).trans (hM z hz)) hz hx (fun y hy => ?_) (fun y hy => ?_) (by ring)
  · exact ((h 0 (by omega) y hy).sub ((((hasDerivWithinAt_id y _).sub_const z).const_mul (F 1 z)).const_add _)).congr_deriv (by ring)
  · rw [pow_one]; exact taylor1 h.tail hM hz hy

theorem taylor3 (h : Chain F (Icc A D) 3) (hM : ∀ y ∈ Icc A D, |F 3 y| ≤ M) (hz : z ∈ Icc A D) (hx : x ∈ Icc A D) :
    |F 0 x - (F 0 z + F 1 z*(x-z) + F 2 z/2*(x-z)^2)| ≤ M*|x-z|^3 := by
  refine step (H := fun x => F 0 x - (F 0 z + F 1 z*(x-z) + F 2 z/2*(x-z)^2))
    (H' := fun y => F 1 y - (F 1 z + F 2 z*(y-z))) (k := 2)
    ((abs_nonneg _).trans (hM z hz)) hz hx (fun y hy => ?_) (fun y hy => taylor2 h.tail hM hz hy) (by ring)
  have e := (hasDerivWithinAt_id y (Icc A D)).sub_const z
  exact ((h 0 (by omega) y hy).sub (((e.const_mul (F 1 z)).const_add _).add ((e.pow 2).const_mul (F 2 z/2)))).congr_deriv
    (by simp only [id]; push_cast; ring)

theorem taylor4 (h : Chain F (Icc A D) 4) (hM : ∀ y ∈ Icc A D, |F 4 y| ≤ M) (hz : z ∈ Icc A D) (hx : x ∈ Icc A D) :
    |F 0 x - (F 0 z + F 1 z*(x-z) + F 2 z/2*(x-z)^2 + F 3 z/6*(x-z)^3)| ≤ M*|x-z|^4 := by
  refine step (H := fun x => F 0 x - (F 0 z + F 1 z*(x-z) + F 2 z/2*(x-z)^2 + F 3 z/6*(x-z)^3))
    (H' := fun y => F 1 y - (F 1 z + F 2 z*(y-z) + F 3 z/2*(y-z)^2)) (k := 3)
    ((abs_nonneg _).trans (hM z hz)) hz hx (fun y hy => ?_) (fun y hy => taylor3 h.tail hM hz hy) (by ring)
  have e := (hasDerivWithinAt_id y (Icc A D)).sub_const z
  exact ((h 0 (by omega) y hy).sub ((((e.const_mul (F 1 z)).const_add _).add ((e.pow 2).const_mul (F 2 z/2))).add
    ((e.pow 3).const_mul (F 3 z/6)))).congr_deriv (by simp only [id]; push_cast; ring)
end Taylor

/-- The integral of a cubic. -/
def cub (y b p q v : ℝ) : ℝ := y*v + b*v^2/2 + p*v^3/3 + q*v^4/4

/-- The integral of f over a piece, if f is a cubic up to e. -/
theorem int_near {z y b p q e s t : ℝ} (hst : s ≤ t) (hf : ContinuousOn f (Icc s t))
    (h : ∀ x ∈ Icc s t, |f x - (y + b*(x-z) + p*(x-z)^2 + q*(x-z)^3)| ≤ e) :
    |(∫ x in s..t, f x) - (cub y b p q (t-z) - cub y b p q (s-z))| ≤ e*(t-s) := by
  rw [← uIcc_of_le hst] at hf
  have hi : IntervalIntegrable (fun x => y + b*(x-z) + p*(x-z)^2 + q*(x-z)^3) volume s t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hl : ∫ x in s..t, (y + b*(x-z) + p*(x-z)^2 + q*(x-z)^3) = cub y b p q (t-z) - cub y b p q (s-z) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => cub y b p q (x-z)) (fun x _ => ?_) hi
    have e := (hasDerivAt_id x).sub_const z
    exact ((((e.const_mul y).add (((e.pow 2).const_mul b).div_const 2)).add (((e.pow 3).const_mul p).div_const 3)).add
      (((e.pow 4).const_mul q).div_const 4)).congr_deriv (by simp only [id]; push_cast; ring)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := fun x => f x - (y + b*(x-z) + p*(x-z)^2 + q*(x-z)^3)) (C := e) fun x hx => by
      rw [uIoc_of_le hst] at hx
      exact h x ⟨hx.1.le, hx.2⟩
  rwa [intervalIntegral.integral_sub hf.intervalIntegrable hi, hl, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hst)] at hb

theorem int_slope (hac : a < c) (hf : ContinuousOn f (Icc a c)) : ∃ x ∈ Ioo a c, f x = (∫ y in a..c, f y)/(c-a) := by
  have hi := (hf.mono (uIcc_of_le hac.le).subset).intervalIntegrable (μ := volume)
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope (fun v => ∫ y in a..v, f y) f hac
    (by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (hf.integrableOn_Icc.mono_set (uIcc_of_le hac.le).subset)
      rwa [uIcc_of_le hac.le] at this)
    (fun x hx => intervalIntegral.integral_hasDerivAt_right
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hac.le]; exact ⟨hx.1.le, hx.2.le⟩)))
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hf.continuousAt (Icc_mem_nhds hx.1 hx.2)))
  exact ⟨x, hx, by rw [e, intervalIntegral.integral_same, sub_zero]⟩

/-- The two means differ, because f' has no zero (Rolle). -/
theorem means_ne (hau : a < u) (huc : u < c) (hd : ∀ x ∈ Icc a c, HasDerivWithinAt f (g x) (Icc a c) x)
    (h0 : ∀ x ∈ Icc a c, g x ≠ 0) : (∫ x in a..u, f x)/(u-a) ≠ (∫ x in u..c, f x)/(c-u) := by
  have hf : ContinuousOn f (Icc a c) := fun x hx => (hd x hx).continuousWithinAt
  obtain ⟨x, hx, e1⟩ := int_slope hau (hf.mono (Icc_subset_Icc le_rfl huc.le))
  obtain ⟨y, hy, e2⟩ := int_slope huc (hf.mono (Icc_subset_Icc hau.le le_rfl))
  intro h
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := g) (hx.2.trans hy.1)
    (hf.mono (Icc_subset_Icc hx.1.le hy.2.le)) (e1.trans (h.trans e2.symm)) fun t ht =>
      (hd t ⟨(hx.1.trans ht.1).le, (ht.2.trans hy.2).le⟩).hasDerivAt (Icc_mem_nhds (hx.1.trans ht.1) (ht.2.trans hy.2))
  exact h0 t ⟨(hx.1.trans ht.1).le, (ht.2.trans hy.2).le⟩ e

/-- **Where the best cut is.** The bin is [z-h,z+h] and the cut is at z+δ. -/
theorem cut_place {z h δ y b p q N C : ℝ} (h1 : -h < δ) (h2 : δ < h) (hf : ContinuousOn f (Icc (z-h) (z+h)))
    (hT : ∀ x ∈ Icc (z-h) (z+h), |f x - (y + b*(x-z) + p*(x-z)^2 + q*(x-z)^3)| ≤ N*h^4)
    (fo : 2*f (z+δ) = (∫ x in (z-h)..(z+δ), f x)/(z+δ-(z-h)) + (∫ x in (z+δ)..(z+h), f x)/(z+h-(z+δ)))
    (hC : |δ| ≤ C*h^2) : |b*δ - 2/3*p*h^2| ≤ (2*|p| * C^2 + 3*|q| * C + 4*N)*h^4 := by
  have i1 := int_near (z := z) (by linarith) (hf.mono (Icc_subset_Icc le_rfl (show z+δ ≤ z+h by linarith)))
    fun x hx => hT x ⟨hx.1, by linarith [hx.2]⟩
  have i2 := int_near (z := z) (by linarith) (hf.mono (Icc_subset_Icc (show z-h ≤ z+δ by linarith) le_rfl))
    fun x hx => hT x ⟨by linarith [hx.1], hx.2⟩
  have i3 := hT (z+δ) ⟨by linarith, by linarith⟩
  have p1 : 0 < δ+h := by linarith
  have p2 : 0 < h-δ := by linarith
  rw [show z+δ-(z-h) = δ+h by ring] at fo i1
  rw [show z+h-(z+δ) = h-δ by ring] at fo i2
  rw [show z+δ-z = δ by ring, show z-h-z = -h by ring] at i1
  rw [show z+δ-z = δ by ring, show z+h-z = h by ring] at i2
  rw [show z+δ-z = δ by ring] at i3
  set S := ∫ x in (z-h)..(z+δ), f x
  set R := ∫ x in (z+δ)..(z+h), f x
  have m1 : |S/(δ+h) - (cub y b p q δ - cub y b p q (-h))/(δ+h)| ≤ N*h^4 := by
    rw [← sub_div, abs_div, abs_of_pos p1, div_le_iff₀ p1]; exact i1
  have m2 : |R/(h-δ) - (cub y b p q h - cub y b p q δ)/(h-δ)| ≤ N*h^4 := by
    rw [← sub_div, abs_div, abs_of_pos p2, div_le_iff₀ p2]; exact i2
  have e1 : (cub y b p q δ - cub y b p q (-h))/(δ+h) = y + b*(δ-h)/2 + p*(h^2-h*δ+δ^2)/3 + q*(δ-h)*(h^2+δ^2)/4 := by
    rw [div_eq_iff p1.ne']; unfold cub; ring
  have e2 : (cub y b p q h - cub y b p q δ)/(h-δ) = y + b*(δ+h)/2 + p*(h^2+h*δ+δ^2)/3 + q*(δ+h)*(h^2+δ^2)/4 := by
    rw [div_eq_iff p2.ne']; unfold cub; ring
  rw [e1] at m1
  rw [e2] at m2
  have hC0 : 0 ≤ C := by
    by_contra hc
    have : 0 < h^2 := by have : 0 < h := by linarith
                         positivity
    nlinarith [abs_nonneg δ]
  have d2 : δ^2 ≤ C^2*h^4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hC 2
    rw [sq_abs] at this; exact this.trans_eq (by ring)
  have hd : δ^2 ≤ h^2 := sq_le_sq' h1.le h2.le
  have d3 : |δ * (h^2+δ^2)/2 - 2*δ^3| ≤ 3*C*h^4 := by
    rw [show δ*(h^2+δ^2)/2 - 2*δ^3 = δ*(h^2/2 - 3/2*δ^2) by ring, abs_mul]
    have : |h^2/2 - 3/2*δ^2| ≤ 3*h^2 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg δ])
    calc _ ≤ C*h^2*(3*h^2) := by gcongr
      _ = _ := by ring
  have t1 : |p*(4/3*δ^2)| ≤ 2*|p| * C^2*h^4 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4/3*δ^2)]
    calc _ ≤ |p| * (2*(C^2*h^4)) := by gcongr; linarith [sq_nonneg δ]
      _ = _ := by ring
  have t2 : |q*(δ * (h^2+δ^2)/2 - 2*δ^3)| ≤ 3*|q| * C*h^4 := by
    rw [abs_mul]
    calc _ ≤ |q| * (3*C*h^4) := by gcongr
      _ = _ := by ring
  rw [abs_le] at m1 m2 i3 t1 t2 ⊢
  constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, i3.1, i3.2, t1.1, t1.2, t2.1, t2.2]

/-- **The difference of the two shares**, for G with a quadratic expansion at the middle. -/
theorem halves {G : ℝ → ℝ} {z h δ y b p N C : ℝ} (h1 : -h < δ) (h2 : δ < h) (hG : ContinuousOn G (Icc (z-h) (z+h)))
    (hT : ∀ x ∈ Icc (z-h) (z+h), |G x - (y + b*(x-z) + p*(x-z)^2)| ≤ N*h^3) (hC : |δ| ≤ C*h^2) :
    |((∫ x in (z-h)..(z+δ), G x) - ∫ x in (z+δ)..(z+h), G x) - (2*y*δ - b*h^2)| ≤ (|b| * C^2 + |p| * C + 2*N)*h^4 := by
  have hT' : ∀ x ∈ Icc (z-h) (z+h), |G x - (y + b*(x-z) + p*(x-z)^2 + 0*(x-z)^3)| ≤ N*h^3 := by
    simpa only [zero_mul, add_zero] using hT
  have i1 := int_near (z := z) (by linarith) (hG.mono (Icc_subset_Icc le_rfl (show z+δ ≤ z+h by linarith)))
    fun x hx => hT' x ⟨hx.1, by linarith [hx.2]⟩
  have i2 := int_near (z := z) (by linarith) (hG.mono (Icc_subset_Icc (show z-h ≤ z+δ by linarith) le_rfl))
    fun x hx => hT' x ⟨by linarith [hx.1], hx.2⟩
  rw [show z+δ-z = δ by ring, show z-h-z = -h by ring] at i1
  rw [show z+δ-z = δ by ring, show z+h-z = h by ring] at i2
  set P := ∫ x in (z-h)..(z+δ), G x
  set Q := ∫ x in (z+δ)..(z+h), G x
  unfold cub at i1 i2
  have d2 : δ^2 ≤ C^2*h^4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hC 2
    rw [sq_abs] at this; exact this.trans_eq (by ring)
  have t1 : |b*δ^2| ≤ |b| * C^2*h^4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    calc _ ≤ |b| * (C^2*h^4) := by gcongr
      _ = _ := by ring
  have t2 : |p*(2/3*δ^3)| ≤ |p| * C*h^4 := by
    have hd : δ^2 ≤ h^2 := sq_le_sq' h1.le h2.le
    rw [show 2/3*δ^3 = δ*(2/3*δ^2) by ring, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2/3*δ^2)]
    have hC' : 0 ≤ C*h^2 := (abs_nonneg _).trans hC
    calc _ ≤ |p| * (C*h^2*h^2) := by gcongr; linarith [sq_nonneg δ]
      _ = _ := by ring
  rw [abs_le] at i1 i2 t1 t2 ⊢
  constructor <;> linarith [i1.1, i1.2, i2.1, i2.2, t1.1, t1.2, t2.1, t2.2]

/-- Successive derivatives of a smooth function, with one bound for all. -/
theorem exists_chain (hAD : A < D) {n : ℕ} (hf : ContDiffOn ℝ n f (Icc A D)) : ∃ F : ℕ → ℝ → ℝ, F 0 = f ∧
    F 1 = derivWithin f (Icc A D) ∧ Chain F (Icc A D) n ∧ ∃ M, ∀ k ≤ n, ∀ x ∈ Icc A D, |F k x| ≤ M := by
  have hS := uniqueDiffOn_Icc hAD
  refine ⟨fun k => iteratedDerivWithin k f (Icc A D), by ext; simp, by ext; simp [iteratedDerivWithin_one], ?_, ?_⟩
  · intro k hk x hx
    have := (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hS x hx).hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at this
  · have hb (k : ℕ) (hk : k ≤ n) := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) hS)
    choose! m hm using hb
    refine ⟨∑ k ∈ Finset.range (n+1), |m k|, fun k hk x hx => (hm k hk x hx).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun k => |m k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))

end GreedyShares
