module

public import NoUniform.Bump
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Tactic

/-! # The family of densities

A linear density with slope b on [0,1], plus small bumps with signs at the points i D l. All members
are densities between 1/2 and 2 with Lipschitz constant b(1 + 24A), and their value at 1 is
1 + b/2. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.NoUniform

variable {M : ℕ} {A D b l t u : ℝ} {σ : Fin M → Bool} {i j k : Fin M}

/-- The sign of a truth value. -/
def sg (s : Bool) : ℝ := if s then 1 else -1

theorem sg_abs (s : Bool) : |sg s| = 1 := by cases s <;> simp [sg]

/-- The place of the bump i. -/
def pt (D l : ℝ) (i : Fin M) : ℝ := i*(D*l)

/-- The sum of the copies of g with signs. -/
def signed (g : ℝ → ℝ) (D l : ℝ) (σ : Fin M → Bool) (t : ℝ) : ℝ :=
  ∑ i, sg (σ i) * g ((t - pt D l i)/l)

/-- The linear density. -/
def tilt (b t : ℝ) : ℝ := 1 + b*(clip t - 1/2)

/-- The density with signs σ. -/
def fam (A D b l : ℝ) (σ : Fin M → Bool) (t : ℝ) : ℝ := tilt b t + A*b*l*signed bump D l σ t

/-- g vanishes outside (0,2). -/
def Short (g : ℝ → ℝ) : Prop := ∀ u, u ≤ 0 ∨ 2 ≤ u → g u = 0

theorem bump_short : Short bump := fun _ h => h.elim bump_of_le bump_of_ge
theorem rise_short : Short rise := fun _ h => h.elim rise_of_le rise_of_ge

theorem pt_gap (hD : 0 ≤ D) (hl : 0 < l) (h : i < k) : pt D l i + D*l ≤ pt D l k := by
  have h1 : (i:ℝ) + 1 ≤ k := by exact_mod_cast h
  have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D*l by positivity)
  unfold pt; linarith

theorem pt_nonneg (hD : 0 ≤ D) (hl : 0 < l) (i : Fin M) : 0 ≤ pt D l i := by
  unfold pt; positivity

/-- The support of one copy. -/
theorem Short.mem {g : ℝ → ℝ} (hg : Short g) (hl : 0 < l) {x : ℝ} (h : g ((t-x)/l) ≠ 0) :
    x < t ∧ t < x+2*l := by
  constructor <;> by_contra! h1
  · exact h (hg _ (.inl (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)))
  · exact h (hg _ (.inr ((le_div_iff₀ hl).mpr (by linarith))))

/-- At most one copy is not zero. -/
theorem Short.one {g : ℝ → ℝ} (hg : Short g) (hD : 2 ≤ D) (hl : 0 < l)
    (h : g ((t - pt D l i)/l) ≠ 0) (h' : g ((t - pt D l k)/l) ≠ 0) : i = k := by
  have h1 := hg.mem hl h
  have h2 := hg.mem hl h'
  have h3 := mul_le_mul_of_nonneg_right hD hl.le
  rcases lt_trichotomy i k with h4 | h4 | h4
  · linarith [pt_gap (by linarith : 0 ≤ D) hl h4]
  · exact h4
  · linarith [pt_gap (by linarith : 0 ≤ D) hl h4]

theorem sum_one {d : Fin M → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |d i| ≤ C)
    (h1 : ∀ i k, d i ≠ 0 → d k ≠ 0 → i = k) : |∑ i, d i| ≤ C := by
  by_cases h0 : ∀ i, d i = 0
  · simpa [h0] using hC
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  rw [Finset.sum_eq_single i (fun k _ hk => by_contra fun h => hk (h1 k i h hi)) (by simp)]
  exact h i

theorem Short.bound {g : ℝ → ℝ} (hg : Short g) (hD : 2 ≤ D) (hl : 0 < l) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u, |g u| ≤ C) (σ : Fin M → Bool) (t : ℝ) : |signed g D l σ t| ≤ C :=
  sum_one hC (fun i => by rw [abs_mul, sg_abs, one_mul]; exact h _) fun _ _ hi hk =>
    hg.one hD hl (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hk)

/-- Near the point j only the copy j counts. -/
theorem Short.near {g : ℝ → ℝ} (hg : Short g) (hD : 2 ≤ D) (hl : 0 < l) (σ : Fin M → Bool)
    (j : Fin M) (h : |t - pt D l j| ≤ (D-2)*l) :
    signed g D l σ t = sg (σ j) * g ((t - pt D l j)/l) := by
  refine Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)
  by_contra h0
  have h1 := hg.mem hl (right_ne_zero_of_mul h0)
  have h2 := abs_le.mp h
  rcases lt_or_gt_of_ne hij with h4 | h4
  · linarith [pt_gap (by linarith : 0 ≤ D) hl h4]
  · linarith [pt_gap (by linarith : 0 ≤ D) hl h4]

theorem signed_cont {g : ℝ → ℝ} (hg : Continuous g) (σ : Fin M → Bool) :
    Continuous (signed g D l σ) := by unfold signed; fun_prop

theorem signed_lip (hD : 2 ≤ D) (hl : 0 < l) (σ : Fin M → Bool) (t u : ℝ) :
    |signed bump D l σ t - signed bump D l σ u| ≤ 24*|t-u|/l := by
  classical
  let d (i : Fin M) := sg (σ i) * (bump ((t - pt D l i)/l) - bump ((u - pt D l i)/l))
  let S := Finset.univ.filter fun i : Fin M => bump ((t - pt D l i)/l) ≠ 0
  let S' := Finset.univ.filter fun i : Fin M => bump ((u - pt D l i)/l) ≠ 0
  have e : signed bump D l σ t - signed bump D l σ u = ∑ i ∈ S ∪ S', d i := by
    rw [signed, signed, ← Finset.sum_sub_distrib]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun i hi => ?_)
      fun i _ => by simp only [d]; ring
    simp only [S, S', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, not_or, not_not] at hi
    simp [hi.1, hi.2]
  have hd (i) : |d i| ≤ 12*(|t-u|/l) := by
    rw [abs_mul, sg_abs, one_mul]
    refine (bump_lip _ _).trans_eq ?_
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hl]
  have hS : S.card ≤ 1 := Finset.card_le_one.mpr fun i hi k hk =>
    bump_short.one hD hl (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
  have hS' : S'.card ≤ 1 := Finset.card_le_one.mpr fun i hi k hk =>
    bump_short.one hD hl (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
  have hc : ((S ∪ S').card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_union_le _ _).trans (by omega)
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hd i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right hc (show 0 ≤ 12*(|t-u|/l) by positivity)
  refine this.trans_eq ?_
  ring

/-! ### Properties of the family -/

/-- The conditions on the numbers. -/
structure Good (M : ℕ) (A D b l : ℝ) : Prop where
  A1 : 1 ≤ A
  D5 : 5 ≤ D
  b0 : 0 < b
  b1 : b*(1+24*A) ≤ 1
  l0 : 0 < l
  l1 : l ≤ 1
  fit : M*(D*l) ≤ 1

theorem Good.D2 (G : Good M A D b l) : 2 ≤ D := by linarith [G.D5]
theorem Good.D0 (G : Good M A D b l) : 0 ≤ D := by linarith [G.D5]

theorem Good.pt_le (G : Good M A D b l) (i : Fin M) : pt D l i + D*l ≤ 1 := by
  have h1 : (i:ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
  have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D*l from mul_nonneg G.D0 G.l0.le)
  unfold pt; linarith [G.fit]

theorem Good.outside (G : Good M A D b l) {g : ℝ → ℝ} (hg : Short g) (σ : Fin M → Bool)
    (h : t ≤ 0 ∨ 1 ≤ t) : signed g D l σ t = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra h0
  have h1 := hg.mem G.l0 (right_ne_zero_of_mul h0)
  have h2 := pt_nonneg G.D0 G.l0 i
  have h3 := G.pt_le i
  have h4 := mul_le_mul_of_nonneg_right G.D2 G.l0.le
  rcases h with h | h <;> linarith

@[fun_prop] theorem tilt_cont : Continuous (tilt b) := by unfold tilt; fun_prop

theorem fam_cont (σ : Fin M → Bool) : Continuous (fam A D b l σ) :=
  tilt_cont.add ((signed_cont bump_cont σ).const_mul _)

theorem Good.fam_mem (G : Good M A D b l) (σ : Fin M → Bool) (t : ℝ) :
    1/2 ≤ fam A D b l σ t ∧ fam A D b l σ t ≤ 2 := by
  have h1 := abs_le.mp (bump_short.bound G.D2 G.l0 (by norm_num) bump_abs σ t)
  have hA := G.A1
  have hb := G.b0
  have hb1 := G.b1
  have h2 : A*b*l ≤ A*b := mul_le_of_le_one_right (by positivity) G.l1
  have h3 : 0 ≤ A*b*l := by have := G.l0; positivity
  have h4 := mul_le_mul_of_nonneg_left h1.2 h3
  have h5 := mul_le_mul_of_nonneg_left h1.1 h3
  have h6 := mul_nonneg hb.le (clip_nonneg t)
  have h7 := mul_le_mul_of_nonneg_left (clip_le_one t) hb.le
  have h8 : b ≤ A*b := le_mul_of_one_le_left hb.le hA
  unfold fam tilt
  constructor <;> linarith

theorem Good.fam_lip (G : Good M A D b l) (σ : Fin M → Bool) (t u : ℝ) :
    |fam A D b l σ t - fam A D b l σ u| ≤ b*(1+24*A)*|t-u| := by
  have hl := G.l0
  have hb := G.b0
  have hA := G.A1
  have e : fam A D b l σ t - fam A D b l σ u = b*(clip t - clip u) +
      A*b*l*(signed bump D l σ t - signed bump D l σ u) := by unfold fam tilt; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (show 0 < A*b*l by positivity)]
  have h1 := mul_le_mul_of_nonneg_left (clip_lip t u) hb.le
  have h2 := mul_le_mul_of_nonneg_left (signed_lip G.D2 hl σ t u)
    (show 0 ≤ A*b*l by positivity)
  have e2 : A*b*l*(24*|t-u|/l) = 24*A*b*|t-u| := by field_simp
  linarith

theorem Good.fam_one (G : Good M A D b l) (σ : Fin M → Bool) : fam A D b l σ 1 = 1 + b/2 := by
  rw [fam, G.outside bump_short σ (.inr le_rfl), tilt, clip_of_ge le_rfl]; ring

theorem Good.fam_ext (G : Good M A D b l) (σ : Fin M → Bool) :
    ext (fam A D b l σ) = fam A D b l σ := by
  funext t
  change fam A D b l σ (clip t) = _
  rcases le_total t 0 with h | h
  · rw [clip_of_le h, fam, fam, G.outside bump_short σ (.inl le_rfl),
      G.outside bump_short σ (.inl h), tilt, tilt, clip_of_le h, clip_of_le le_rfl]
  rcases le_total t 1 with h' | h'
  · rw [clip_of_mem h h']
  · rw [clip_of_ge h', fam, fam, G.outside bump_short σ (.inr le_rfl),
      G.outside bump_short σ (.inr h'), tilt, tilt, clip_of_ge h', clip_of_ge le_rfl]

theorem prim_tilt (h0 : 0 ≤ t) (h1 : t ≤ 1) : prim (tilt b) t = t + b*(t^2/2 - t/2) := by
  have h (u : ℝ) : HasDerivAt (fun u : ℝ => u + b*(u^2/2 - u/2)) (1 + b*(u - 1/2)) u := by
    refine ((hasDerivAt_id u).add (((((hasDerivAt_id u).pow 2).div_const 2).sub
      ((hasDerivAt_id u).div_const 2)).const_mul b)).congr_deriv ?_
    simp
  rw [prim, intervalIntegral.integral_congr (g := fun u => 1 + b*(u - 1/2)) fun u hu => by
    rw [uIcc_of_le h0] at hu; simp only [tilt, clip_of_mem hu.1 (hu.2.trans h1)],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The distribution functions. -/
theorem Good.prim_fam (G : Good M A D b l) (σ : Fin M → Bool) (t : ℝ) :
    prim (fam A D b l σ) t = prim (tilt b) t + A*b*l^2*signed rise D l σ t := by
  have hl := G.l0
  have h (u : ℝ) : HasDerivAt (fun u => A*b*l^2*signed rise D l σ u)
      (A*b*l*signed bump D l σ u) u := by
    have h1 : HasDerivAt (signed rise D l σ) (∑ i, sg (σ i) * (bump ((u - pt D l i)/l) / l)) u := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
      refine ((rise_deriv _).comp u (((hasDerivAt_id u).sub_const (pt D l i)).div_const l))
        |>.congr_deriv ?_
      simp [div_eq_mul_inv]
    refine (h1.const_mul _).congr_deriv ?_
    rw [signed, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hc := signed_cont (D := D) (l := l) bump_cont σ
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun u _ => h u)
    ((hc.const_mul _).intervalIntegrable _ _)
  rw [G.outside rise_short σ (.inl le_rfl), mul_zero, sub_zero] at h2
  rw [prim, prim, ← h2]
  exact intervalIntegral.integral_add (tilt_cont.intervalIntegrable _ _)
    ((hc.const_mul _).intervalIntegrable _ _)

theorem Good.fam_mass (G : Good M A D b l) (σ : Fin M → Bool) :
    ∫ x in (0:ℝ)..1, fam A D b l σ x = 1 := by
  have := G.prim_fam σ 1
  rw [G.outside rise_short σ (.inr le_rfl), prim_tilt zero_le_one le_rfl] at this
  rw [← prim, this]; ring

theorem Good.fam_h1 (G : Good M A D b l) (σ : Fin M → Bool) : H1Density (fam A D b l σ) := by
  have hK : 0 ≤ b*(1+24*A) := by have := G.b0; have := G.A1; positivity
  have hL : LipschitzWith (b*(1+24*A)).toNNReal (fam A D b l σ) :=
    LipschitzWith.of_dist_le' fun x y => by
      rw [Real.dist_eq, Real.dist_eq]; exact G.fam_lip σ x y
  have hac : AbsolutelyContinuousOnInterval (fam A D b l σ) 0 1 :=
    (hL.lipschitzOnWith (s := uIcc 0 1)).absolutelyContinuousOnInterval
  refine ⟨hac, ?_, fun x _ => by linarith [(G.fam_mem σ x).1], G.fam_mass σ⟩
  refine (intervalIntegrable_const (c := (b*(1+24*A))^2)).mono_fun
    ((intervalIntegrable_iff.mp hac.intervalIntegrable_deriv).1.pow 2) (ae_of_all _ fun x => ?_)
  change ‖deriv (fam A D b l σ) x ^ 2‖ ≤ ‖(b*(1+24*A))^2‖
  rw [norm_pow, norm_pow, Real.norm_of_nonneg hK]
  have := norm_deriv_le_of_lipschitz hL (x₀ := x)
  rw [Real.coe_toNNReal _ hK] at this
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

/-- The derivative used with the family. -/
def famDeriv (A D b l : ℝ) (σ : Fin M → Bool) : ℝ → ℝ :=
  (Ioc (0:ℝ) 1).indicator (deriv (fam A D b l σ))

theorem Good.dens (G : Good M A D b l) (σ : Fin M → Bool) :
    Dens (fam A D b l σ) (famDeriv A D b l σ) := by
  have := (G.fam_h1 σ).dens
  rwa [G.fam_ext σ] at this

theorem Good.energy (G : Good M A D b l) (σ : Fin M → Bool) :
    ∫ x in (0:ℝ)..1, famDeriv A D b l σ x ^ 2 ≤ (b*(1+24*A))^2 := by
  have hK : 0 ≤ b*(1+24*A) := by have := G.b0; have := G.A1; positivity
  have h := intervalIntegral.integral_mono_on zero_le_one ((G.dens σ).sq 0 1)
    (intervalIntegrable_const (c := (b*(1+24*A))^2)) fun x _ => by
      refine sq_le_sq' ?_ ?_ <;>
      · have hL : LipschitzWith (b*(1+24*A)).toNNReal (fam A D b l σ) :=
          LipschitzWith.of_dist_le' fun x y => by
            rw [Real.dist_eq, Real.dist_eq]; exact G.fam_lip σ x y
        have := norm_deriv_le_of_lipschitz hL (x₀ := x)
        rw [Real.coe_toNNReal _ hK, Real.norm_eq_abs, abs_le] at this
        unfold famDeriv
        by_cases hx : x ∈ Ioc (0:ℝ) 1
        · rw [indicator_of_mem hx]; linarith
        · rw [indicator_of_notMem hx]; linarith
  simpa using h

end OracleCount.NoUniform
