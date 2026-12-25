module

public import Rigid.SharedInput
public import UniqueKnots.Interface
public import UniqueKnots.CutSign

/-!
# Bins with at most one turning point

`W` is the integral of `|f'| + |f''|`. It grows between any two places, as `f` is constant on no
interval. So a bin on which `W` grows by less than a constant `ε` contains at most one turning
point. If the balance is zero, it contains exactly one, and `f` has a strict maximum or a strict
minimum there.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace UniqueKnots
open FreeCuts Rigid

variable {f f' f'' g : ℝ → ℝ} {a b q : ℝ}

/-- The integral of `|f'| + |f''|` bounds the change of `f`. -/
theorem change_le (hf : Smooth2 f f' f'') (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f x - f y| ≤ ∫ t in a..b, (|f' t| + |f'' t|) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm]; exact this hy hx (le_of_not_ge hxy)
  have ii {u v : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 1)) (hu : u ∈ Icc (0 : ℝ) 1)
      (hv : v ∈ Icc (0 : ℝ) 1) : IntervalIntegrable h volume u v :=
    (hh.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have x0 : x ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hx.1, hx.2.trans hb⟩
  have y0 : y ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hy.1, hy.2.trans hb⟩
  have sub : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc x0.1 y0.2
  have hc := hf.cont_deriv.abs.add hf.cont.abs
  have e : ∫ t in x..y, f' t = f y - f x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (fun t ht => ((hf.one t (sub ht)).continuousWithinAt).mono sub)
      (fun t ht => (hf.one t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (x0.1.trans_lt ht.1) (ht.2.trans_le y0.2))) (ii hf.cont_deriv x0 y0)
  calc |f x - f y| = |∫ t in x..y, f' t| := by rw [e, abs_sub_comm]
    _ ≤ ∫ t in x..y, |f' t| := intervalIntegral.abs_integral_le_integral_abs hxy
    _ ≤ ∫ t in x..y, (|f' t| + |f'' t|) := intervalIntegral.integral_mono_on hxy
        (ii hf.cont_deriv.abs x0 y0) (ii hc x0 y0) fun t _ => le_add_of_nonneg_right (abs_nonneg _)
    _ ≤ _ := intervalIntegral.integral_mono_interval hx.1 hxy hy.2
        (.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
        (ii hc ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩)

/-- `Z` contains all turning points of `f`. -/
def Turns (f : ℝ → ℝ) (Z : Finset ℝ) : Prop := ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  (∀ z ∈ Z, z ∉ Ioo a b) → StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)

/-- `W` grows between any two places. -/
theorem growth_pos {Z : Finset ℝ} (hf : Smooth2 f f' f'') (hZ : Turns f Z) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : 0 < ∫ t in a..b, (|f' t| + |f'' t|) := by
  obtain ⟨c, hc, hmin⟩ := (insert b (Z.filter (a < ·))).exists_min_image id ⟨b, by simp⟩
  have ac : a < c := by
    rcases Finset.mem_insert.1 hc with rfl | hc
    exacts [hab, (Finset.mem_filter.1 hc).2]
  have cb : c ≤ b := hmin b (by simp)
  have hne : f a ≠ f c := by
    have m1 : a ∈ Icc a c := ⟨le_rfl, ac.le⟩
    have m2 : c ∈ Icc a c := ⟨ac.le, le_rfl⟩
    rcases hZ a c ha ac (cb.trans hb) fun z hz h =>
      (hmin z (by simp [hz, h.1])).not_gt h.2 with h | h
    exacts [(h m1 m2 ac).ne, (h m1 m2 ac).ne']
  exact (abs_pos.2 (sub_ne_zero.2 hne)).trans_le
    (change_le hf ha hab.le hb ⟨le_rfl, hab.le⟩ ⟨ac.le, cb⟩)

/-- If `W` grows by at most `ε` between two places, there is at most one point of `Z` between
them. -/
theorem exists_small {Z : Finset ℝ} (hf : Smooth2 f f' f'') (hZ : Turns f Z) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ t in a..b, (|f' t| + |f'' t|) ≤ ε → ∀ x ∈ Z, ∀ y ∈ Z, x ∈ Ioo a b → y ∈ Ioo a b →
        x = y := by
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Z, ∀ y ∈ Z, 0 ≤ x → x < y → y ≤ 1 →
      ε < ∫ t in x..y, (|f' t| + |f'' t|) := by
    refine (eventually_all_finset Z).2 fun x _ => (eventually_all_finset Z).2 fun y _ => ?_
    by_cases h : 0 ≤ x ∧ x < y ∧ y ≤ 1
    · filter_upwards [Ioo_mem_nhdsGT (growth_pos hf hZ h.1 h.2.1 h.2.2)] with ε hε _ _ _ using hε.2
    · exact .of_forall fun ε h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  obtain ⟨ε, h, hε⟩ := (key.and (Ioc_mem_nhdsGT hδ)).exists
  refine ⟨ε, hε.1, hε.2, fun a b ha hab hb hw x hx y hy h1 h2 => ?_⟩
  have no {x y : ℝ} (hx : x ∈ Z) (hy : y ∈ Z) (h1 : x ∈ Ioo a b) (h2 : y ∈ Ioo a b)
      (hxy : x < y) : False := by
    refine (h x hx y hy (ha.trans h1.1.le) hxy (h2.2.le.trans hb)).not_ge (le_trans ?_ hw)
    refine intervalIntegral.integral_mono_interval h1.1.le hxy.le h2.2.le
      (.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
    exact ((hf.cont_deriv.abs.add hf.cont.abs).mono (uIcc_subset_Icc
      ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩)).intervalIntegrable
  rcases lt_trichotomy x y with h | h | h
  exacts [(no hx hy h1 h2 h).elim, h, (no hy hx h2 h1 h).elim]

/-- A strictly increasing function has no balanced cut. -/
theorem bal_ne_of_mono (hg : Continuous g) (h : StrictMonoOn g (Icc a b)) (hab : a < b)
    (h0 : 0 < q) (h1 : q < 1) : bal g q a b ≠ 0 := by
  set t := (1 - q) * a + q * b with ht
  have q1 : 0 < 1 - q := by linarith
  have e1 : t - a = q * (b - a) := by rw [ht]; ring
  have e2 : b - t = (1 - q) * (b - a) := by rw [ht]; ring
  have ta : a < t := by linarith [mul_pos h0 (sub_pos.2 hab)]
  have tb : t < b := by linarith [mul_pos q1 (sub_pos.2 hab)]
  have ii (x y : ℝ) : IntervalIntegrable g volume x y := hg.intervalIntegrable _ _
  have i1 := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_const (c := g t)).sub (ii a t)) (fun x hx => sub_pos.2
      (h ⟨hx.1.le, (hx.2.trans tb).le⟩ ⟨ta.le, tb.le⟩ hx.2)) ta
  have i2 := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((ii t b).sub (intervalIntegrable_const (c := g t))) (fun x hx => sub_pos.2
      (h ⟨ta.le, tb.le⟩ ⟨(ta.trans hx.1).le, hx.2.le⟩ hx.1)) tb
  rw [intervalIntegral.integral_sub intervalIntegrable_const (ii _ _),
    intervalIntegral.integral_const, smul_eq_mul, e1] at i1
  rw [intervalIntegral.integral_sub (ii _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, e2] at i2
  have j1 := mul_pos q1 i1
  have j2 := mul_pos h0 i2
  unfold bal
  rw [← ht]
  intro h
  linarith

theorem bal_ne_of_anti (hg : Continuous g) (h : StrictAntiOn g (Icc a b)) (hab : a < b)
    (h0 : 0 < q) (h1 : q < 1) : bal g q a b ≠ 0 := fun e =>
  bal_ne_of_mono hg.neg h.neg hab h0 h1 ((bal_neg g q a b).trans (by rw [e, neg_zero]))

/-- **A balanced cut needs a turning point.** -/
theorem exists_peak {Z : Finset ℝ} (hg : Continuous g) (hZ : Turns g Z) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (h1 : ∀ x ∈ Z, ∀ y ∈ Z, x ∈ Ioo a b → y ∈ Ioo a b → x = y) (hq0 : 0 < q)
    (hq1 : q < 1) (h : bal g q a b = 0) :
    ∃ t ∈ Z, t ∈ Ioo a b ∧ (Peak g a t b ∨ Peak (fun x => -g x) a t b) := by
  by_cases hz : ∀ z ∈ Z, z ∉ Ioo a b
  · rcases hZ a b ha hab hb hz with k | k
    · exact (bal_ne_of_mono hg k hab hq0 hq1 h).elim
    · exact (bal_ne_of_anti hg k hab hq0 hq1 h).elim
  push Not at hz
  obtain ⟨t, ht, hab'⟩ := hz
  obtain ⟨at', tb⟩ := hab'
  have g1 : IsGreatest (Icc a t) t := isGreatest_Icc at'.le
  have g2 : IsLeast (Icc t b) t := isLeast_Icc tb.le
  have e := Icc_union_Icc_eq_Icc at'.le tb.le
  have k1 := hZ a t ha at' (tb.le.trans hb) fun z hz k => k.2.ne
    (h1 z hz t ht ⟨k.1, k.2.trans tb⟩ ⟨at', tb⟩)
  have k2 := hZ t b (ha.trans at'.le) tb hb fun z hz k => k.1.ne'
    (h1 z hz t ht ⟨at'.trans k.1, k.2⟩ ⟨at', tb⟩)
  refine ⟨t, ht, ⟨at', tb⟩, ?_⟩
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · exact (bal_ne_of_mono hg (e ▸ k1.union k2 g1 g2) hab hq0 hq1 h).elim
  · exact .inl ⟨k1, k2⟩
  · exact .inr ⟨k1.neg, k2.neg⟩
  · exact (bal_ne_of_anti hg (e ▸ k1.union k2 g1 g2) hab hq0 hq1 h).elim

end UniqueKnots
