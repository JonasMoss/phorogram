module

public import TautString.Basic

/-! # Noise of the empirical distribution function: definitions

Γ = F_n - F. An interval may be open or closed at either end, so its error is one of four
differences of Γ and its left limits.

* `gapErr f X y z`: the largest of the four values |Γ(J)| for the intervals J with ends y, z. It is
  symmetric in y and z.
* `dev f X l x`: D_l(x), the largest `gapErr` in [x-l, x+l] ∩ [0,1]. The supremum is taken over a
  countable dense set, so that D is measurable in (X, x). `gapErr_le_dev` shows that no pair is lost.
* `noise f X ε x`: R(x), and `farNoise f X h x`: R_h(x), as suprema over the lengths 2^{-k}.
* `noise_dom`, `farNoise_dom`: what the string needs, with inequality (1). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {n : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {x y z u w l h ε : ℝ}

/-- F_n - F (true) or its left limit (false). -/
def gam (f : ℝ → ℝ) (X : Fin n → ℝ) (b : Bool) (x : ℝ) : ℝ :=
  (if b then upCdf X x else loCdf X x) - prim f x

/-- The largest error |Γ(J)| of the intervals with ends y and z, open or closed at either end. -/
def gapErr (f : ℝ → ℝ) (X : Fin n → ℝ) (y z : ℝ) : ℝ :=
  max (max |gam f X true z - gam f X false y| |gam f X true z - gam f X true y|)
    (max |gam f X false z - gam f X false y| |gam f X false z - gam f X true y|)

theorem gam_le_gapErr (b c : Bool) : |gam f X b z - gam f X c y| ≤ gapErr f X y z := by
  cases b <;> cases c <;> simp [gapErr]

theorem gapErr_le {C : ℝ} (h : ∀ b c, |gam f X b z - gam f X c y| ≤ C) : gapErr f X y z ≤ C :=
  max_le (max_le (h _ _) (h _ _)) (max_le (h _ _) (h _ _))

theorem gapErr_nonneg : 0 ≤ gapErr f X y z := (abs_nonneg _).trans (gam_le_gapErr true true)

theorem gapErr_comm : gapErr f X y z = gapErr f X z y :=
  le_antisymm (gapErr_le fun b c => by rw [abs_sub_comm]; exact gam_le_gapErr c b)
    (gapErr_le fun b c => by rw [abs_sub_comm]; exact gam_le_gapErr c b)

/-- The error of [y, z]. -/
theorem closed_le_gapErr :
    |upCdf X z - loCdf X y - (prim f z - prim f y)| ≤ gapErr f X y z := by
  convert gam_le_gapErr (f := f) (X := X) (y := y) (z := z) true false using 2
  simp only [gam, ite_true, Bool.false_eq_true, ite_false]; ring

/-- The error of (y, z]. -/
theorem leftOpen_le_gapErr :
    |upCdf X z - upCdf X y - (prim f z - prim f y)| ≤ gapErr f X y z := by
  convert gam_le_gapErr (f := f) (X := X) (y := y) (z := z) true true using 2
  simp only [gam, ite_true]; ring

/-- The error of [y, z). -/
theorem rightOpen_le_gapErr :
    |loCdf X z - loCdf X y - (prim f z - prim f y)| ≤ gapErr f X y z := by
  convert gam_le_gapErr (f := f) (X := X) (y := y) (z := z) false false using 2
  simp only [gam, Bool.false_eq_true, ite_false]; ring

/-- The error of (y, z). -/
theorem open_le_gapErr :
    |loCdf X z - upCdf X y - (prim f z - prim f y)| ≤ gapErr f X y z := by
  convert gam_le_gapErr (f := f) (X := X) (y := y) (z := z) false true using 2
  simp only [gam, ite_true, Bool.false_eq_true, ite_false]; ring

/-! ### Bounds and local constancy -/

theorem upCdf_mem (X : Fin n → ℝ) (x : ℝ) : upCdf X x ∈ Icc (0:ℝ) 1 := by
  have h1 : (∑ i, if X i ≤ x then (1:ℝ) else 0) ≤ n := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    split_ifs <;> norm_num
  exact ⟨div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) n.cast_nonneg,
    div_le_one_of_le₀ h1 n.cast_nonneg⟩

theorem loCdf_mem (X : Fin n → ℝ) (x : ℝ) : loCdf X x ∈ Icc (0:ℝ) 1 := by
  have h1 : (∑ i, if X i < x then (1:ℝ) else 0) ≤ n := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
    split_ifs <;> norm_num
  exact ⟨div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) n.cast_nonneg,
    div_le_one_of_le₀ h1 n.cast_nonneg⟩

theorem upCdf_right (X : Fin n → ℝ) (y : ℝ) : ∀ᶠ t in 𝓝[>] y, loCdf X t = upCdf X y ∧
    upCdf X t = upCdf X y := by
  have h : ∀ i, ∀ᶠ t in 𝓝[>] y, (X i < t ↔ X i ≤ y) ∧ (X i ≤ t ↔ X i ≤ y) := fun i => by
    by_cases hi : X i ≤ y
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨iff_of_true (hi.trans_lt ht) hi, iff_of_true (hi.trans (le_of_lt ht)) hi⟩
    · filter_upwards [Ioo_mem_nhdsGT (not_le.1 hi)] with t ht
      exact ⟨iff_of_false ht.2.le.not_gt hi, iff_of_false ht.2.not_ge hi⟩
  filter_upwards [eventually_all.2 h] with t ht
  simp only [loCdf, upCdf, (ht _).1, (ht _).2, and_self]

theorem loCdf_left (X : Fin n → ℝ) (y : ℝ) : ∀ᶠ t in 𝓝[<] y, loCdf X t = loCdf X y ∧
    upCdf X t = loCdf X y := by
  have h : ∀ i, ∀ᶠ t in 𝓝[<] y, (X i < t ↔ X i < y) ∧ (X i ≤ t ↔ X i < y) := fun i => by
    by_cases hi : X i < y
    · filter_upwards [Ioo_mem_nhdsLT hi] with t ht
      exact ⟨iff_of_true ht.1 hi, iff_of_true ht.1.le hi⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h1 : t < X i := lt_of_lt_of_le ht (not_lt.1 hi)
      exact ⟨iff_of_false h1.not_gt hi, iff_of_false h1.not_ge hi⟩
  filter_upwards [eventually_all.2 h] with t ht
  simp only [loCdf, upCdf, (ht _).1, (ht _).2, and_self]

theorem prim_clip (hx : x ∈ Icc (0:ℝ) 1) : prim (ext f) x = prim f x := by
  refine intervalIntegral.integral_congr fun t ht => ext_eq ?_
  rw [uIcc_of_le hx.1] at ht
  exact ⟨ht.1, ht.2.trans hx.2⟩

theorem prim_mem (hf : H1Density f) (hx : x ∈ Icc (0:ℝ) 1) : prim f x ∈ Icc (0:ℝ) 1 := by
  rw [← prim_clip hx]
  exact ⟨prim_zero.symm.trans_le (hf.dens.mono hx.1),
    (hf.dens.mono hx.2).trans_eq hf.dens.prim_one⟩

theorem prim_contOn (hf : H1Density f) : ContinuousOn (prim f) (Icc 0 1) :=
  (prim_cont hf.dens.cont).continuousOn.congr fun _ hx => (prim_clip hx).symm

theorem gapErr_le_two (hf : H1Density f) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    gapErr f X y z ≤ 2 := by
  have h1 := prim_mem hf hy
  have h2 := prim_mem hf hz
  have key (b : Bool) (t : ℝ) (ht : prim f t ∈ Icc (0:ℝ) 1) : |gam f X b t| ≤ 1 := by
    have h3 := upCdf_mem X t
    have h4 := loCdf_mem X t
    rw [abs_le]
    cases b <;> simp only [gam, ite_true, Bool.false_eq_true, ite_false] <;>
      constructor <;> linarith [ht.1, ht.2, h3.1, h3.2, h4.1, h4.2]
  refine gapErr_le fun b c => (abs_sub _ _).trans ?_
  linarith [key b z h2, key c y h1]

/-! ### The largest error in a window -/

/-- The point of [x-l, x+l] nearest to q, moved into [0,1]. -/
def clip (l x q : ℝ) : ℝ := max 0 (min 1 (max (x-l) (min (x+l) q)))

theorem clip_mem_unit (l x q : ℝ) : clip l x q ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_mem (hx : x ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l) (q : ℝ) :
    clip l x q ∈ Icc (x-l) (x+l) := by
  have h1 : x - l ≤ max (x-l) (min (x+l) q) := le_max_left _ _
  have h2 : max (x-l) (min (x+l) q) ≤ x + l := max_le (by linarith) (min_le_left _ _)
  exact ⟨le_max_of_le_right (le_min (by linarith [hx.2]) h1),
    max_le (by linarith [hx.1]) ((min_le_right _ _).trans h2)⟩

/-- D_l(x): the largest |Γ(J)| over the intervals J in [x-l, x+l] ∩ [0,1]. -/
def dev (f : ℝ → ℝ) (X : Fin n → ℝ) (l x : ℝ) : ℝ :=
  ⨆ q : ℚ × ℚ, gapErr f X (clip l x q.1) (clip l x q.2)

theorem dev_nonneg : 0 ≤ dev f X l x := Real.iSup_nonneg fun _ => gapErr_nonneg

/-- A bound for all pairs in the window bounds D. -/
theorem dev_le {C : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l)
    (h : ∀ y ∈ Icc (x-l) (x+l) ∩ Icc 0 1, ∀ z ∈ Icc (x-l) (x+l) ∩ Icc 0 1, gapErr f X y z ≤ C) :
    dev f X l x ≤ C :=
  ciSup_le fun _ => h _ ⟨clip_mem hx hl _, clip_mem_unit _ _ _⟩ _
    ⟨clip_mem hx hl _, clip_mem_unit _ _ _⟩

theorem dev_bdd (hf : H1Density f) :
    BddAbove (range fun q : ℚ × ℚ => gapErr f X (clip l x q.1) (clip l x q.2)) :=
  ⟨2, forall_mem_range.2 fun _ => gapErr_le_two hf (clip_mem_unit _ _ _) (clip_mem_unit _ _ _)⟩

theorem dev_le_two (hf : H1Density f) : dev f X l x ≤ 2 :=
  ciSup_le fun _ => gapErr_le_two hf (clip_mem_unit _ _ _) (clip_mem_unit _ _ _)

/-- Every value of Γ in the window is approximated on the dense set. -/
theorem clip_dense (hf : H1Density f) (hx : x ∈ Icc (0:ℝ) 1) (hl : 0 < l) (b : Bool)
    (hy : y ∈ Icc (x-l) (x+l)) (hy1 : y ∈ Icc (0:ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℚ) (c : Bool), |gam f X c (clip l x q) - gam f X b y| < δ := by
  have hc := prim_contOn hf y hy1
  -- points of the window are fixed by the projection
  have hfix {q : ℝ} (h1 : q ∈ Icc (x-l) (x+l)) (h2 : q ∈ Icc (0:ℝ) 1) : clip l x q = q := by
    rw [clip, min_eq_right h1.2, max_eq_right h1.1, min_eq_right h2.2, max_eq_right h2.1]
  have hclose := Metric.continuousWithinAt_iff'.1 hc δ hδ
  cases b
  · -- approach from the left
    by_cases h0 : max 0 (x-l) < y
    · have h1 : ∀ᶠ t in 𝓝[<] y, dist (prim f t) (prim f y) < δ :=
        (hclose.filter_mono (nhdsWithin_le_iff.2 (by
          filter_upwards [Ioo_mem_nhdsLT ((le_max_left _ _).trans_lt h0)] with t ht
          exact ⟨ht.1.le, ht.2.le.trans hy1.2⟩)))
      obtain ⟨r, hr, hr'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
        (h1.and ((loCdf_left X y).and (Ioo_mem_nhdsLT h0)))
      obtain ⟨q, hq⟩ := exists_rat_btwn hr
      obtain ⟨h2, h3, h4⟩ := hr' ⟨hq.1, hq.2⟩
      have h5 := max_lt_iff.1 h4.1
      refine ⟨q, false, ?_⟩
      rw [hfix ⟨h5.2.le, hq.2.le.trans hy.2⟩ ⟨h5.1.le, hq.2.le.trans hy1.2⟩]
      simp only [gam, Bool.false_eq_true, ite_false, h3.1]
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact h2
    · have h1 : y = max 0 (x-l) := le_antisymm (not_lt.1 h0) (max_le hy1.1 hy.1)
      obtain ⟨q, hq⟩ := exists_rat_lt (x-l)
      refine ⟨q, false, ?_⟩
      have h2 : clip l x q = y := by
        rw [clip, min_eq_right (show (q:ℝ) ≤ x+l by linarith), max_eq_left hq.le,
          min_eq_right (show x-l ≤ 1 by linarith [hx.2]), h1]
      rw [h2, sub_self, abs_zero]; exact hδ
  · by_cases h0 : y < min 1 (x+l)
    · have h1 : ∀ᶠ t in 𝓝[>] y, dist (prim f t) (prim f y) < δ :=
        (hclose.filter_mono (nhdsWithin_le_iff.2 (by
          filter_upwards [Ioo_mem_nhdsGT (h0.trans_le (min_le_left _ _))] with t ht
          exact ⟨hy1.1.trans ht.1.le, ht.2.le⟩)))
      obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        (h1.and ((upCdf_right X y).and (Ioo_mem_nhdsGT h0)))
      obtain ⟨q, hq⟩ := exists_rat_btwn hr
      obtain ⟨h2, h3, h4⟩ := hr' ⟨hq.1, hq.2⟩
      have h5 := lt_min_iff.1 h4.2
      refine ⟨q, true, ?_⟩
      rw [hfix ⟨hy.1.trans hq.1.le, h5.2.le⟩ ⟨hy1.1.trans hq.1.le, h5.1.le⟩]
      simp only [gam, ite_true, h3.2]
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact h2
    · have h1 : y = min 1 (x+l) := le_antisymm (le_min hy1.2 hy.2) (not_lt.1 h0)
      obtain ⟨q, hq⟩ := exists_rat_gt (x+l)
      refine ⟨q, true, ?_⟩
      have h2 : clip l x q = y := by
        rw [clip, min_eq_left hq.le, max_eq_right (show x-l ≤ x+l by linarith),
          max_eq_right (le_min zero_le_one (show 0 ≤ x+l by linarith [hx.1])), h1]
      rw [h2, sub_self, abs_zero]; exact hδ

/-- D_l(x) bounds the error of every interval in the window. -/
theorem gapErr_le_dev (hf : H1Density f) (hx : x ∈ Icc (0:ℝ) 1) (hl : 0 < l)
    (hy : y ∈ Icc (x-l) (x+l)) (hy1 : y ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (x-l) (x+l)) (hz1 : z ∈ Icc (0:ℝ) 1) : gapErr f X y z ≤ dev f X l x := by
  refine gapErr_le fun b c => le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨q, b', h1⟩ := clip_dense (X := X) hf hx hl b hz hz1 (half_pos hδ)
  obtain ⟨r, c', h2⟩ := clip_dense (X := X) hf hx hl c hy hy1 (half_pos hδ)
  have h3 := (gam_le_gapErr b' c').trans (le_ciSup (dev_bdd (X := X) (l := l) (x := x) hf) (r, q))
  rw [abs_lt] at h1 h2
  rw [abs_le] at h3 ⊢
  change _ ∧ _ ≤ dev f X l x at h3
  change -dev f X l x ≤ _ ∧ _ at h3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem dev_mono (hf : H1Density f) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hl : 0 ≤ l)
    (hw : 0 < w) (h1 : y - w ≤ x - l) (h2 : x + l ≤ y + w) : dev f X l x ≤ dev f X w y :=
  dev_le hx hl fun _ ha _ hb => gapErr_le_dev hf hy hw
    ⟨h1.trans ha.1.1, ha.1.2.trans h2⟩ ha.2 ⟨h1.trans hb.1.1, hb.1.2.trans h2⟩ hb.2

/-! ### The two suprema -/

/-- R(x): the largest 8 D_l(x)/l over the lengths l = 2^{-k} with D_l(x) ≥ ε/2. -/
def noise (f : ℝ → ℝ) (X : Fin n → ℝ) (ε x : ℝ) : ℝ :=
  ⨆ k : ℕ, if ε/2 ≤ dev f X ((1/2)^k) x then 8/(1/2)^k * dev f X ((1/2)^k) x else 0

/-- R_h(x): the largest 2 D_l(x)/l over the lengths l = 2^{-k} ≥ h. -/
def farNoise (f : ℝ → ℝ) (X : Fin n → ℝ) (h x : ℝ) : ℝ :=
  ⨆ k : ℕ, if h ≤ (1/2)^k then 2/(1/2)^k * dev f X ((1/2)^k) x else 0

theorem noise_nonneg : 0 ≤ noise f X ε x := Real.iSup_nonneg fun k => by
  split_ifs
  · exact mul_nonneg (by positivity) dev_nonneg
  · exact le_rfl

theorem farNoise_nonneg : 0 ≤ farNoise f X h x := Real.iSup_nonneg fun k => by
  split_ifs
  · exact mul_nonneg (by positivity) dev_nonneg
  · exact le_rfl

/-- With distinct observations short windows have at most one observation. -/
theorem dev_short (hf : H1Density f) (hX : Function.Injective X) (hx : x ∈ Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ l, 0 ≤ l → l < η → dev f X l x ≤ 1/n + δ := by
  have h1 : upCdf X x - loCdf X x ≤ 1/n := by
    rw [upCdf, loCdf, ← sub_div, ← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
    have h2 : ∀ i, ((if X i ≤ x then (1:ℝ) else 0) - if X i < x then (1:ℝ) else 0) =
        if X i = x then 1 else 0 := fun i => by
      rcases lt_trichotomy (X i) x with h | h | h
      · simp [h, h.le, h.ne]
      · simp [h]
      · simp [h.not_ge, h.not_gt, h.ne']
    simp only [h2, Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun i hi j hj => by
      simp only [Finset.mem_filter] at hi hj
      exact hX (hi.2.trans hj.2.symm)
  have h3 : ∀ᶠ t in 𝓝 x, (loCdf X t ∈ Icc (loCdf X x) (upCdf X x) ∧
      upCdf X t ∈ Icc (loCdf X x) (upCdf X x)) := by
    have h0 : loCdf X x ≤ upCdf X x := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) n.cast_nonneg
      by_cases h : X i < x
      · simp [h, h.le]
      · simp only [h, ite_false]; split_ifs <;> norm_num
    rw [← nhdsNE_sup_pure, eventually_sup, eventually_pure, ← nhdsLT_sup_nhdsGT, eventually_sup]
    refine ⟨⟨?_, ?_⟩, ⟨le_rfl, h0⟩, h0, le_rfl⟩
    · filter_upwards [loCdf_left X x] with t ht
      rw [ht.1, ht.2]; exact ⟨⟨le_rfl, h0⟩, le_rfl, h0⟩
    · filter_upwards [upCdf_right X x] with t ht
      rw [ht.1, ht.2]; exact ⟨⟨h0, le_rfl⟩, h0, le_rfl⟩
  obtain ⟨η₁, hη₁, h4⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨η₂, hη₂, h5⟩ := Metric.continuousWithinAt_iff.1 (prim_contOn hf x hx) (δ/2) (half_pos hδ)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun l hl hlη => dev_le hx hl fun y hy z hz => ?_⟩
  obtain ⟨hl1, hl2⟩ := lt_min_iff.1 hlη
  have hd {t : ℝ} (ht : t ∈ Icc (x-l) (x+l)) : dist t x ≤ l := by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have ay := h4 ((hd hy.1).trans_lt hl1)
  have az := h4 ((hd hz.1).trans_lt hl1)
  have cy := abs_lt.1 (h5 hy.2 ((hd hy.1).trans_lt hl2))
  have cz := abs_lt.1 (h5 hz.2 ((hd hz.1).trans_lt hl2))
  refine gapErr_le fun b c => abs_le.2 ?_
  cases b <;> cases c <;> simp only [gam, ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> linarith [ay.1.1, ay.1.2, ay.2.1, ay.2.2, az.1.1, az.1.2, az.2.1, az.2.2,
      cy.1, cy.2, cz.1, cz.2]

theorem noise_bdd (hf : H1Density f) (hX : Function.Injective X) (hx : x ∈ Icc (0:ℝ) 1)
    (hε : 2/n < ε) : BddAbove (range fun k : ℕ =>
      if ε/2 ≤ dev f X ((1/2)^k) x then 8/(1/2)^k * dev f X ((1/2)^k) x else 0) := by
  have h0 : 0 < ε/2 - 1/n := by
    have : (2:ℝ)/n = 2*(1/n) := by ring
    linarith
  obtain ⟨η, hη, h1⟩ := dev_short hf hX hx (half_pos h0)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hη (show (1/2:ℝ) < 1 by norm_num)
  refine ⟨8/(1/2)^m * 2, forall_mem_range.2 fun k => ?_⟩
  split_ifs with hk
  · have hkm : k ≤ m := by
      by_contra h
      have := h1 _ (by positivity) ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (not_le.1 h).le).trans_lt hm)
      linarith
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm)) (dev_le_two hf) dev_nonneg
      (by positivity)
  · positivity

theorem farNoise_bdd (hf : H1Density f) (hh : 0 < h) : BddAbove (range fun k : ℕ =>
      if h ≤ (1/2)^k then 2/(1/2)^k * dev f X ((1/2)^k) x else 0) := by
  refine ⟨2/h * 2, forall_mem_range.2 fun k => ?_⟩
  split_ifs with hk
  · exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hh hk) (dev_le_two hf) dev_nonneg
      (by positivity)
  · positivity

/-- A window with x between u and w is in a dyadic window of less than twice the length. -/
theorem exists_level (hf : H1Density f) (hu : 0 ≤ u) (hw : w ≤ 1) (huw : u < w)
    (hx : x ∈ Icc u w) (hy : y ∈ Icc u w) (hz : z ∈ Icc u w) :
    ∃ k : ℕ, w - u ≤ (1/2)^k ∧ (1/2:ℝ)^k < 2*(w-u) ∧ gapErr f X y z ≤ dev f X ((1/2)^k) x := by
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near_of_lt_one (sub_pos.2 huw)
    (show w - u ≤ 1 by linarith) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  refine ⟨k, h2, by rw [pow_succ] at h1; linarith, gapErr_le_dev hf
    ⟨hu.trans hx.1, hx.2.trans hw⟩ (by positivity) ?_ ⟨hu.trans hy.1, hy.2.trans hw⟩ ?_
    ⟨hu.trans hz.1, hz.2.trans hw⟩⟩ <;> constructor <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

/-- If the error between two points y, z of [u, w] is at least ε/2, then R(x) is at least
4 |Γ|/(w-u), for every x in [u, w]. -/
theorem noise_dom (hf : H1Density f) (hX : Function.Injective X) (hε : 2/n < ε) (hu : 0 ≤ u)
    (hw : w ≤ 1) (huw : u < w) (hx : x ∈ Icc u w) (hy : y ∈ Icc u w) (hz : z ∈ Icc u w)
    (h : ε/2 ≤ gapErr f X y z) : 4 * gapErr f X y z / (w-u) ≤ noise f X ε x := by
  obtain ⟨k, -, h2, h3⟩ := exists_level (X := X) hf hu hw huw hx hy hz
  have h4 := le_ciSup (noise_bdd hf hX ⟨hu.trans hx.1, hx.2.trans hw⟩ hε) k
  simp only [ite_eq_left (h.trans h3)] at h4
  refine le_trans ?_ h4
  have h5 : 0 < w - u := sub_pos.2 huw
  rw [div_mul_eq_mul_div, div_le_div_iff₀ h5 (by positivity)]
  nlinarith [mul_le_mul h3 h2.le (by positivity) dev_nonneg]

/-- Inequality (1): the part of the error above ε, divided by the length, is at most R(x). -/
theorem noise_excess (hf : H1Density f) (hX : Function.Injective X) (hε : 2/n < ε) (hy : 0 ≤ y)
    (hz : z ≤ 1) (hx : x ∈ Icc y z) : max (gapErr f X y z - ε) 0 / (z-y) ≤ noise f X ε x := by
  rcases (hx.1.trans hx.2).eq_or_lt with h | h
  · rw [h, sub_self, div_zero]; exact noise_nonneg
  have h5 : 0 < z - y := sub_pos.2 h
  have hε0 : 0 ≤ ε := (by positivity : (0:ℝ) ≤ 2/n).trans hε.le
  rcases le_total (gapErr f X y z) ε with h1 | h1
  · rw [max_eq_right (sub_nonpos.2 h1), zero_div]; exact noise_nonneg
  · refine le_trans ?_ (noise_dom hf hX hε hy hz h hx ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ (by linarith))
    rw [max_eq_left (sub_nonneg.2 h1)]
    exact div_le_div_of_nonneg_right (by linarith) h5.le

/-- The error divided by the length is at most R_h(x) for intervals of length at least h. -/
theorem farNoise_dom (hf : H1Density f) (hh : 0 < h) (hu : 0 ≤ u) (hw : w ≤ 1) (huw : h ≤ w - u)
    (hx : x ∈ Icc u w) (hy : y ∈ Icc u w) (hz : z ∈ Icc u w) :
    gapErr f X y z / (w-u) ≤ farNoise f X h x := by
  have h5 : 0 < w - u := hh.trans_le huw
  obtain ⟨k, h1, h2, h3⟩ := exists_level (X := X) hf hu hw (sub_pos.1 h5) hx hy hz
  have h4 := le_ciSup (farNoise_bdd (X := X) (x := x) hf hh) k
  simp only [ite_eq_left (huw.trans h1)] at h4
  refine le_trans ?_ h4
  rw [div_mul_eq_mul_div, div_le_div_iff₀ h5 (by positivity)]
  nlinarith [mul_le_mul h3 h2.le (by positivity) dev_nonneg]

/-! ### Measurability in (X, x) -/

theorem gam_measurable (hf : H1Density f) (b : Bool) (l q : ℝ) :
    Measurable fun p : (Fin n → ℝ) × ℝ => gam f p.1 b (clip l p.2 q) := by
  have h0 : Measurable fun p : (Fin n → ℝ) × ℝ => clip l p.2 q := by unfold clip; fun_prop
  have h1 (i : Fin n) : Measurable fun p : (Fin n → ℝ) × ℝ => p.1 i := by fun_prop
  have h2 : Measurable fun p : (Fin n → ℝ) × ℝ => prim f (clip l p.2 q) := by
    convert (prim_cont hf.dens.cont).measurable.comp h0 using 2 with p
    exact (prim_clip (clip_mem_unit _ _ _)).symm
  unfold gam upCdf loCdf
  refine Measurable.sub ?_ h2
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · exact (Finset.measurable_fun_sum _ fun i _ => Measurable.ite (measurableSet_lt (h1 i) h0)
      measurable_const measurable_const).div_const _
  · exact (Finset.measurable_fun_sum _ fun i _ => Measurable.ite (measurableSet_le (h1 i) h0)
      measurable_const measurable_const).div_const _

theorem dev_measurable (hf : H1Density f) (l : ℝ) :
    Measurable fun p : (Fin n → ℝ) × ℝ => dev f p.1 l p.2 := by
  refine Measurable.iSup fun q => ?_
  have h (b c : Bool) := ((gam_measurable (n := n) hf b l q.2).sub (gam_measurable hf c l q.1)).norm
  exact ((h true false).max (h true true)).max ((h false false).max (h false true))

theorem noise_measurable (hf : H1Density f) (ε : ℝ) :
    Measurable fun p : (Fin n → ℝ) × ℝ => noise f p.1 ε p.2 :=
  Measurable.iSup fun _ => Measurable.ite (measurableSet_le measurable_const (dev_measurable hf _))
    ((dev_measurable hf _).const_mul _) measurable_const

theorem farNoise_measurable (hf : H1Density f) (h : ℝ) :
    Measurable fun p : (Fin n → ℝ) × ℝ => farNoise f p.1 h p.2 :=
  Measurable.iSup fun k => by
    split_ifs
    · exact (dev_measurable hf _).const_mul _
    · exact measurable_const

end OracleCount.TautString
