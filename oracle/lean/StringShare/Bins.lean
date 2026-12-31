import StringShare.Hull

/-! # The bin around a point is random but its law does not depend on the point

The bin of x for the path w is the bin of 0 for the path seen from x (`see_bin`). The ends of the bin
of 0 are measurable functions of the path. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.StringShare
open OracleCount.Penalised.Local (Path)
open TautRange

variable {w : Path} {a b c x y z t : ℝ}

/-! ### The path seen from x -/

theorem V_see (x : ℝ) (w : Path) (s : ℝ) : V (see x w) s = V w (x+s) - w x + x^2 + 2*x*s := by
  change w (x+s) - w x - s^2 = w (x+s) - (x+s)^2 - w x + x^2 + 2*x*s
  ring

theorem see_tame (h : Tame w) (x : ℝ) : Tame (see x w) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C*(1+|x|) + |x| + x^2/2 + |w x|, by positivity, fun t => ?_⟩
  change w (x+t) - w x ≤ _
  have h1 := h (x+t)
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le x t) hC
  have h3 := neg_abs_le (w x)
  have h4 : x*t ≤ |x| * |t| := (le_abs_self _).trans (abs_mul _ _).le
  nlinarith [mul_nonneg (mul_nonneg hC (abs_nonneg x)) (abs_nonneg t), abs_nonneg x, abs_nonneg t,
    mul_nonneg (abs_nonneg (w x)) (abs_nonneg t), mul_nonneg (sq_nonneg x) (abs_nonneg t)]

theorem see_touch (x s : ℝ) : Touch (see x w) s ↔ Touch w (x+s) := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c-2*x, fun u => ?_⟩
    have := h (u-x)
    simp only [V_see, add_sub_cancel] at this
    linarith
  · rintro ⟨c, h⟩
    refine ⟨c+2*x, fun u => ?_⟩
    have := h (x+u)
    simp only [V_see]
    linarith

/-- **The bin of x is the bin of 0 for the path seen from x.** -/
theorem see_bin (h : Tame w) (x : ℝ) : lft (see x w) 0 = lft w x - x ∧ rgt (see x w) 0 = rgt w x - x := by
  obtain ⟨c, h1, h2, h3, h4⟩ := bin_spec h x
  constructor
  · refine lft_eq (by linarith) ((see_touch x _).2 (by rw [add_sub_cancel]; exact ⟨c, h3⟩))
      fun s hs ht => ?_
    have := le_lft ((see_touch x s).1 ht) (show x+s ≤ x by linarith)
    linarith
  · refine rgt_eq (by linarith) ((see_touch x _).2 (by rw [add_sub_cancel]; exact ⟨c, h4⟩))
      fun s hs ht => ?_
    have := rgt_le ((see_touch x s).1 ht) (show x ≤ x+s by linarith)
    linarith

theorem see_slope (h : Tame w) (hx : ¬ Touch w x) : slope (see x w) 0 = slope w x + 2*x := by
  obtain ⟨h1, h2, -⟩ := line_above h hx
  unfold slope
  rw [(see_bin h x).1, (see_bin h x).2, V_see, V_see, add_sub_cancel, add_sub_cancel]
  have : rgt w x - lft w x ≠ 0 := by linarith
  rw [show rgt w x - x - (lft w x - x) = rgt w x - lft w x by ring]
  field_simp; ring

theorem see_hull (h : Tame w) (x : ℝ) : hull (see x w) 0 = hull w x - V w x := by
  by_cases hx : Touch w x
  · have h1 : Touch (see x w) 0 := (see_touch x 0).2 (by rwa [add_zero])
    rw [(hull_touch hx).2.2.1, (hull_touch h1).2.2.1, sub_self]
    simp [V, see]
  · unfold hull
    rw [see_slope h hx, (see_bin h x).1, V_see, add_sub_cancel]
    unfold V; ring

/-! ### The path is tame -/

theorem motion_tame : ∀ᵐ w ∂motion, Tame w := by
  have h1 : ∀ᵐ w ∂motion, ∃ N : ℕ, ∀ q : ℚ, w (q:ℝ) ≤ N + (q:ℝ)^2 := by
    have hm : MeasurableSet {w : Path | ∃ N : ℕ, ∀ q : ℚ, w (q:ℝ) ≤ N + (q:ℝ)^2} := by
      simp only [ofPred_exists, ofPred_forall]
      exact .iUnion fun N => .iInter fun q => measurableSet_le (ev _) measurable_const
    rw [motion, ae_map_iff join_meas.aemeasurable hm]
    filter_upwards [Z_top] with p hp
    obtain ⟨N, hN⟩ := exists_nat_ge (X (Z p) p - (Z p)^2)
    exact ⟨N, fun q => by have := hp q; change X q p ≤ _; linarith⟩
  filter_upwards [(stretch_law (l := 2) two_pos).quasiMeasurePreserving.ae h1] with w ⟨N, hN⟩
  have h2 (s : ℝ) : stretch 2 w s ≤ N + s^2 :=
    Rat.denseRange_cast.induction_on (p := fun s : ℝ => stretch 2 w s ≤ N + s^2) s
      (isClosed_le (stretch 2 w).continuous (by fun_prop)) hN
  refine ⟨2*N, by positivity, fun t => ?_⟩
  have h3 : (√2)⁻¹ * w (2*(t/2)) ≤ N + (t/2)^2 := h2 (t/2)
  rw [mul_div_cancel₀ _ two_ne_zero, inv_mul_le_iff₀ (by positivity)] at h3
  have h4 : √2 ≤ 2 := by rw [Real.sqrt_le_left two_pos.le]; norm_num
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (N:ℝ) + (t/2)^2 by positivity)
  have h6 : 0 ≤ (N:ℝ)*|t| := by positivity
  nlinarith

/-! ### Measurability -/

/-- Vertices in terms of chords. -/
def Cond (w : Path) (t : ℝ) : Prop :=
  ∀ a b, a < t → t < b → (b-t)*V w a + (t-a)*V w b ≤ (b-a)*V w t

theorem cond_touch (h : Tame w) : Cond w t ↔ Touch w t := by
  constructor
  · intro hc
    by_contra ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := line_above h ht
    have h6 := hc _ _ h1 h2
    have e1 : V w (lft w t) = hull w t + slope w t*(lft w t - t) := by unfold hull; ring
    have e2 : V w (rgt w t) = hull w t + slope w t*(rgt w t - t) := by
      have a := h3 (rgt w t); have b := h4 (lft w t); linarith
    have h7 : (rgt w t - lft w t)*hull w t ≤ (rgt w t - lft w t)*V w t := by
      rw [e1, e2] at h6; linarith
    have h8 := le_of_mul_le_mul_left h7 (by linarith)
    exact ht ⟨slope w t, fun s => by linarith [h5 s]⟩
  · rintro ⟨c, hc⟩ a b ha hb
    nlinarith [hc a, hc b]

theorem cond_closed (σ q : ℝ) : IsClosed {w : Path | ∃ u ∈ Icc 0 q, Cond w (σ*u)} := by
  have h1 : IsClosed {p : Path × Icc (0:ℝ) q | Cond p.1 (σ*p.2)} := by
    simp only [Cond, ofPred_forall]
    have hV {g : Path × Icc (0:ℝ) q → ℝ} (hg : Continuous g) : Continuous fun p => V p.1 (g p) := by
      unfold V
      exact (continuous_eval.comp (continuous_fst.prodMk hg)).sub (hg.pow 2)
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    have hs : Continuous fun p : Path × Icc (0:ℝ) q => σ*(p.2:ℝ) := by fun_prop
    have e : {p : Path × Icc (0:ℝ) q | a < σ*p.2 → σ*p.2 < b →
        (b-σ*p.2)*V p.1 a + (σ*p.2-a)*V p.1 b ≤ (b-a)*V p.1 (σ*p.2)} =
        {p | σ*p.2 ≤ a} ∪ ({p | b ≤ σ*p.2} ∪
          {p | (b-σ*p.2)*V p.1 a + (σ*p.2-a)*V p.1 b ≤ (b-a)*V p.1 (σ*p.2)}) := by
      ext p
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · intro h
        by_cases h1 : σ*p.2 ≤ a
        · exact .inl h1
        by_cases h2 : b ≤ σ*p.2
        · exact .inr (.inl h2)
        exact .inr (.inr (h (not_le.1 h1) (not_le.1 h2)))
      · rintro (h | h | h) h1 h2
        · exact absurd h (not_le.2 h1)
        · exact absurd h (not_le.2 h2)
        · exact h
    rw [e]
    refine (isClosed_le hs continuous_const).union ((isClosed_le continuous_const hs).union
      (isClosed_le (((continuous_const.sub hs).mul (hV continuous_const)).add
        ((hs.sub continuous_const).mul (hV continuous_const))) ((hV hs).const_mul _)))
  have h2 := isClosedMap_fst_of_compactSpace _ h1
  convert h2 using 1
  ext w
  simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right, Subtype.exists]
  exact ⟨fun ⟨u, h, h'⟩ => ⟨u, h, h'⟩, fun ⟨u, h, h'⟩ => ⟨u, h, h'⟩⟩

/-- The distance to the next vertex in the direction σ. -/
def reach (σ : ℝ) (w : Path) : ℝ := sInf {u | 0 ≤ u ∧ Cond w (σ*u)}

theorem reach_nonneg (σ : ℝ) (w : Path) : 0 ≤ reach σ w := Real.sInf_nonneg fun _ h => h.1

theorem reach_meas (σ : ℝ) : Measurable (reach σ) := by
  let E (q : ℝ) : Set Path := {w | ∃ u ∈ Icc 0 q, Cond w (σ*u)}
  have hE (q) : MeasurableSet (E q) := (cond_closed σ q).measurableSet
  refine measurable_of_Iio fun q => ?_
  rcases le_or_gt q 0 with hq | hq
  · have e : reach σ ⁻¹' Iio q = ∅ := by
      ext w; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hq.trans (reach_nonneg σ w)
    rw [e]; exact .empty
  have e : reach σ ⁻¹' Iio q = (⋃ r : ℚ, ⋃ _ : (r:ℝ) < q, E r) ∪ (⋃ n : ℕ, E n)ᶜ := by
    ext w
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_compl_iff, exists_prop, not_exists]
    have hb : BddBelow {u | 0 ≤ u ∧ Cond w (σ*u)} := ⟨0, fun _ h => h.1⟩
    constructor
    · intro h
      by_cases hn : {u | 0 ≤ u ∧ Cond w (σ*u)}.Nonempty
      · obtain ⟨u, hu, h1⟩ := (csInf_lt_iff hb hn).1 h
        obtain ⟨r, h2, h3⟩ := exists_rat_btwn h1
        exact .inl ⟨r, h3, u, ⟨hu.1, h2.le⟩, hu.2⟩
      · exact .inr fun n ⟨u, hu, h1⟩ => hn ⟨u, hu.1, h1⟩
    · rintro (⟨r, h1, u, h2, h3⟩ | h)
      · exact (csInf_le hb ⟨h2.1, h3⟩).trans_lt (h2.2.trans_lt h1)
      · have : {u | 0 ≤ u ∧ Cond w (σ*u)} = ∅ := by
          refine eq_empty_of_forall_notMem fun u hu => ?_
          obtain ⟨n, hn⟩ := exists_nat_ge u
          exact h n ⟨u, ⟨hu.1, hn⟩, hu.2⟩
        rw [reach, this, Real.sInf_empty]; exact hq
  rw [e]
  exact (MeasurableSet.iUnion fun r : ℚ => MeasurableSet.iUnion fun _ : (r:ℝ) < q => hE r).union
    (MeasurableSet.iUnion fun n : ℕ => hE n).compl

theorem reach_eq (h : Tame w) : rgt w 0 = reach 1 w ∧ lft w 0 = -reach (-1) w := by
  obtain ⟨c, h1, h2, h3, h4⟩ := bin_spec h 0
  constructor
  · unfold rgt reach
    simp only [one_mul, cond_touch h]
  · have : IsLeast {u | 0 ≤ u ∧ Cond w (-1*u)} (-lft w 0) := by
      refine ⟨⟨by linarith, ?_⟩, fun u hu => ?_⟩
      · rw [neg_one_mul, neg_neg, cond_touch h]; exact ⟨c, h3⟩
      · have h5 := le_lft ((cond_touch h).1 hu.2) (show -1*u ≤ 0 by linarith [hu.1])
        linarith
    rw [reach, this.csInf_eq, neg_neg]

end OracleCount.StringShare
