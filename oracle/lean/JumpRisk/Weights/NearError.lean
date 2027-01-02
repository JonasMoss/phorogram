module

public import JumpRisk.Weights.Near

/-! # The error of the models near a tree

Going down the tree, the mass of a piece of width w differs from that of h by a factor
exp(±3/√(Nw)) at most, since the errors at the nodes above it form a geometric series. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk.Weights

variable {h U : ℝ → ℝ} {c M a w η N : ℝ}

/-- The relative error of a mass at width w. -/
def level (N w : ℝ) : ℝ := 1 / √(N * w)

theorem level_half (hN : 0 < N) (hw : 0 < w) : 4 * level N w ≤ 3 * level N (w/2) := by
  have h1 : 0 < √(N * w) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < √(N * (w/2)) := Real.sqrt_pos.2 (by positivity)
  have h3 : √(N * (w/2)) ≤ 3/4 * √(N * w) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_pos hN hw]
  rw [level, level, mul_one_div, mul_one_div, div_le_div_iff₀ h1 h2]
  linarith

theorem level_bounds (hN : 0 < N) (hw : 0 < w) (h1 : 1 ≤ N * w) :
    0 < level N w ∧ level N w ≤ 1 ∧ noise N w ≤ level N w ∧ level N w ^ 2 = 1 / (N * w) := by
  have h2 : 1 ≤ √(N * w) := Real.one_le_sqrt.2 h1
  refine ⟨by unfold level; positivity, (div_le_one (by positivity)).2 h2, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
  · rw [level, div_pow, Real.sq_sqrt (by positivity), one_pow]

/-- A small relative error, as a factor. -/
theorem scale {z z₀ y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (h0 : 0 ≤ z₀) (h : 4 * |z - z₀| ≤ z₀ * y) :
    Real.exp (-y) * z₀ ≤ z ∧ z ≤ Real.exp y * z₀ := by
  have h1 := Real.add_one_le_exp y
  have h2 : Real.exp (-y) ≤ 1 - y/4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ h1
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h3 := neg_abs_le (z - z₀)
  have h4 := le_abs_self (z - z₀)
  have h5 := mul_le_mul_of_nonneg_right h2 h0
  have h6 := mul_le_mul_of_nonneg_right h1 h0
  have h7 := mul_nonneg h0 hy
  constructor <;> nlinarith

theorem exp_sub_one_le {y : ℝ} (_ : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (4*y) - 1 ≤ 4 * y * Real.exp 4 := by
  have h1 := Real.add_one_le_exp (-(4*y))
  have h2 : Real.exp (4*y) * Real.exp (-(4*y)) = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (4*y)).le
  have h4 : Real.exp (4*y) ≤ Real.exp 4 := Real.exp_le_exp.2 (by linarith)
  nlinarith

theorem dens_meas_x {d : ℕ} (m : Conf d) (a w : ℝ) : Measurable (dens d m a w) :=
  (dens_meas d a w).comp (measurable_const.prodMk measurable_id)

/-- The constant of `near_err`. -/
def errC (M : ℝ) : ℝ := 72 * (M * Real.exp 4) ^ 2

theorem Shape.sq_ii (s : Shape h U c M) (ha : 0 ≤ a) (hw : 0 < w) (h1 : a + w ≤ 1) {g : ℝ → ℝ}
    (hg : Measurable g) {l B : ℝ} (hB : ∀ x ∈ Ioc a (a+w), l ≤ g x ∧ g x ≤ B) :
    IntervalIntegrable (fun x => (g x - h x) ^ 2) volume a (a+w) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine Measure.integrableOn_of_bounded (M := (|l| + |B| + M) ^ 2) (by simp)
    ((hg.sub s.meas).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have h2 := s.mem ha hw h1 hx
  have := hB x hx
  have := s.low x h2
  have := s.up x h2
  have := s.c0
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩) 2 <;>
    linarith [neg_abs_le l, le_abs_self B, abs_nonneg l, abs_nonneg B]

/-- **The models near a tree** are bounded away from zero and their error is small. The number q is
the density that the nodes above give to the interval. -/
theorem near_err (s : Shape h U c M) (hN : 0 < N) (hη : 0 < η) (hη1 : η ≤ c / (8 * M)) :
    ∀ (d k : ℕ) (T : Tree) (a w q : ℝ) (m : Conf (d+1)), 0 ≤ a → 0 < w → a + w ≤ 1 → k ≤ d →
    Fits (k+1) T → 2 ^ k ≤ N * w → m ∈ near N η h (d+1) T a w →
    Real.exp (-(3 * level N w)) * mean h a w ≤ q → q ≤ Real.exp (3 * level N w) * mean h a w →
    (∀ x ∈ Ioc a (a+w), c / 2 * Real.exp (-4) ≤ q * dens (d+1) m a w x ∧
      q * dens (d+1) m a w x ≤ 2 * M * Real.exp 4) ∧
    ∫ x in a..(a+w), (q * dens (d+1) m a w x - h x) ^ 2 ≤ 2 * err h T a w + errC M * T.leaves / N
  | d, _, .leaf, a, w, q, ((k, t), l, r), ha, hw, h1, _, _, hNw, hm, q1, q2 => by
      obtain ⟨⟨hk, ht, -⟩, -⟩ := hm
      simp only [mem_singleton_iff] at hk ht
      subst hk
      have hc := s.c0
      have hcM := s.le
      have hM : 0 < M := hc.trans_le hcM
      obtain ⟨y0, y1, y2, y3⟩ := level_bounds hN hw ((one_le_pow₀ one_le_two).trans hNw)
      set y := level N w
      have hm := s.mean_mem ha hw h1
      have hm0 := s.mean_pos ha hw h1
      have ht0 := tLeaf_abs h a w
      have hη2 : 8 * η ≤ 1 := by
        have : c / (8 * M) ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have key : ∀ x ∈ Ioc a (a+w), Real.exp (-(4*y)) * piece h a w x ≤
          q * dens (d+1) ((.line, t), l, r) a w x ∧ q * dens (d+1) ((.line, t), l, r) a w x ≤
          Real.exp (4*y) * piece h a w x ∧ c/2 ≤ piece h a w x ∧ piece h a w x ≤ 3/2 * M := by
        intro x hx
        have b := line_bounds (t := tLeaf h a w) hw hx
        have hu : |2 * (x - a) / w - 1| ≤ 1 := by
          have := line_bounds (t := 1) hw hx
          rw [abs_one] at this
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have hz : 4 * |(1 + t * (2 * (x - a) / w - 1)) - (1 + tLeaf h a w * (2 * (x - a) / w - 1))|
            ≤ (1 + tLeaf h a w * (2 * (x - a) / w - 1)) * y := by
          have e : (1 + t * (2 * (x - a) / w - 1)) - (1 + tLeaf h a w * (2 * (x - a) / w - 1)) =
            (t - tLeaf h a w) * (2 * (x - a) / w - 1) := by ring
          rw [e, abs_mul]
          have p1 := mul_le_of_le_one_right (abs_nonneg (t - tLeaf h a w)) hu
          have p2 := mul_le_mul_of_nonneg_left y2 hη.le
          have p3 := mul_le_mul_of_nonneg_right hη2 y0.le
          have p4 := mul_le_mul_of_nonneg_right (by linarith : 1/2 ≤
            1 + tLeaf h a w * (2 * (x - a) / w - 1)) y0.le
          linarith
        obtain ⟨z1, z2⟩ := scale y0.le y1 (by linarith) hz
        have e4 : Real.exp (4*y) = Real.exp (3*y) * Real.exp y := by rw [← Real.exp_add]; ring_nf
        have e5 : Real.exp (-(4*y)) = Real.exp (-(3*y)) * Real.exp (-y) := by
          rw [← Real.exp_add]; ring_nf
        simp only [dens, piece]
        set z₀ := 1 + tLeaf h a w * (2 * (x - a) / w - 1)
        have hz0 : 0 < z₀ := by linarith
        refine ⟨?_, ?_, by nlinarith, by nlinarith⟩
        · rw [e5]
          calc _ = Real.exp (-(3*y)) * mean h a w * (Real.exp (-y) * z₀) := by ring
            _ ≤ _ := mul_le_mul q1 z1 (by positivity) (le_trans (by positivity) q1)
        · rw [e4]
          calc _ ≤ Real.exp (3*y) * mean h a w * (Real.exp y * z₀) :=
                mul_le_mul q2 z2 (le_trans (by positivity) z1) (by positivity)
            _ = _ := by ring
      have e4 : Real.exp (4*y) ≤ Real.exp 4 := Real.exp_le_exp.2 (by linarith)
      have e4' : Real.exp (-4) ≤ Real.exp (-(4*y)) := Real.exp_le_exp.2 (by linarith)
      have bd : ∀ x ∈ Ioc a (a+w), c / 2 * Real.exp (-4) ≤
          q * dens (d+1) ((.line, t), l, r) a w x ∧
          q * dens (d+1) ((.line, t), l, r) a w x ≤ 2 * M * Real.exp 4 := fun x hx => by
        obtain ⟨k1, k2, k3, k4⟩ := key x hx
        constructor
        · refine le_trans ?_ k1
          rw [mul_comm]
          exact mul_le_mul e4' k3 (by positivity) (Real.exp_pos _).le
        · refine k2.trans ?_
          rw [mul_comm]
          exact mul_le_mul (by linarith) e4 (Real.exp_pos _).le (by positivity)
      refine ⟨bd, ?_⟩
      have md : Measurable fun x => q * dens (d+1) ((.line, t), l, r) a w x :=
        (dens_meas_x _ a w).const_mul q
      have mp : Measurable (piece h a w) := by unfold piece; fun_prop
      have h2 := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : a ≤ a+w)
        (s.sq_ii ha hw h1 md bd) (((s.sq_ii ha hw h1 mp fun x hx => (key x hx).2.2).const_mul 2).add
          (intervalIntegrable_const (c := errC M * y ^ 2))) fun x hx => by
            obtain ⟨k1, k2, k3, k4⟩ := key x (Ioo_subset_Ioc_self hx)
            have h3 := exp_sub_one_le y0.le y1
            have h5 : 1 - Real.exp (-(4*y)) ≤ Real.exp (4*y) - 1 := by
              have p1 := Real.add_one_le_exp (4*y)
              have p2 := Real.add_one_le_exp (-(4*y))
              linarith
            have h6 : |q * dens (d+1) ((.line, t), l, r) a w x - piece h a w x| ≤
                6 * (M * Real.exp 4) * y := by
              have h7 : piece h a w x * (Real.exp (4*y) - 1) ≤ 6 * (M * Real.exp 4) * y := by
                have h8 : 0 ≤ Real.exp (4*y) - 1 := by linarith [Real.add_one_le_exp (4*y)]
                calc _ ≤ 3/2 * M * (4 * y * Real.exp 4) := mul_le_mul k4 h3 h8 (by positivity)
                  _ = _ := by ring
              have h9 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ piece h a w x)
              exact abs_le.2 ⟨by linarith, by linarith⟩
            have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
            rw [sq_abs] at h7
            simp only [errC]
            nlinarith [sq_nonneg (q * dens (d+1) ((.line, t), l, r) a w x - piece h a w x -
              (piece h a w x - h x))]
      refine h2.trans_eq ?_
      rw [intervalIntegral.integral_add ((s.sq_ii ha hw h1 mp fun x hx => (key x hx).2.2).const_mul 2)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul, y3, err, Tree.leaves]
      field_simp; simp; ring
  | _, 0, .node l r, _, _, _, _, _, _, _, _, hf, _, _, _, _ => hf.1.elim
  | d+1, i+1, .node l r, a, w, q, ((k, t), ml, mr), ha, hw, h1, hd', hf, hNw, hm, q1, q2 => by
      obtain ⟨⟨hk, ht, ht1⟩, hml, hmr⟩ := hm
      simp only [mem_singleton_iff] at hk ht ht1
      subst hk
      have hc := s.c0
      have hcM := s.le
      have hM : 0 < M := hc.trans_le hcM
      have hw' := half_pos hw
      obtain ⟨y0, y1, y2, y3⟩ := level_bounds hN hw ((one_le_pow₀ one_le_two).trans hNw)
      have hy := level_half hN hw
      set y := level N w
      set y' := level N (w/2)
      have hm0 := s.mean_pos ha hw h1
      obtain ⟨s1, s2⟩ := s.node_share ha hw h1
      obtain ⟨m1, m2⟩ := s.tNode_share ha hw h1
      have hcM0 : 0 < c / M := by positivity
      have hη2 : 8 * η ≤ c / M := by
        have : c / (8 * M) = c / M / 8 := by field_simp
        linarith
      have hw2 : 2 ^ i ≤ N * (w/2) := by rw [pow_succ] at hNw; linarith
      have hd : 4 * |t - tNode h a w| ≤ c / M * y := by
        have p2 := mul_le_mul_of_nonneg_left y2 hη.le
        have p3 := mul_le_mul_of_nonneg_right hη2 y0.le
        have p4 := mul_nonneg hη.le y0.le
        linarith
      have go : ∀ z z₀ : ℝ, c / M ≤ z₀ → |z - z₀| = |t - tNode h a w| →
          Real.exp (-(3*y')) * (mean h a w * z₀) ≤ q * z ∧
            q * z ≤ Real.exp (3*y') * (mean h a w * z₀) := fun z z₀ hz e => by
        obtain ⟨z1, z2⟩ := scale (z := z) (z₀ := z₀) y0.le y1 (by linarith) (by
          rw [e]; exact hd.trans (mul_le_mul_of_nonneg_right hz y0.le))
        have hz0 : 0 < z₀ := by linarith
        have e4 : Real.exp (3*y) * Real.exp y ≤ Real.exp (3*y') := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have e5 : Real.exp (-(3*y')) ≤ Real.exp (-(3*y)) * Real.exp (-y) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        constructor
        · calc _ ≤ Real.exp (-(3*y)) * Real.exp (-y) * (mean h a w * z₀) := by gcongr
            _ = Real.exp (-(3*y)) * mean h a w * (Real.exp (-y) * z₀) := by ring
            _ ≤ _ := mul_le_mul q1 z1 (by positivity) (le_trans (by positivity) q1)
        · calc _ ≤ Real.exp (3*y) * mean h a w * (Real.exp y * z₀) :=
                mul_le_mul q2 z2 (le_trans (by positivity) z1) (by positivity)
            _ = Real.exp (3*y) * Real.exp y * (mean h a w * z₀) := by ring
            _ ≤ _ := by gcongr
      obtain ⟨l1, l2⟩ := go (1+t) _ s1 (by congr 1; ring)
      obtain ⟨r1, r2⟩ := go (1-t) _ s2 (by rw [← abs_neg]; congr 1; ring)
      rw [m1] at l1 l2
      rw [m2] at r1 r2
      obtain ⟨bl, el⟩ := near_err s hN hη hη1 d i l a (w/2) (q * (1+t)) ml ha hw' (by linarith)
        (by omega) hf.1 hw2 hml l1 l2
      obtain ⟨br, er⟩ := near_err s hN hη hη1 d i r (a + w/2) (w/2) (q * (1-t)) mr (by linarith) hw'
        (by linarith) (by omega) hf.2 hw2 hmr r1 r2
      have e0 : a + w/2 + w/2 = a + w := by ring
      rw [e0] at br er
      have c1 : ∀ x ∈ Ioc a (a + w/2), q * dens (d+1+1) ((.split, t), ml, mr) a w x =
          q * (1+t) * dens (d+1) ml a (w/2) x := fun x hx => by
        rw [dens]; simp only [hx.2, ↓reduceIte]; ring
      have c2 : ∀ x ∈ Ioc (a + w/2) (a + w), q * dens (d+1+1) ((.split, t), ml, mr) a w x =
          q * (1-t) * dens (d+1) mr (a + w/2) (w/2) x := fun x hx => by
        rw [dens]; simp only [not_le.2 hx.1, ↓reduceIte]; ring
      have bd : ∀ x ∈ Ioc a (a+w), c / 2 * Real.exp (-4) ≤
          q * dens (d+1+1) ((.split, t), ml, mr) a w x ∧
          q * dens (d+1+1) ((.split, t), ml, mr) a w x ≤ 2 * M * Real.exp 4 := fun x hx => by
        rcases le_or_gt x (a + w/2) with p | p
        · rw [c1 x ⟨hx.1, p⟩]; exact bl x ⟨hx.1, p⟩
        · rw [c2 x ⟨p, hx.2⟩]; exact br x ⟨p, hx.2⟩
      refine ⟨bd, ?_⟩
      have md : Measurable fun x => q * dens (d+1+1) ((.split, t), ml, mr) a w x :=
        (dens_meas_x _ a w).const_mul q
      have i := s.sq_ii ha hw h1 md bd
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + w/2)
        (i.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                        exact Icc_subset_Icc le_rfl (by linarith)))
        (i.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                        exact Icc_subset_Icc (by linarith) le_rfl)),
        intervalIntegral.integral_congr_ae (g := fun x =>
          (q * (1+t) * dens (d+1) ml a (w/2) x - h x) ^ 2) (ae_of_all _ fun x hx => by
            rw [uIoc_of_le (by linarith)] at hx; simp only [c1 x hx]),
        intervalIntegral.integral_congr_ae (a := a + w/2) (g := fun x =>
          (q * (1-t) * dens (d+1) mr (a + w/2) (w/2) x - h x) ^ 2) (ae_of_all _ fun x hx => by
            rw [uIoc_of_le (by linarith)] at hx; simp only [c2 x hx])]
      refine (add_le_add el er).trans_eq ?_
      rw [err, Tree.leaves, Nat.cast_add]
      ring

end OracleCount.JumpRisk.Weights
