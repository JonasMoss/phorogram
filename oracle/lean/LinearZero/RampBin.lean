module

public import LinearZero.Interface
public import Rigid.CommonKnots
public import Rigid.AgreePart
public import FreeCuts.TurningDraw

/-!
# Best histograms for `2x`: one sample

Here is no probability. The loss of a bin is `c² / L - 2 c (x + y)`, for a bin from `x` to `y` with
the share `c` of the observations and the length `L`.

* An occupied bin is never followed by an empty bin (`occupied`).
* Two best histograms with a common knot `q`, and the same value of `edge` on the left of `q`, have
  the same bin on the left of `q` (`same_bin`). Otherwise the bin of one of them is lower and
  longer. Cut this bin at the left end of the other bin, with the count of the other histogram: the
  loss falls.
* If no inner knot has a force, the first bin is empty (`first_empty`). Otherwise every bin from `x`
  to `y` is shorter than `√S y - √S x`, where `S` is the share of the observations to the left. The
  sum of the lengths would be less than 1.
-/

open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace LinearZero
open FreeCuts Rigid

variable {n : ℕ} {X : Fin n → ℝ} {a b p q z : Knot} {s u v u' v' : List Knot}

/-! ## The density -/

theorem ramp_eq {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : ramp x = 2 * x := indicator_of_mem h _

theorem ramp_continuousOn : ContinuousOn ramp (Icc 0 1) :=
  (continuousOn_const.mul continuousOn_id).congr fun _ h => ramp_eq h

theorem integral_ramp {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) :
    ∫ t in x..y, ramp t = y ^ 2 - x ^ 2 := by
  have : ∫ t in x..y, ramp t = ∫ t in x..y, 2 * t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le h] at ht
      exact ramp_eq ⟨h0.trans ht.1, ht.2.trans h1⟩
  rw [this, intervalIntegral.integral_const_mul, integral_id]; ring

theorem ramp_density : IsDensity ramp where
  meas := (measurable_const.mul measurable_id).indicator measurableSet_Icc
  nonneg := fun x => indicator_nonneg
    (fun y (h : y ∈ Icc (0 : ℝ) 1) => mul_nonneg zero_le_two h.1) x
  outside := fun _ h => indicator_of_notMem h _
  integrable := (integrable_indicator_iff measurableSet_Icc).2
    (Continuous.integrableOn_Icc (by fun_prop))
  total := by rw [integral_ramp le_rfl zero_le_one le_rfl]; norm_num

/-! ## One bin -/

/-- Two neighbouring knots of a partition. -/
theorem step (h : IsPartition X (u ++ a :: b :: v)) :
    0 ≤ a.1 ∧ a.1 < b.1 ∧ b.1 ≤ 1 ∧ a.2 ≤ b.2 := by
  have hp := Notch.pairwise h
  have hc := h.chain
  rw [List.isChain_append] at hc
  simp only [List.isChain_cons_cons] at hc
  exact ⟨(h.mem_Icc a (by simp)).1, hc.2.1.1.1, (h.mem_Icc b (by simp)).2, hc.2.1.1.2⟩

theorem mean_ramp (h0 : 0 ≤ a.1) (h : a.1 < b.1) (h1 : b.1 ≤ 1) : mean ramp a b = a.1 + b.1 := by
  rw [mean, integral_ramp h0 h.le h1, div_eq_iff (sub_pos.2 h).ne']; ring

/-- Height times length is the share of the observations. -/
theorem height_mul (hn : 0 < n) (h : a.1 < b.1) :
    height n a b * (b.1 - a.1) = (b.2 : ℝ) / n - (a.2 : ℝ) / n := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have := (sub_pos.2 h).ne'
  unfold height; field_simp

theorem height_nonneg (hn : 0 < n) (h : a.1 < b.1) (hc : a.2 ≤ b.2) : 0 ≤ height n a b := by
  have := sub_pos.2 h
  have hc : (0 : ℝ) ≤ b.2 - a.2 := sub_nonneg.2 (by exact_mod_cast hc)
  unfold height; positivity

theorem height_pos (hn : 0 < n) (h : a.1 < b.1) (hc : a.2 < b.2) : 0 < height n a b := by
  have := sub_pos.2 h
  have hc : (0 : ℝ) < b.2 - a.2 := sub_pos.2 (by exact_mod_cast hc)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold height; positivity

theorem height_empty (hc : a.2 = b.2) : height n a b = 0 := by simp [height, hc]

theorem edge_right (h0 : 0 ≤ a.1) (h : a.1 < b.1) (h1 : b.1 ≤ 1) :
    edge ramp n a b b.1 = height n a b ^ 2 + 2 * height n a b * (b.1 - a.1) := by
  rw [edge, mean_ramp h0 h h1, ramp_eq ⟨h0.trans h.le, h1⟩]; ring

theorem edge_left (h0 : 0 ≤ a.1) (h : a.1 < b.1) (h1 : b.1 ≤ 1) :
    edge ramp n a b a.1 = height n a b ^ 2 - 2 * height n a b * (b.1 - a.1) := by
  rw [edge, mean_ramp h0 h h1, ramp_eq ⟨h0, h.le.trans h1⟩]; ring

/-- The price of a cut for the density `2x`. -/
theorem cut_ramp (hn : 0 < n) (h0 : 0 ≤ a.1) (h1 : a.1 < z.1) (h2 : z.1 < b.1) (h3 : b.1 ≤ 1) :
    binLoss ramp n a b - (binLoss ramp n a z + binLoss ramp n z b) =
      (z.1 - a.1) * (b.1 - z.1) / (b.1 - a.1) * ((height n z b - height n a z) *
        (2 * (b.1 - a.1) - (height n z b - height n a z))) := by
  have e := split_identity (f := ramp) hn h1 h2 ramp_density.integrable.intervalIntegrable
  have m1 := mean_ramp h0 h1 (h2.le.trans h3)
  have m2 := mean_ramp (h0.trans h1.le) h2 h3
  unfold mean at m1 m2
  rw [e, m1, m2]; ring

/-- A cut of a bin of a best histogram does not lower the loss. -/
theorem no_cut (hn : 0 < n) (h : IsOptimal ramp X (u ++ a :: b :: v)) (h1 : a.1 < z.1)
    (h2 : z.1 < b.1) (hz : below X z.1 ≤ z.2 ∧ z.2 ≤ upto X z.1) :
    (height n z b - height n a z) * (2 * (b.1 - a.1) - (height n z b - height n a z)) ≤ 0 := by
  obtain ⟨h0, -, h3, -⟩ := step h.1
  have e := cut_ramp hn h0 h1 h2 h3
  have hl := h.2 _ (h.1.insert h1 h2 hz)
  rw [loss_insert] at hl
  by_contra hc
  have := mul_pos (div_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 (h1.trans h2)))
    (not_le.1 hc)
  linarith

/-! ## Empty bins come first -/

/-- The bin on the left of a knot with a positive count is occupied. -/
theorem occupied (hn : 0 < n) (u : List Knot) : ∀ (a b : Knot) (v : List Knot),
    IsOptimal ramp X (u ++ a :: b :: v) → 0 < b.2 → a.2 < b.2 := by
  induction u using List.reverseRecOn with
  | nil =>
    intro a b v h hb
    have := h.1.first
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
    rw [this]; exact hb
  | append_singleton u c ih =>
    intro a b v h hb
    have h' : IsOptimal ramp X (u ++ c :: a :: b :: v) := by simpa using h
    obtain ⟨-, h2, h3, h4⟩ := step h.1
    refine lt_of_le_of_ne h4 fun e => ?_
    have hc := ih c a _ h' (e ▸ hb)
    obtain ⟨h0, h1, -, -⟩ := step h'.1
    have H := height_pos hn h1 hc
    have cut := cut_ramp hn h0 h1 h2 h3
    rw [height_empty e, zero_sub] at cut
    have hl := h'.2 _ h'.1.remove
    rw [loss_insert] at hl
    have : 0 < (a.1 - c.1) * (b.1 - a.1) / (b.1 - c.1) := div_pos
      (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 (h1.trans h2))
    have := mul_pos this (mul_pos H (show 0 < 2 * (b.1 - c.1) + height n c a by linarith))
    nlinarith

/-! ## The last bin -/

/-- Of two bins with the right end `q` and the same `edge` there, the bin of a best histogram is not
lower than the other one. -/
theorem not_lower (hn : 0 < n) (h : IsOptimal ramp X (u ++ a :: q :: v))
    (h' : IsOptimal ramp X (u' ++ b :: q :: v')) (ha : a.2 < q.2)
    (he : edge ramp n a q q.1 = edge ramp n b q q.1) : height n b q ≤ height n a q := by
  by_contra! hl
  obtain ⟨a0, a1, a2, -⟩ := step h.1
  obtain ⟨b0, b1, -, -⟩ := step h'.1
  rw [edge_right a0 a1 a2, edge_right b0 b1 a2] at he
  have H0 := height_pos hn a1 ha
  set H := height n a q with eH
  set K := height n b q with eK
  have l2 : 0 < q.1 - b.1 := sub_pos.2 b1
  have hd : 0 < K - H := sub_pos.2 hl
  -- the higher bin is shorter, and the difference of the lengths is more than `K - H`
  have key : K - H < b.1 - a.1 := by
    have e : (K - H) * (K + H) = 2 * H * (b.1 - a.1) - 2 * (K - H) * (q.1 - b.1) := by
      linear_combination -he
    by_contra! hk
    have := mul_pos hd l2
    have := mul_le_mul_of_nonneg_left hk H0.le
    nlinarith
  have hab : a.1 < b.1 := by linarith
  have cut := no_cut hn h hab b1 (h'.1.count b (by simp))
  rw [← eK] at cut
  have e1 := height_mul hn a1
  have e2 := height_mul hn b1
  have e3 := height_mul hn hab
  rw [← eH] at e1
  rw [← eK] at e2
  set J := height n a b
  have l1 : 0 < b.1 - a.1 := sub_pos.2 hab
  -- the new height between `a` and `b`
  have e4 : (K - J) * (b.1 - a.1) = (K - H) * (q.1 - a.1) := by linear_combination e1 - e2 - e3
  have l3 : 0 < q.1 - a.1 := sub_pos.2 a1
  have p1 : 0 < K - J := pos_of_mul_pos_left (e4 ▸ mul_pos hd l3) l1.le
  have p2 : K - J < q.1 - a.1 := by
    by_contra! hk
    have := mul_le_mul_of_nonneg_right hk l1.le
    have := mul_lt_mul_of_pos_right key l3
    linarith
  exact absurd cut (not_le.2 (mul_pos p1 (by linarith)))

/-- **The same bin.** Two best histograms with a common knot `q` and the same `edge` on its left
have the same bin there. -/
theorem same_bin (hn : 0 < n) (h : IsOptimal ramp X (u ++ a :: q :: v))
    (h' : IsOptimal ramp X (u' ++ b :: q :: v')) (hq : 0 < q.2)
    (he : edge ramp n a q q.1 = edge ramp n b q q.1) : a = b := by
  have ha := occupied hn _ _ _ _ h hq
  have hb := occupied hn _ _ _ _ h' hq
  have e := le_antisymm (not_lower hn h' h hb he.symm) (not_lower hn h h' ha he)
  obtain ⟨a0, a1, a2, -⟩ := step h.1
  obtain ⟨b0, b1, -, -⟩ := step h'.1
  have H := height_pos hn a1 ha
  rw [edge_right a0 a1 a2, edge_right b0 b1 a2, ← e] at he
  have e1 : a.1 = b.1 := by
    have : 2 * height n a q * (a.1 - b.1) = 0 := by linear_combination -he
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have h1 := height_mul hn a1
  have h2 := height_mul hn b1
  rw [← e, ← e1, h1] at h2
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have e2 : (a.2 : ℝ) = b.2 := by field_simp at h2; linarith
  exact Prod.ext e1 (by exact_mod_cast e2)

/-! ## No forces -/

/-- Without forces, `edge - 4 (count / n)` is the same on all bins. -/
theorem carry (hn : 0 < n) (h : IsPartition X (u ++ p :: q :: v))
    (hs : Stationary ramp n (p :: q :: v)) {w t : List Knot} (e : p :: q :: v = w ++ a :: b :: t) :
    edge ramp n p q p.1 - 4 * ((p.2 : ℝ) / n) = edge ramp n a b b.1 - 4 * ((b.2 : ℝ) / n) := by
  have both {u : List Knot} {a b : Knot} {v : List Knot} (h : IsPartition X (u ++ a :: b :: v)) :
      edge ramp n a b a.1 - 4 * ((a.2 : ℝ) / n) = edge ramp n a b b.1 - 4 * ((b.2 : ℝ) / n) := by
    obtain ⟨a0, a1, a2, -⟩ := step h
    rw [edge_left a0 a1 a2, edge_right a0 a1 a2]
    linear_combination -4 * height_mul hn a1
  have := first_bin (R := fun x y => edge ramp n x.1 x.2 x.2.1 - 4 * ((x.2.2 : ℝ) / n) =
      edge ramp n y.1 y.2 y.2.1 - 4 * ((y.2.2 : ℝ) / n)) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) v p q (fun w a z b t e => ?_) w a b t e
  · exact (both h).trans this
  · have hf := hs _ _ _ _ _ e
    rw [e] at h
    have := both (u := u ++ w ++ [a]) (a := z) (b := b) (v := t) (by simpa using h)
    dsimp only
    rw [← this]
    unfold force at hf
    linarith

/-- The first bin cannot start later. -/
theorem start_edge (hn : 0 < n) (hX : ∀ i, 0 < X i) (h : IsOptimal ramp X ((0, 0) :: q :: v)) :
    0 ≤ edge ramp n (0, 0) q 0 := by
  obtain ⟨-, h1, h2, -⟩ := step (u := []) h.1
  have h1 : 0 < q.1 := h1
  rw [show edge ramp n (0, 0) q 0 = _ from edge_left (a := (0, 0)) le_rfl h1 h2]
  by_contra! hc
  set H := height n (0, 0) q with eH
  have hq0 : 0 ≤ H := height_nonneg hn h1 (Nat.zero_le _)
  have H0 : 0 < H := lt_of_le_of_ne hq0 fun e => by rw [← e] at hc; simp at hc
  have hl : H < 2 * q.1 := by
    have : H * (H - 2 * q.1) < 0 := by simp only [sub_zero] at hc; linarith
    linarith [neg_of_mul_neg_right this hq0]
  have lim : Tendsto (fun ε : ℝ => 2 * (q.1 - ε)) (𝓝 0) (𝓝 (2 * q.1)) := by
    have : Continuous fun ε : ℝ => 2 * (q.1 - ε) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ε, ⟨e1, e2, e3⟩, e4⟩ := ((((gt_mem_nhds h1).and ((eventually_all.2 fun i =>
    gt_mem_nhds (hX i)).and (lim.eventually (lt_mem_nhds hl)))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have e4 : 0 < ε := e4
  have hb : below X ε = 0 := by
    rw [below, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ => (e2 i).le.not_gt
  have cut := no_cut (u := []) (z := (ε, 0)) hn h e4 e1 ⟨hb.le, Nat.zero_le _⟩
  rw [height_empty (a := (0, 0)) (b := (ε, 0)) rfl, sub_zero] at cut
  have a1 := height_mul (n := n) (a := (0, 0)) hn h1
  have a2 := height_mul (n := n) (a := (ε, 0)) (b := q) hn e1
  rw [← eH] at a1
  set K := height n (ε, 0) q
  simp only [sub_zero, Nat.cast_zero, zero_div] at a1 a2 cut
  have l : 0 < q.1 - ε := sub_pos.2 e1
  have e5 : K * (q.1 - ε) = H * q.1 := a2.trans a1.symm
  have k0 : 0 < K := pos_of_mul_pos_left (e5 ▸ mul_pos H0 h1) l.le
  have k1 : K < 2 * q.1 := by
    by_contra! hk
    have := mul_le_mul_of_nonneg_right hk l.le
    have := mul_lt_mul_of_pos_right e3 h1
    nlinarith
  exact absurd cut (not_le.2 (mul_pos k0 (by linarith)))

/-- A relation between all neighbours of a list makes a chain. -/
theorem chain_of {R : Knot → Knot → Prop} : ∀ s : List Knot,
    (∀ u a b v, s = u ++ a :: b :: v → R a b) → s.IsChain R
  | [], _ => .nil
  | [_], _ => .singleton _
  | a :: b :: s, h => List.isChain_cons_cons.2
    ⟨h [] a b s rfl, chain_of _ fun u c d v e => h (a :: u) c d v (by rw [e]; rfl)⟩

/-- **The first bin is empty** if no inner knot has a force. -/
theorem first_empty (hn : 0 < n) (hX : ∀ i, 0 < X i) (h : IsOptimal ramp X ((0, 0) :: q :: v))
    (hs : Stationary ramp n ((0, 0) :: q :: v)) : q.2 = 0 := by
  by_contra hq
  have hq : 0 < q.2 := Nat.pos_of_ne_zero hq
  have hκ := start_edge hn hX h
  have hc : ((0, 0) :: q :: v).IsChain fun a b : Knot =>
      √((a.2 : ℝ) / n) - a.1 < √((b.2 : ℝ) / n) - b.1 := by
    refine chain_of _ fun u a b w e => ?_
    have h' := h
    rw [e] at h'
    -- all bins are occupied
    have hb : 0 < b.2 := by
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        rwa [← e.2.1]
      | cons c u =>
        simp only [List.cons_append, List.cons.injEq] at e
        have hp := (List.pairwise_cons.1 (Notch.pairwise h.1)).2
        have : b ∈ q :: v := by rw [e.2]; simp
        rcases List.mem_cons.1 this with rfl | this
        · exact hq
        · exact hq.trans_le ((List.pairwise_cons.1 hp).1 b this).2
    have hab := occupied hn _ _ _ _ h' hb
    obtain ⟨a0, a1, a2, -⟩ := step h'.1
    have ca := carry (u := []) hn h.1 hs e
    simp only [Nat.cast_zero, zero_div, mul_zero, sub_zero] at ca
    rw [ca, edge_right a0 a1 a2] at hκ
    have m := height_mul hn a1
    have H0 := height_pos hn a1 hab
    set H := height n a b
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have r0 : 0 ≤ (a.2 : ℝ) / n := by positivity
    have r1 : (a.2 : ℝ) / n < (b.2 : ℝ) / n := by gcongr
    set R := (b.2 : ℝ) / n
    set S := (a.2 : ℝ) / n
    have g1 := Real.sq_sqrt r0
    have g2 := Real.sq_sqrt (r0.trans r1.le)
    have g3 := Real.sqrt_lt_sqrt r0 r1
    have g4 := Real.sqrt_nonneg S
    set x := √S
    set y := √R
    have k1 : (x + y) ^ 2 < H ^ 2 := by
      have := mul_pos (sub_pos.2 g3) (sub_pos.2 g3)
      nlinarith
    have k2 : x + y < H := lt_of_pow_lt_pow_left₀ 2 H0.le k1
    have k3 : (b.1 - a.1) * (x + y) < (y - x) * (x + y) := by
      have := mul_lt_mul_of_pos_left k2 (sub_pos.2 a1)
      nlinarith
    have := lt_of_mul_lt_mul_right k3 (by linarith)
    linarith
  have : IsTrans Knot fun a b : Knot => √((a.2 : ℝ) / n) - a.1 < √((b.2 : ℝ) / n) - b.1 :=
    ⟨fun _ _ _ h h' => h.trans h'⟩
  have h1 : ((1, n) : Knot) ∈ q :: v := by
    have := h.1.last
    rw [List.getLast?_cons_cons] at this
    exact List.mem_of_getLast? this
  have := (List.pairwise_cons.1 (List.isChain_iff_pairwise.1 hc)).1 _ h1
  have n0 : (n : ℝ) ≠ 0 := by positivity
  simp [n0] at this

end LinearZero
