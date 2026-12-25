module

public import FreeCuts.TiltAux

/-!
# A cut at a meeting

A bin with counts `p.2 < i < q.2` reaches the level `i` at one place `t`. A cut there is free. If
the means of `f` on both sides of `t` differ, a cut beside `t` is better than free.
-/

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
@[expose] public section
namespace FreeCuts

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {p q z : Knot} {s u v : List Knot} {i : ℕ}

/-- The place at which the bin from `p` to `q` reaches the level `i`. -/
def meet (p q : Knot) (i : ℕ) : ℝ :=
  p.1 + ((i : ℝ) - p.2) / ((q.2 : ℝ) - p.2) * (q.1 - p.1)

theorem meet_spec (hn : 0 < n) (hpq : p.1 < q.1) (h1 : p.2 < i) (h2 : i < q.2) :
    p.1 < meet p q i ∧ meet p q i < q.1 ∧
      height n p (meet p q i, i) = height n (meet p q i, i) q := by
  have a1 : (0 : ℝ) < (i : ℝ) - p.2 := sub_pos.2 (by exact_mod_cast h1)
  have a2 : (0 : ℝ) < (q.2 : ℝ) - i := sub_pos.2 (by exact_mod_cast h2)
  have a3 : (q.2 : ℝ) - p.2 = ((i : ℝ) - p.2) + (q.2 - i) := by ring
  have hh : 0 < q.1 - p.1 := sub_pos.2 hpq
  have n0 : (0 : ℝ) < n := by positivity
  have e1 : meet p q i - p.1 =
      ((i : ℝ) - p.2) / (((i : ℝ) - p.2) + (q.2 - i)) * (q.1 - p.1) := by
    rw [meet, a3]; ring
  have e2 : q.1 - meet p q i =
      ((q.2 : ℝ) - i) / (((i : ℝ) - p.2) + (q.2 - i)) * (q.1 - p.1) := by
    have : q.1 - meet p q i = (q.1 - p.1) - (meet p q i - p.1) := by ring
    rw [this, e1]; field_simp; ring
  refine ⟨sub_pos.1 (e1 ▸ by positivity), sub_pos.1 (e2 ▸ by positivity), ?_⟩
  unfold height
  simp only [e1, e2]
  field_simp

theorem meet_dev {δ : ℝ} (hn : 0 < n) (h1 : p.2 < i) (h2 : i < q.2)
    (hp : |dev n p| ≤ δ) (hq : |dev n q| ≤ δ) : |meet p q i - (i : ℝ) / n| ≤ δ := by
  have a1 : (0 : ℝ) < (i : ℝ) - p.2 := sub_pos.2 (by exact_mod_cast h1)
  have a2 : (0 : ℝ) < (q.2 : ℝ) - i := sub_pos.2 (by exact_mod_cast h2)
  have a3 : (0 : ℝ) < (q.2 : ℝ) - p.2 := by linarith
  have n0 : (0 : ℝ) < n := by positivity
  have e : meet p q i - (i : ℝ) / n = -((((q.2 : ℝ) - i) * dev n p +
      ((i : ℝ) - p.2) * dev n q) / ((q.2 : ℝ) - p.2)) := by
    unfold meet dev; field_simp; ring
  rw [e, abs_neg, abs_div, abs_of_pos a3, div_le_iff₀ a3]
  have := abs_le.1 hp
  have := abs_le.1 hq
  rw [abs_le]; constructor <;> nlinarith

/-- **A free cut.** An optimal histogram with a meeting that is no observation can be cut there. -/
theorem IsOptimal.cut_free (hn : 0 < n) (hf : IsDensity f)
    (h : IsOptimal f X (u ++ p :: q :: v)) (h1 : p.2 < i) (h2 : i < q.2)
    (hb : below X (meet p q i) ≤ i ∧ i ≤ upto X (meet p q i)) :
    IsOptimal f X (u ++ p :: (meet p q i, i) :: q :: v) ∧
      bins (u ++ p :: (meet p q i, i) :: q :: v) = bins (u ++ p :: q :: v) + 1 := by
  have hpq : p.1 < q.1 := by
    have hc := h.1.chain
    rw [List.isChain_append] at hc
    exact (List.isChain_cons_cons.1 hc.2.1).1.1
  obtain ⟨m1, m2, m3⟩ := meet_spec hn hpq h1 h2
  constructor
  · refine h.of_le (h.1.insert m1 m2 hb) ?_
    rw [loss_insert, free_cut hn m1 m2 hf.integrable.intervalIntegrable m3]; simp
  · have := bins_insert u v p (meet p q i, i) q
    simp only [h1, h2, h1.trans h2, ite_true] at this
    omega

/-- **Balance.** If the means of `f` differ on the two sides of a meeting that is no observation,
the histogram is not optimal. -/
theorem IsOptimal.balance (hn : 0 < n) (hf : IsDensity f)
    (h : IsOptimal f X (u ++ p :: q :: v)) (h1 : p.2 < i) (h2 : i < q.2)
    (hb : ∀ᶠ t in 𝓝 (meet p q i), below X t ≤ i ∧ i ≤ upto X t) :
    (∫ x in p.1..meet p q i, f x) / (meet p q i - p.1) =
      (∫ x in meet p q i..q.1, f x) / (q.1 - meet p q i) := by
  have hpq : p.1 < q.1 := by
    have hc := h.1.chain
    rw [List.isChain_append] at hc
    exact (List.isChain_cons_cons.1 hc.2.1).1.1
  obtain ⟨m1, m2, m3⟩ := meet_spec hn hpq h1 h2
  set t₀ := meet p q i
  have n0 : (0 : ℝ) < n := by positivity
  have c1 : (0 : ℝ) < (i : ℝ) - p.2 := sub_pos.2 (by exact_mod_cast h1)
  have c2 : (0 : ℝ) < (q.2 : ℝ) - i := sub_pos.2 (by exact_mod_cast h2)
  by_contra hne
  let D : ℝ → ℝ := fun t => height n p (t, i) - height n (t, i) q
  let M : ℝ → ℝ := fun t =>
    (∫ x in p.1..t, f x) / (t - p.1) - (∫ x in t..q.1, f x) / (q.1 - t)
  have D0 : D t₀ = 0 := sub_eq_zero.2 m3
  have M0 : M t₀ ≠ 0 := sub_ne_zero.2 hne
  have hI : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.integrable.intervalIntegrable
  have cI : Continuous fun t => ∫ x in p.1..t, f x := intervalIntegral.continuous_primitive hI _
  have cJ : Continuous fun t => ∫ x in t..q.1, f x := by
    have : (fun t => ∫ x in t..q.1, f x) = fun t => -∫ x in q.1..t, f x := by
      ext t; rw [intervalIntegral.integral_symm]
    rw [this]; exact (intervalIntegral.continuous_primitive hI _).neg
  have g1 : t₀ - p.1 ≠ 0 := (sub_pos.2 m1).ne'
  have g2 : q.1 - t₀ ≠ 0 := (sub_pos.2 m2).ne'
  have cM : ContinuousAt M t₀ := by
    have j1 : ContinuousAt (fun t => t - p.1) t₀ := by fun_prop
    have j2 : ContinuousAt (fun t => q.1 - t) t₀ := by fun_prop
    exact (cI.continuousAt.div j1 g1).sub (cJ.continuousAt.div j2 g2)
  have cD : ContinuousAt D t₀ := by
    have k1 : (n : ℝ) * (t₀ - p.1) ≠ 0 := mul_ne_zero n0.ne' g1
    have k2 : (n : ℝ) * (q.1 - t₀) ≠ 0 := mul_ne_zero n0.ne' g2
    have j1 : ContinuousAt (fun t => (n : ℝ) * (t - p.1)) t₀ := by fun_prop
    have j2 : ContinuousAt (fun t => (n : ℝ) * (q.1 - t)) t₀ := by fun_prop
    exact (continuousAt_const.div j1 k1).sub (continuousAt_const.div j2 k2)
  -- the difference of the heights falls with the place of the cut
  have hD : ∀ s t, p.1 < s → s < t → t < q.1 → D t < D s := by
    intro s t hs hst ht
    have b1 : 0 < s - p.1 := sub_pos.2 hs
    have b2 : 0 < q.1 - t := sub_pos.2 ht
    unfold D height
    have l1 : ((i : ℝ) - p.2) / (n * (t - p.1)) < ((i : ℝ) - p.2) / (n * (s - p.1)) :=
      div_lt_div_of_pos_left c1 (by positivity) (by gcongr)
    have l2 : ((q.2 : ℝ) - i) / (n * (q.1 - s)) < ((q.2 : ℝ) - i) / (n * (q.1 - t)) :=
      div_lt_div_of_pos_left c2 (by positivity) (by gcongr)
    simp only; linarith
  -- no cut near the meeting is better than none
  have key : ∀ t, p.1 < t → t < q.1 → (below X t ≤ i ∧ i ≤ upto X t) →
      D t * (2 * M t - D t) ≤ 0 := by
    intro t a1 a2 a3
    have e1 := h.2 _ (h.1.insert (z := (t, i)) a1 a2 a3)
    rw [loss_insert] at e1
    have e2 := split_identity (f := f) (p := p) (q := q) (z := (t, i)) hn a1 a2 (hI _ _)
    have e3 : (t - p.1) * (q.1 - t) / (q.1 - p.1) * (D t * (2 * M t - D t)) ≤ 0 := by
      have : binLoss f n p q - (binLoss f n p (t, i) + binLoss f n (t, i) q) ≤ 0 := by linarith
      rw [e2] at this; exact this
    have b1 : 0 < t - p.1 := sub_pos.2 a1
    have b2 : 0 < q.1 - t := sub_pos.2 a2
    have b3 : 0 < q.1 - p.1 := sub_pos.2 hpq
    by_contra hc
    have : 0 < (t - p.1) * (q.1 - t) / (q.1 - p.1) * (D t * (2 * M t - D t)) :=
      mul_pos (by positivity) (not_le.1 hc)
    linarith
  have cG : ContinuousAt (fun t => 2 * M t - D t) t₀ := (cM.const_mul 2).sub cD
  have near : ∀ᶠ t in 𝓝 t₀, p.1 < t ∧ t < q.1 ∧ (below X t ≤ i ∧ i ≤ upto X t) :=
    (lt_mem_nhds m1).and ((gt_mem_nhds m2).and hb)
  rcases lt_or_gt_of_ne M0 with hM | hM
  · have hG : ∀ᶠ t in 𝓝 t₀, 2 * M t - D t < 0 :=
      cG.eventually_lt_const (by simp only [D0]; linarith)
    obtain ⟨t, ⟨⟨a1, a2, a3⟩, a4⟩, a5⟩ :=
      (((near.and hG).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi t₀ ∈ 𝓝[>] t₀)).exists
    have := hD t₀ t m1 a5 a2
    rw [D0] at this
    have := key t a1 a2 a3
    nlinarith
  · have hG : ∀ᶠ t in 𝓝 t₀, 0 < 2 * M t - D t :=
      cG.eventually_const_lt (by simp only [D0]; linarith)
    obtain ⟨t, ⟨⟨a1, a2, a3⟩, a4⟩, a5⟩ :=
      (((near.and hG).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Iio t₀ ∈ 𝓝[<] t₀)).exists
    have := hD t t₀ a1 a5 m2
    rw [D0] at this
    have := key t a1 a2 a3
    nlinarith

/-- The mean of an increasing function grows from left to right. -/
theorem mean_lt {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hm : StrictMonoOn g (Icc 0 1)) {a t b : ℝ} (h0 : 0 ≤ a) (h1 : a < t) (h2 : t < b)
    (h3 : b ≤ 1) : (∫ x in a..t, g x) / (t - a) < (∫ x in t..b, g x) / (b - t) := by
  have b1 : 0 < t - a := sub_pos.2 h1
  have b2 : 0 < b - t := sub_pos.2 h2
  obtain ⟨c, c1, c2⟩ := exists_between h2
  have mono : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → g x ≤ g y :=
    fun x hx y hy h => hm.monotoneOn hx hy h
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have l1 : ∫ x in a..t, g x ≤ ∫ x in a..t, g t :=
    intervalIntegral.integral_mono_on h1.le (hg _ _) (by simp) fun x hx =>
      mono x ⟨by linarith [hx.1], by linarith [hx.2]⟩ t ht hx.2
  have l2 : ∫ x in t..c, g t ≤ ∫ x in t..c, g x :=
    intervalIntegral.integral_mono_on c1.le (by simp) (hg _ _) fun x hx =>
      mono t ht x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1
  have l3 : ∫ x in c..b, g c ≤ ∫ x in c..b, g x :=
    intervalIntegral.integral_mono_on c2.le (by simp) (hg _ _) fun x hx =>
      mono c hc x ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1
  have l4 := intervalIntegral.integral_add_adjacent_intervals (hg t c) (hg c b)
  have l5 : g t < g c := hm ht hc c1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at l1 l2 l3
  have m1 : (∫ x in a..t, g x) / (t - a) ≤ g t := by rw [div_le_iff₀ b1]; linarith
  have m2 : g t < (∫ x in t..b, g x) / (b - t) := by
    rw [lt_div_iff₀ b2]; nlinarith [mul_lt_mul_of_pos_left l5 (sub_pos.2 c2)]
  exact m1.trans_lt m2

theorem mean_ne (hf : IsDensity f)
    (hm : StrictMonoOn f (Icc 0 1) ∨ StrictAntiOn f (Icc 0 1)) {a t b : ℝ} (h0 : 0 ≤ a)
    (h1 : a < t) (h2 : t < b) (h3 : b ≤ 1) :
    (∫ x in a..t, f x) / (t - a) ≠ (∫ x in t..b, f x) / (b - t) := by
  have hI : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.integrable.intervalIntegrable
  rcases hm with hm | hm
  · exact (mean_lt hI hm h0 h1 h2 h3).ne
  · have := mean_lt (g := fun x => -f x) (fun a b => (hI a b).neg) hm.neg h0 h1 h2 h3
    simp only [intervalIntegral.integral_neg, neg_div] at this
    exact (neg_lt_neg_iff.1 this).ne'

end FreeCuts
