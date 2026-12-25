module

public import OneFunction.Interface
public import Rigid.Agree
public import Rigid.Rigidity
public import Rigid.SharedInput

/-!
# Between two shared knots

Two best histograms are the same function between two shared knots, if `f` and `f'` vary little
there and there are enough observations (`histogram_eq`). For a place `x` take the last common knot
up to `x` and the first common knot after `x`. In between there is no common knot, so there is no
knot with a force, and `Rigid.curves_agree` applies.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OneFunction
open FreeCuts Rigid

variable {n : ℕ} {f f' f'' : ℝ → ℝ} {X : Fin n → ℝ} {p q P Q l r : Knot}
  {s s' u v w w₁ w₂ m : List Knot} {x : ℝ}

/-! ## The histogram in one bin -/

/-- The histogram at a place in the bin from `l` to `r`. -/
theorem histogram_bin (h : (u ++ l :: r :: v).IsChain fun p q => p.1 < q.1 ∧ p.2 ≤ q.2)
    (h1 : l.1 ≤ x) (h2 : x < r.1) : histogram n (u ++ l :: r :: v) x = height n l r := by
  induction u with
  | nil => simp [histogram, h1, h2]
  | cons a u ih =>
    have hr := (List.pairwise_cons.1 (Notch.chain_iff.1 h)).1
    have ih := ih (List.isChain_cons.1 h).2
    cases u with
    | nil =>
      have := (hr l (by simp)).1
      simp only [List.nil_append, List.cons_append, histogram] at ih ⊢
      rw [ite_eq_right fun k => k.2.not_ge h1]
      exact ih
    | cons b u =>
      have h3 : b.1 ≤ x := by
        have := (List.pairwise_append.1 (Notch.chain_iff.1 (List.isChain_cons.1 h).2)).2.2
          b (by simp) l (by simp)
        exact this.1.le.trans h1
      simp only [List.cons_append, histogram] at ih ⊢
      rw [ite_eq_right fun k => k.2.not_ge h3]
      exact ih

/-- Outside of [0,1) a histogram is 0. -/
theorem histogram_outside : ∀ (s : List Knot), (∀ z ∈ s, z.1 ∈ Icc (0 : ℝ) 1) →
    x ∉ Ico (0 : ℝ) 1 → histogram n s x = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p :: q :: s, h, hx => by
    rw [histogram, ite_eq_right fun k =>
      hx ⟨(h p (by simp)).1.trans k.1, k.2.trans_le (h q (by simp)).2⟩]
    exact histogram_outside (q :: s) (fun z hz => h z (by simp [List.mem_cons.1 hz])) hx

/-- Two lists with the same curve of counts have the same heights. -/
theorem height_eq (o₁ : Ord q p w₁) (o₂ : Ord q p w₂)
    (h : ∀ t ∈ Icc p.1 q.1, cum n q p w₁ t = cum n q p w₂ t) {l' r' : Knot} {v' : List Knot}
    (hb : Bin q p w₁ l r v) (hb' : Bin q p w₂ l' r' v') (h1 : l.1 ≤ x) (h2 : x < r.1)
    (h1' : l'.1 ≤ x) (h2' : x < r'.1) : height n l r = height n l' r' := by
  obtain ⟨y, y1, y2⟩ := exists_between (lt_min h2 h2')
  have y3 := y2.le.trans (min_le_left _ _)
  have y4 := y2.le.trans (min_le_right _ _)
  have m1 := hb.mem o₁
  have a := h x ⟨m1.1.trans h1, h2.le.trans m1.2⟩
  have b := h y ⟨(m1.1.trans h1).trans y1.le, y3.trans m1.2⟩
  rw [cum_bin o₁ hb h1 h2.le, cum_bin o₂ hb' h1' h2'.le] at a
  rw [cum_bin o₁ hb (h1.trans y1.le) y3, cum_bin o₂ hb' (h1'.trans y1.le) y4] at b
  have : (height n l r - height n l' r') * (y - x) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_pos.2 y1).ne')

/-! ## High bins -/

/-- `f` is positive and varies little from `a` to `b`, together with its derivative: `K` is a lower
bound for `f`. -/
structure Calm (f f' f'' : ℝ → ℝ) (K a b : ℝ) : Prop where
  pos : 0 < K
  low : ∀ x ∈ Icc a b, K ≤ f x
  small : ∫ x in a..b, (|f' x| + |f'' x|) ≤ 1 / 1000 * K

/-- **All bins are high** between two knots of a best histogram, if `f` varies little there and
there are enough observations. -/
theorem highBins_calm {K : ℝ} (hf : Smooth2 f f' f'') (hn : 0 < n)
    (h : IsOptimal f X (u ++ P :: (m ++ Q :: v))) (hC : Calm f f' f'' K P.1 Q.1)
    (hc : 3 / 4 * (n * ∫ x in P.1..Q.1, f x) ≤ (Q.2 : ℝ) - P.2) :
    HighBins n (K / 2) (P :: (m ++ [Q])) := by
  have hb := isBest_part h
  have ho := hb.1.ord
  have hPQ := ho.lt
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have K0 := hC.pos
  have sub : Icc P.1 Q.1 ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (h.1.mem_Icc P (by simp)).1 (h.1.mem_Icc Q (by simp)).2
  have c0 : ContinuousOn f (Icc 0 1) := fun x hx => (hf.one x hx).continuousWithinAt
  have ii {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) : IntervalIntegrable g volume P.1 Q.1 :=
    (hg.mono (by rw [uIcc_of_le hPQ.le]; exact sub)).intervalIntegrable
  -- the heights vary little
  have d1 : ∀ x ∈ Ioo P.1 Q.1, HasDerivAt f (f' x) x := fun x hx =>
    ((hf.one x (sub (Ioo_subset_Icc_self hx))).mono sub).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hv := hb.var_le hn (c0.mono sub) d1 (hf.cont_deriv.mono sub)
  have hI : ∫ x in P.1..Q.1, |f' x| ≤ ∫ x in P.1..Q.1, (|f' x| + |f'' x|) :=
    intervalIntegral.integral_mono_on hPQ.le (ii hf.cont_deriv.abs)
      (ii (hf.cont_deriv.abs.add hf.cont.abs)) fun x _ => le_add_of_nonneg_right (abs_nonneg _)
  have near : ∀ u' a b v', P :: (m ++ [Q]) = u' ++ a :: b :: v' →
      |height n a b - hgt n Q P m P.1| ≤ K / 250 := fun u' a b v' e => by
    have hB : Bin Q P m a b v' := ⟨u', e⟩
    have e1 : hgt n Q P m a.1 = height n a b := hB.eq ho le_rfl (.inl (ho _ _ _ hB))
    have := hgt_near n ho (hB.mem ho).1
    rw [e1] at this
    linarith [hC.small]
  -- the mean height
  have h1 := count_le (C := hgt n Q P m P.1 + K / 250) hn m P hb.1.chain fun u' a b v' e => by
    linarith [(abs_le.1 (near u' a b v' e)).2]
  have h2 := intervalIntegral.integral_mono_on hPQ.le intervalIntegrable_const (ii c0) hC.low
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have h0 := sub_pos.2 hPQ
  have h3 : (3 / 4 * K) * (n * (Q.1 - P.1)) ≤ (hgt n Q P m P.1 + K / 250) * (n * (Q.1 - P.1)) := by
    have := mul_le_mul_of_nonneg_left h2 n0.le
    linarith
  have h4 := le_of_mul_le_mul_right h3 (by positivity)
  intro u' a b v' e
  linarith [(abs_le.1 (near u' a b v' e)).1]

/-! ## The theorem of this file -/

/-- The integral in `Rigid.curves_agree` is small. -/
theorem Calm.bound {K : ℝ} (hf : Smooth2 f f' f'') (hC : Calm f f' f'' K P.1 Q.1) (h0 : 0 ≤ P.1)
    (h1 : Q.1 ≤ 1) (hp : P.1 ≤ p.1) (hpq : p.1 < q.1) (hq : q.1 ≤ Q.1) :
    ∫ x in p.1..q.1, (|f' x| + abs (∫ t in p.1..x, |f'' t|)) ≤ 1 / 1000 * K := by
  have sub : Icc p.1 q.1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (h0.trans hp) (hq.trans h1)
  have ii {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
      (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable g volume a b :=
    (hg.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have mp : p.1 ∈ Icc (0 : ℝ) 1 := sub ⟨le_rfl, hpq.le⟩
  have mq : q.1 ∈ Icc (0 : ℝ) 1 := sub ⟨hpq.le, le_rfl⟩
  have c2 := hf.cont.abs
  have c1 := hf.cont_deriv.abs
  set I := ∫ t in p.1..q.1, |f'' t| with hI
  have I0 : 0 ≤ I := intervalIntegral.integral_nonneg hpq.le fun _ _ => abs_nonneg _
  have a1 : ∫ x in p.1..q.1, (|f' x| + abs (∫ t in p.1..x, |f'' t|)) ≤
      ∫ x in p.1..q.1, (|f' x| + I) := by
    refine intervalIntegral.integral_mono_on hpq.le ((ii c1 mp mq).add
      (ContinuousOn.intervalIntegrable (ContinuousOn.abs ?_)))
      ((ii c1 mp mq).add intervalIntegrable_const) fun x hx => ?_
    · exact intervalIntegral.continuousOn_primitive_interval' (μ := volume) (ii c2 mp mq)
        left_mem_uIcc
    · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hx.1 fun _ _ => abs_nonneg _)]
      gcongr
      exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (.of_forall fun _ => abs_nonneg _) (ii c2 mp mq)
  rw [intervalIntegral.integral_add (ii c1 mp mq) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at a1
  have a2 : (q.1 - p.1) * I ≤ 1 * I := by
    gcongr; linarith [mp.1, mq.2]
  have a3 : ∫ x in p.1..q.1, (|f' x| + |f'' x|) ≤ ∫ x in P.1..Q.1, (|f' x| + |f'' x|) :=
    intervalIntegral.integral_mono_interval hp hpq.le hq
      (.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (ii (c1.add c2) ⟨h0, (hp.trans hpq.le).trans (hq.trans h1)⟩
        ⟨(h0.trans hp).trans (hpq.le.trans hq), h1⟩)
  rw [intervalIntegral.integral_add (ii c1 mp mq) (ii c2 mp mq)] at a3
  linarith [hC.small]

/-- The common knots next to `x`: the last one up to `x`, and the first one after `x`. -/
theorem exists_nearest (hP : P ∈ s ∧ P ∈ s') (hQ : Q ∈ s ∧ Q ∈ s') (h1 : P.1 ≤ x) (h2 : x < Q.1) :
    ∃ p q, (p ∈ s ∧ p ∈ s') ∧ (q ∈ s ∧ q ∈ s') ∧ P.1 ≤ p.1 ∧ p.1 ≤ x ∧ x < q.1 ∧ q.1 ≤ Q.1 ∧
      ∀ z ∈ s, z ∈ s' → p.1 < z.1 → q.1 ≤ z.1 := by
  classical
  obtain ⟨p, hp, hp'⟩ := (s.toFinset.filter fun z => z ∈ s' ∧ z.1 ≤ x).exists_max_image Prod.fst
    ⟨P, by simp [hP, h1]⟩
  obtain ⟨q, hq, hq'⟩ := (s.toFinset.filter fun z => z ∈ s' ∧ x < z.1).exists_min_image Prod.fst
    ⟨Q, by simp [hQ, h2]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hp hp' hq hq'
  refine ⟨p, q, ⟨hp.1, hp.2.1⟩, ⟨hq.1, hq.2.1⟩, hp' P ⟨hP.1, hP.2, h1⟩, hp.2.2, hq.2.2,
    hq' Q ⟨hQ.1, hQ.2, h2⟩, fun z z1 z2 z3 => hq' z ⟨z1, z2, ?_⟩⟩
  by_contra! h
  exact (hp' z ⟨z1, z2, h⟩).not_gt z3

/-- A bin that starts between two knots `P` and `Q` of a best histogram ends there, and it is high,
if `f` varies little and there are enough observations. -/
theorem high_bin {K : ℝ} (hf : Smooth2 f f' f'') (hn : 0 < n)
    (h : IsOptimal f X (u ++ p :: q :: v)) (hP : P ∈ u ++ p :: q :: v) (hQ : Q ∈ u ++ p :: q :: v)
    (hC : Calm f f' f'' K P.1 Q.1)
    (hc : 3 / 4 * (n * ∫ x in P.1..Q.1, f x) ≤ (Q.2 : ℝ) - P.2) (h1 : P.1 ≤ p.1) (h2 : p.1 < Q.1) :
    K / 2 ≤ height n p q ∧ q.1 ≤ Q.1 := by
  have hw := List.pairwise_append.1 (Notch.pairwise h.1)
  have hw' := List.pairwise_cons.1 hw.2.1
  refine ⟨?_, ?_⟩
  · obtain ⟨u₀, m₀, v₀, e₀⟩ := Notch.exists_split h.1 hP hQ (h1.trans_lt h2)
    have hB := highBins_calm hf hn (e₀ ▸ h) hC hc
    -- the bin of the long part that contains the place of `p`
    obtain ⟨c, d, v₁, ⟨u₁, hu₁⟩, c1, c2⟩ := exists_bin_lt (isBest_part (e₀ ▸ h)).1.ord h1 h2
    have e : u ++ p :: q :: v = (u₀ ++ u₁) ++ c :: d :: (v₁ ++ v₀) := by
      have : u₀ ++ P :: (m₀ ++ Q :: v₀) = u₀ ++ (P :: (m₀ ++ [Q])) ++ v₀ := by simp
      rw [e₀, this, hu₁]; simp
    have k := histogram_bin (n := n) (x := p.1) (e ▸ h).1.chain c1 c2
    rw [← e, histogram_bin h.1.chain le_rfl (hw'.1 q (by simp)).1] at k
    rw [k]
    exact hB u₁ c d v₁ hu₁
  · simp only [List.mem_append, List.mem_cons] at hQ
    rcases hQ with hQ | rfl | rfl | hQ
    · exact absurd (hw.2.2 Q hQ p (by simp)).1 h2.le.not_gt
    · exact absurd h2 (lt_irrefl _)
    · exact le_rfl
    · exact ((List.pairwise_cons.1 hw'.2).1 Q hQ).1.le

/-- **One function between two shared knots.** -/
theorem histogram_eq {K : ℝ} (hf : Smooth2 f f' f'') (hn : 0 < n)
    (hA : ∀ s s', IsOptimal f X s → IsOptimal f X s' →
      ∀ u p z q v, s = u ++ p :: z :: q :: v → force f n p z q ≠ 0 → z ∈ s')
    (h : IsOptimal f X s) (h' : IsOptimal f X s') (hP : P ∈ s ∧ P ∈ s') (hQ : Q ∈ s ∧ Q ∈ s')
    (hC : Calm f f' f'' K P.1 Q.1)
    (hc : 3 / 4 * (n * ∫ x in P.1..Q.1, f x) ≤ (Q.2 : ℝ) - P.2) (h1 : P.1 ≤ x) (h2 : x < Q.1) :
    histogram n s x = histogram n s' x := by
  obtain ⟨p, q, hp, hq, a1, a2, a3, a4, hno⟩ := exists_nearest hP hQ h1 h2
  have hpq := a2.trans_lt a3
  -- the bins of a best histogram between `p` and `q` are high
  have high {s : List Knot} (h : IsOptimal f X s) (hP : P ∈ s) (hQ : Q ∈ s) {u m v : List Knot}
      (e : s = u ++ p :: (m ++ q :: v)) : HighBins n (K / 2) (p :: (m ++ [q])) := by
    intro u' a b v' e'
    have e1 : s = (u ++ u') ++ a :: b :: (v' ++ v) := by
      have : u ++ p :: (m ++ q :: v) = u ++ (p :: (m ++ [q])) ++ v := by simp
      rw [e, this, e']; simp
    have i1 := inside_part (e ▸ h).1 a (by rw [e']; simp)
    have i2 := inside_part (e ▸ h).1 b (by rw [e']; simp)
    exact (high_bin hf hn (e1 ▸ h) (e1 ▸ hP) (e1 ▸ hQ) hC hc (a1.trans i1.1)
      (((e1 ▸ h).1.bin.2.1.trans_le i2.2).trans_le a4)).1
  obtain ⟨u, m, v, e⟩ := Notch.exists_split h.1 hp.1 hq.1 hpq
  obtain ⟨u', m', v', e'⟩ := Notch.exists_split h'.1 hp.2 hq.2 hpq
  have b₁ := high h hP.1 hQ.1 e
  have b₂ := high h' hP.2 hQ.2 e'
  subst e; subst e'
  have none (z : Knot) (hz : z ∈ m) (hz' : z ∈ m') : False := by
    have := (Notch.places h.1).2.2.1 z hz
    exact (hno z (by simp [hz]) (by simp [hz']) this.1).not_gt this.2
  have st₁ : Stationary f n (p :: (m ++ [q])) := by
    by_contra hs
    obtain ⟨z, hz, hz'⟩ := exists_common h
      (fun u₁ a z b v₁ e k => hA _ _ h h' u₁ a z b v₁ e k) h'.1 hs
    exact none z hz hz'
  have st₂ : Stationary f n (p :: (m' ++ [q])) := by
    by_contra hs
    obtain ⟨z, hz, hz'⟩ := exists_common h'
      (fun u₁ a z b v₁ e k => hA _ _ h' h u₁ a z b v₁ e k) h.1 hs
    exact none z hz' hz
  have P0 := (h.1.mem_Icc P hP.1).1
  have Q1 := (h.1.mem_Icc Q hQ.1).2
  have sub : Icc p.1 q.1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (P0.trans a1) (a4.trans Q1)
  have B₁ := isBest_part h
  have B₂ := isBest_part h'
  have hD := (curves_agree hn hpq hC.pos (.inl rfl)
    (fun x hx => (hf.one x (sub hx)).mono sub) (fun x hx => (hf.two x (sub hx)).mono sub)
    (hf.cont.mono sub) (hC.bound hf P0 Q1 a1 hpq a4) (allowed_mono X) B₁ B₂ st₁ st₂ b₁ b₂).1
  obtain ⟨l, r, w, ⟨t, ht⟩, l1, l2⟩ := exists_bin_lt B₁.1.ord a2 a3
  obtain ⟨l', r', w', ⟨t', ht'⟩, l1', l2'⟩ := exists_bin_lt B₂.1.ord a2 a3
  have E (u m v : List Knot) : u ++ p :: (m ++ q :: v) = u ++ (p :: (m ++ [q])) ++ v := by simp
  have F (u t w v : List Knot) (l r : Knot) :
      u ++ (t ++ l :: r :: w) ++ v = (u ++ t) ++ l :: r :: (w ++ v) := by simp
  have g₁ := h.1.chain
  have g₂ := h'.1.chain
  rw [E, ht, F] at g₁ ⊢
  rw [E u' m' v', ht', F] at g₂ ⊢
  rw [histogram_bin g₁ l1 l2, histogram_bin g₂ l1' l2']
  exact height_eq B₁.1.ord B₂.1.ord hD ⟨t, ht⟩ ⟨t', ht'⟩ l1 l2 l1' l2'

end OneFunction
