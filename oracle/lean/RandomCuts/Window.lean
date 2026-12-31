import RandomCuts.Counts

/-! # The loss on a window

The loss of a sample on the bins inside a window [l,l+w] is squared bias plus noise. Seen at the scale
of the window, the bias tends to a cube of the length, and only the counts at finitely many places
matter for finitely many rounds of splitting. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
open SharpRisk BrownianRange

variable {f g : ℝ → ℝ} {x L b c α β : ℝ} {n M : ℕ} {l w : ℕ → ℝ} {S : Finset ℝ} {K K' : ℝ → ℝ → ℝ}

/-- n times the loss on the bin from l+ws to l+wt. -/
def winCost (f : ℝ → ℝ) (X : Fin n → ℝ) (l w s t : ℝ) : ℝ := n * binLossOf f X (l+w*s) (l+w*t)

theorem dev_zero (f : ℝ → ℝ) (X : Fin n → ℝ) (l w : ℝ) : dev f X l w 0 = 0 := by
  simp [dev, massErr, sampleMass_eq X le_rfl]

theorem winCost_eq (hf : Continuous f) (X : Fin n → ℝ) {l w s t : ℝ} (hw : 0 < w) (hs : 0 ≤ s) (hst : s < t) :
    winCost f X l w s t = n * bias f (l+w*s) (l+w*t) + (dev f X l w t - dev f X l w s)^2/(t-s) := by
  have h1 : l+w*s < l+w*t := by have := mul_lt_mul_of_pos_left hst hw; linarith
  have h0 : l ≤ l+w*s := le_add_of_nonneg_right (mul_nonneg hw.le hs)
  have h2 := massErr_add f X h0 h1.le
  have hp := sub_pos.mpr hst
  rw [winCost, binLossOf_bias hf X h1, dev, dev, ← mul_sub, ← mul_sub, ← h2, add_sub_cancel_left, mul_add]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), show l+w*t-(l+w*s) = w*(t-s) by ring]
  field_simp

theorem merge_sq (u v : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (u+v)^2/(a+b) ≤ u^2/a + v^2/b := by
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (add_pos ha hb) (mul_pos ha hb)]
  nlinarith [sq_nonneg (u*b - v*a), mul_pos ha hb]

theorem noise_merge (h : ℝ → ℝ) {s u t : ℝ} (h1 : s < u) (h2 : u < t) :
    (h t - h s)^2/(t-s) ≤ (h u - h s)^2/(u-s) + (h t - h u)^2/(t-u) := by
  have := merge_sq (h u - h s) (h t - h u) (sub_pos.mpr h1) (sub_pos.mpr h2)
  rwa [show h u - h s + (h t - h u) = h t - h s by ring, show u - s + (t-u) = t-s by ring] at this

theorem mix_parts (hα : 0 ≤ α) (hβ : 0 ≤ β) (W : ℝ → ℝ) :
    Parts (mix α β W) (fun s t => α*(t-s)^3/12) (fun s t => β*(W t - W s)^2/(t-s)) fun s => α*s where
  eq s t _ _ _ := rfl
  bias0 s t _ h _ := by have := sub_pos.mpr h; positivity
  bias s t _ h _ := by
    have := sub_pos.mpr h
    have h2 : 0 ≤ α*(t-s)^3 := by positivity
    nlinarith
  noise0 s t _ h _ := by have := sub_pos.mpr h; positivity
  noise s u t _ h1 h2 _ := by
    have := mul_le_mul_of_nonneg_left (noise_merge W h1 h2) hβ
    simp only [mul_div_assoc]; linarith

theorem win_parts (hD : Dens f g) (X : Fin n → ℝ) {l w : ℝ} (hw : 0 < w) :
    Parts (winCost f X l w) (fun s t => n * bias f (l+w*s) (l+w*t))
      (fun s t => (dev f X l w t - dev f X l w s)^2/(t-s)) fun s => n*w^2 * ∫ u in (0:ℝ)..(l+w*s), g u^2 where
  eq s t hs h _ := winCost_eq hD.cont X hw hs h
  bias0 s t _ h _ := by
    have : l+w*s < l+w*t := by have := mul_lt_mul_of_pos_left h hw; linarith
    exact mul_nonneg n.cast_nonneg (intervalIntegral.integral_nonneg_of_forall this.le fun _ => sq_nonneg _)
  bias s t _ h _ := by
    have h1 : l+w*s < l+w*t := by have := mul_lt_mul_of_pos_left h hw; linarith
    have h2 := mul_le_mul_of_nonneg_left (bias_le_energy hD h1.le) (Nat.cast_nonneg (α := ℝ) n)
    refine h2.trans_eq ?_
    rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hD.sq _ _) (hD.sq _ _)]
    ring
  noise0 s t _ h _ := by have := sub_pos.mpr h; positivity
  noise s u t _ h1 h2 _ := noise_merge _ h1 h2

/-! ### The places that d rounds can reach -/

/-- All ends of bins that candidates could make in d rounds. -/
def spots : ℕ → Tree (Fin M → ℝ) → ℝ → ℝ → Finset ℝ
  | 0, _, a, c => {a, c}
  | d+1, V, a, c => {a, c} ∪ Finset.univ.biUnion fun i =>
      spots d (below false V) a (place a c (V [] i)) ∪ spots d (below true V) (place a c (V [] i)) c

theorem spots_ends (d : ℕ) (V : Tree (Fin M → ℝ)) (a c : ℝ) : a ∈ spots d V a c ∧ c ∈ spots d V a c := by
  cases d <;> simp [spots]

theorem spots_mem (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c s}, Inside V → 0 ≤ a → a < c → c ≤ 1 →
    s ∈ spots d V a c → s ∈ Icc (0:ℝ) 1 := by
  have ends {a c s : ℝ} (ha : 0 ≤ a) (h : a < c) (hc : c ≤ 1) (hs : s ∈ ({a, c} : Finset ℝ)) : s ∈ Icc (0:ℝ) 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    exacts [⟨ha, h.le.trans hc⟩, ⟨ha.trans h.le, hc⟩]
  induction d with
  | zero => intro V a c s _ ha h hc hs; exact ends ha h hc hs
  | succ d ih =>
    intro V a c s hV ha h hc hs
    rw [spots, Finset.mem_union] at hs
    rcases hs with hs | hs
    · exact ends ha h hc hs
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨h1, h2, h3, h4⟩ := inner_mem ha h hc (hV [] i)
      rcases Finset.mem_union.mp hi with hi | hi
      exacts [ih (hV.below _) ha h1 h4 hi, ih (hV.below _) h3 h2 hc hi]

theorem spots_sub (d : ℕ) (V : Tree (Fin M → ℝ)) (a c : ℝ) (i : Fin M) :
    spots d (below false V) a (place a c (V [] i)) ⊆ spots (d+1) V a c ∧
      spots d (below true V) (place a c (V [] i)) c ⊆ spots (d+1) V a c := by
  have h : spots d (below false V) a (place a c (V [] i)) ∪ spots d (below true V) (place a c (V [] i)) c ⊆
      spots (d+1) V a c := fun s hs => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs⟩)
  exact ⟨Finset.subset_union_left.trans h, Finset.subset_union_right.trans h⟩

/-- Only the costs between spots matter. -/
theorem spots_congr (d : ℕ) : ∀ {V : Tree (Fin M → ℝ)} {a c}, Inside V → a < c →
    (∀ s ∈ spots d V a c, ∀ t ∈ spots d V a c, s < t → K s t = K' s t) →
    grow K d V a c = grow K' d V a c ∧ (NoTie K d V a c ↔ NoTie K' d V a c) := by
  induction d with
  | zero =>
    intro V a c _ h hK
    have e := spots_ends 0 V a c
    exact ⟨hK a e.1 c e.2 h, Iff.rfl⟩
  | succ d ih =>
    intro V a c hV h hK
    have e := spots_ends (d+1) V a c
    have h0 := hK a e.1 c e.2 h
    have hp (i) := place_mem h (hV [] i)
    have hs (i) := spots_sub d V a c i
    have ha (i) : K a (place a c (V [] i)) + K (place a c (V [] i)) c =
        K' a (place a c (V [] i)) + K' (place a c (V [] i)) c := by
      have m := (hs i).1 (spots_ends d (below false V) a (place a c (V [] i))).2
      rw [hK _ e.1 _ m (hp i).1, hK _ m _ e.2 (hp i).2]
    have i1 (i) := ih (hV.below false) (hp i).1 fun s h1 t h2 => hK s ((hs i).1 h1) t ((hs i).1 h2)
    have i2 (i) := ih (hV.below true) (hp i).2 fun s h1 t h2 => hK s ((hs i).2 h1) t ((hs i).2 h2)
    constructor
    · have hB : BestCut K a c (V []) = BestCut K' a c (V []) := by
        funext i; simp only [BestCut, ha, h0]
      rw [grow, grow, hB, h0]
      simp only [fun i => (i1 i).1, fun i => (i2 i).1]
    · simp only [NoTie, ha, h0, fun i => (i1 i).2, fun i => (i2 i).2]

/-! ### The bias of a small window -/

theorem Zoom.bias_limit (h : Zoom l w x L) (hf : Continuous f) (hd : HasDerivAt f b x) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    Tendsto (fun n : ℕ => (n:ℝ) * bias f (l n + w n*s) (l n + w n*t)) atTop (𝓝 (L*b^2*(t-s)^3/12)) := by
  have hmain : Tendsto (fun n : ℕ => b^2*(t-s)^3/12*(n*w n^3)) atTop (𝓝 (L*b^2*(t-s)^3/12)) := by
    have := h.cube.const_mul (b^2*(t-s)^3/12)
    rwa [show b^2*(t-s)^3/12*L = L*b^2*(t-s)^3/12 by ring] at this
  have hL : 0 ≤ L := ge_of_tendsto' h.cube fun n => by have := h.pos n; positivity
  have hdiff : Tendsto (fun n : ℕ => (n:ℝ) * bias f (l n + w n*s) (l n + w n*t) -
      b^2*(t-s)^3/12*(n*w n^3)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ϑ, h0, h1, h2⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ 1 ∧ (L+1)*((4*|b|+4)*ϑ) < ε := by
      have hA : 0 < (L+1)*(4*|b|+4) := by positivity
      refine ⟨min 1 (ε/(2*((L+1)*(4*|b|+4)))), by positivity, min_le_left _ _, ?_⟩
      have h3 := mul_le_mul_of_nonneg_left (min_le_right 1 (ε/(2*((L+1)*(4*|b|+4))))) hA.le
      have h4 : (L+1)*(4*|b|+4) * (ε/(2*((L+1)*(4*|b|+4)))) = ε/2 := by field_simp
      rw [h4] at h3
      linarith
    obtain ⟨d, hd0, hd1⟩ := Metric.eventually_nhds_iff.mp (hasDerivAt_iff_isLittleO.mp hd |>.def h0)
    filter_upwards [h.lim.eventually_lt_const hd0, h.cube.eventually_lt_const (lt_add_one L)] with n a1 a2
    have hw := h.pos n
    have hm := h.mem n
    have hz : l n + w n*s < l n + w n*t := by have := mul_lt_mul_of_pos_left hst hw; linarith
    have hs' : 0 ≤ w n*s := mul_nonneg hw.le hs
    have ht' : w n*t ≤ w n := mul_le_of_le_one_right hw.le ht
    have hnear : ∀ y ∈ Icc (l n + w n*s) (l n + w n*t), |f y - ((f x - b*x) + b*y)| ≤ ϑ * w n := by
      intro y hy
      have b1 : |y - x| ≤ w n := abs_le.mpr ⟨by linarith [hy.1, hm.2], by linarith [hy.2, hm.1]⟩
      have b2 := hd1 (y := y) (b1.trans_lt a1)
      simp only [Real.norm_eq_abs, smul_eq_mul] at b2
      have b3 : f y - ((f x - b*x) + b*y) = f y - f x - (y - x)*b := by ring
      rw [b3]
      exact b2.trans (mul_le_mul_of_nonneg_left b1 h0.le)
    have h5 := bias_near hf hz hnear
    have e : l n + w n*t - (l n + w n*s) = w n*(t-s) := by ring
    rw [e] at h5
    have hd2 : w n*(t-s) ≤ w n := mul_le_of_le_one_right hw.le (by linarith)
    have hd3 : 0 ≤ w n*(t-s) := mul_nonneg hw.le (sub_pos.mpr hst).le
    have h6 : (w n*(t-s)) * (2*|b| * (w n*(t-s))*(2*(ϑ*w n)) + (2*(ϑ*w n))^2) ≤ w n^3 * ((4*|b|+4)*ϑ) := by
      calc _ ≤ w n * (2*|b| * w n*(2*(ϑ*w n)) + (2*(ϑ*w n))^2) := by gcongr
        _ = w n^3 * ((4*|b|)*ϑ + 4*ϑ^2) := by ring
        _ ≤ _ := by
          have : ϑ^2 ≤ ϑ := by nlinarith
          have := pow_pos hw 3
          refine mul_le_mul_of_nonneg_left ?_ this.le
          linarith
    rw [Real.dist_eq, sub_zero]
    have e2 : (n:ℝ) * bias f (l n + w n*s) (l n + w n*t) - b^2*(t-s)^3/12*(n*w n^3) =
        n * (bias f (l n + w n*s) (l n + w n*t) - b^2*(w n*(t-s))^3/12) := by ring
    rw [e2, abs_mul, Nat.abs_cast]
    calc _ ≤ (n:ℝ) * (w n^3 * ((4*|b|+4)*ϑ)) := mul_le_mul_of_nonneg_left (h5.trans h6) n.cast_nonneg
      _ = (n*w n^3) * ((4*|b|+4)*ϑ) := by ring
      _ ≤ (L+1)*((4*|b|+4)*ϑ) := by gcongr
      _ < ε := h2
  have := hdiff.add hmain
  rw [zero_add] at this
  exact this.congr fun n => sub_add_cancel _ _

/-- The energy of f in the window. -/
theorem Zoom.energy (h : Zoom l w x L)
    (hq : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u^2) c x) :
    Tendsto (fun n : ℕ => n*w n^2 * (∫ u in (0:ℝ)..(l n+w n*1), g u^2) - n*w n^2 * ∫ u in (0:ℝ)..(l n+w n*0), g u^2)
      atTop (𝓝 (L*c)) := by
  have h1 := straddle hq (l := l) (r := fun n => l n + w n) (Eventually.of_forall h.mem)
    (by simpa using h.point (left_mem_Icc.mpr zero_le_one)) (by simpa using h.point (right_mem_Icc.mpr zero_le_one))
  refine (h.cube.mul h1).congr fun n => ?_
  have := (h.pos n).ne'
  rw [mul_one, mul_zero, add_zero, add_sub_cancel_left]
  field_simp

end OracleCount.RandomCuts
