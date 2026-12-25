module

public import TameBins.RestSeg
public import TameBins.GapWindow

/-!
# Shared knots off an event with an exponentially small probability

`Tight f ε X`: the number of observations in each interval is `n` times its probability, up to `ε n`.
This holds off an event of probability `C exp (-c n)` (`tight_likely`). Then every best core has a
knot in a given interval of fixed length inside a curved piece (`knot_wide`). So each cut near a point
of a curved piece is a knot of all best cores (`cut_near`). In `GapWindow.lean` the same is proved with
a probability that tends to one only, for `CutOK` fails with a probability of the order `1/n`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Rest
open FreeCuts (Knot below upto loss binLoss)
open OracleCount (massErr)
open TameBins.Gap (err at' bin_err massErr_eq gain sq_div split_gap Cuts Common Calm cut_shared
  gain_pos exists_calm)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {s : List Knot} {p q : Knot}
  {a b u w m r ε x lo hi lo' hi' p₀ q₀ p₁ q₁ τ : ℝ}

/-- All errors of counts are at most `ε`. -/
def Tight (f : ℝ → ℝ) (ε : ℝ) (X : Fin n → ℝ) : Prop := ∀ l r, l ≤ r → |massErr f X l r| ≤ ε

theorem tight_likely (hf : Density f) (hε : 0 < ε) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ n : ℕ, 0 < n →
    (samples f n).real {X | ¬ Tight f ε X} ≤ C * Real.exp (-(c * n)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  refine ⟨2 * N, 2 * (ε / 4) ^ 2, by positivity, by positivity, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := hf.tail
  have := hf.prob_samples n
  have h1 := cdf_uniform hf n (N := N) (by exact_mod_cast hN0) (show 0 ≤ ε / 4 by positivity)
  have h2 : 1 / (N : ℝ) ≤ ε / 4 := by
    rw [div_lt_iff₀ hε] at hN
    rw [div_le_iff₀ hN0]; linarith
  rw [show -(2 * (ε / 4) ^ 2 * n) = -2 * n * (ε / 4) ^ 2 by ring]
  refine le_trans ?_ h1
  change _ ≤ (samples f n).real _
  refine measureReal_mono (fun X hX hgood => hX fun l r hlr => ?_) (measure_ne_top _ _)
  have h3 := massErr_below hf hn X hlr
  refine le_of_mul_le_mul_left ?_ hn'
  rw [← abs_of_pos hn', ← abs_mul, abs_of_pos hn', h3]
  refine (abs_sub _ _).trans ((add_le_add (hgood r) (hgood l)).trans ?_)
  have : (n : ℝ) * (1 / N + ε / 4) ≤ n * (ε / 2) := by gcongr; linarith
  linarith

/-- The errors between any two knots. -/
theorem Tight.err_le (h : Tight f ε X) (hf : Integrable f) (hX : Function.Injective X)
    (hp : below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) (hq : below X q.1 ≤ q.2 ∧ q.2 ≤ upto X q.1)
    (hpq : p.1 < q.1) : |err f n p q| ≤ ε := by
  obtain ⟨a, la, ha⟩ := Gap.shift hX hp (eventually_lt_nhds hpq)
  obtain ⟨b, lb, hb⟩ := Gap.shift hX hq (eventually_gt_nhds hpq)
  have l1 : Tendsto (fun k => err f n (a k, p.2) (b k, q.2)) atTop (𝓝 (err f n p q)) :=
    ((tendsto_mass hf p.1 q.1).comp (la.prodMk_nhds lb)).const_sub _
  refine le_of_tendsto l1.abs (.of_forall fun k => ?_)
  obtain ⟨-, a2, a3⟩ := ha k
  obtain ⟨b1, b2, -⟩ := hb k
  have h1 := h (a k) (b k) (a3.le.trans b1)
  rwa [massErr_eq hf X (a3.le.trans b1), at', at', a2, b2] at h1

theorem Tight.bin_le (h : Tight f ε X) (hf : Integrable f) (hX : Function.Injective X)
    (hp : below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) (hq : below X q.1 ≤ q.2 ∧ q.2 ≤ upto X q.1)
    (hr : 0 < r) (hpq : r ≤ q.1 - p.1) :
    binLoss f n p q ≤ ε ^ 2 / r - (∫ x in p.1..q.1, f x) ^ 2 / (q.1 - p.1) := by
  have h0 : p.1 < q.1 := by linarith
  have h1 := h.err_le hf hX hp hq h0
  rw [bin_err f n h0]
  have h2 : err f n p q ^ 2 ≤ ε ^ 2 := by rw [← sq_abs]; gcongr
  have : err f n p q ^ 2 / (q.1 - p.1) ≤ ε ^ 2 / r := by gcongr
  linarith

/-- **Each best core has a knot in a given interval.** -/
theorem knot_wide (h : Tight f ε X) (hf : Integrable f) (hX : Function.Injective X)
    (hI : Icc u w ⊆ D) (hr : 0 < r) (h1 : r ≤ m - u) (h2 : r ≤ w - m)
    (hε : 4 * (ε ^ 2 / r) < gain f u m w) (hs : Gap.IsBest f D X s) :
    ∃ p ∈ s, p.1 ∈ Icc (u - r) (w + r) := by
  by_contra! hno
  have hum : u < m := by linarith
  have hmw : m < w := by linarith
  have huw := hum.trans hmw
  obtain ⟨s₁, s₂, rfl, k1, k2⟩ := split_gap hs.1.chain (u := u - r) (w := w + r) (fun p hp => by
    have := hno p hp
    rw [mem_Icc, not_and_or, not_le, not_le] at this; exact this) (by linarith)
  refine absurd (hs.2 _ (hs.1.add hum hmw hI (fun p hp => (k1 p hp).trans (by linarith))
    fun p hp => lt_trans (by linarith) (k2 p hp))) (not_le.2 ?_)
  have ok (t : ℝ) : below X (at' X t).1 ≤ (at' X t).2 ∧ (at' X t).2 ≤ upto X (at' X t).1 :=
    ⟨le_rfl, FreeCuts.below_le_upto X _⟩
  have hI' (x y : ℝ) : IntervalIntegrable f volume x y := hf.intervalIntegrable
  have pos (x : ℝ) {y : ℝ} (hy : 0 < y) : 0 ≤ x ^ 2 / y := by positivity
  have e0 : loss f n (s₁ ++ at' X u :: at' X m :: at' X w :: s₂) =
      loss f n (s₁ ++ [at' X u]) + (binLoss f n (at' X u) (at' X m) +
        binLoss f n (at' X m) (at' X w)) + loss f n (at' X w :: s₂) := by
    rw [FreeCuts.loss_append]; simp only [loss]; ring
  have b1 := h.bin_le hf hX (ok u) (ok m) hr h1
  have b2 := h.bin_le hf hX (ok m) (ok w) hr h2
  have k3 := pos (∫ x in u..w, f x) (sub_pos.2 huw)
  have hκ : 0 ≤ ε ^ 2 / r := by positivity
  rw [e0]
  simp only [at'] at b1 b2 ⊢
  unfold gain at hε
  -- the bins at the ends
  have L (p : Knot) (hp : p ∈ s₁) := h.bin_le hf hX (hs.1.count p (by simp [hp])) (ok u) hr
    (show r ≤ u - p.1 by linarith [k1 p hp])
  have R (q : Knot) (hq : q ∈ s₂) := h.bin_le hf hX (ok w) (hs.1.count q (by simp [hq])) hr
    (show r ≤ q.1 - w by linarith [k2 q hq])
  simp only [at'] at L R
  rcases List.eq_nil_or_concat s₁ with rfl | ⟨t, p, rfl⟩ <;> cases s₂ with
  | nil => ?_
  | cons q r => ?_
  · exact absurd hs.1 (by simp [Gap.IsCore])
  · have r1 := R q (by simp)
    have r2 := pos (∫ x in w..q.1, f x) (show 0 < q.1 - w by linarith [k2 q (by simp)])
    simp only [List.nil_append, loss]
    linarith
  · have l1 := L p (by simp)
    have l2 := pos (∫ x in p.1..u, f x) (show 0 < u - p.1 by linarith [k1 p (by simp)])
    simp only [List.concat_eq_append, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append, FreeCuts.loss_append t p [(u, below X u)], loss]
    linarith
  · have p1 : p.1 < u := by linarith [k1 p (by simp)]
    have q1 : w < q.1 := by linarith [k2 q (by simp)]
    have l1 := L p (by simp)
    have r1 := R q (by simp)
    have b3 := bin_err f n (p := p) (q := q) (p1.trans (huw.trans q1))
    have b4 := pos (err f n p q) (sub_pos.2 (p1.trans (huw.trans q1)))
    have t1 := sq_div (∫ x in p.1..u, f x) (∫ x in u..w, f x) (sub_pos.2 p1) (sub_pos.2 huw)
    have t2 := sq_div (∫ x in p.1..w, f x) (∫ x in w..q.1, f x) (sub_pos.2 (p1.trans huw))
      (sub_pos.2 q1)
    rw [intervalIntegral.integral_add_adjacent_intervals (hI' _ _) (hI' _ _),
      show u - p.1 + (w - u) = w - p.1 by ring] at t1
    rw [intervalIntegral.integral_add_adjacent_intervals (hI' _ _) (hI' _ _),
      show w - p.1 + (q.1 - w) = q.1 - p.1 by ring] at t2
    simp only [List.concat_eq_append, List.append_assoc, List.cons_append,
      List.nil_append, FreeCuts.loss_append t p [(u, below X u)],
      FreeCuts.loss_append t p (q :: r), loss]
    linarith

theorem cuts_mono (h : Cuts f D X lo hi p₀ q₀ τ) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) (h3 : p₁ ≤ p₀)
    (h4 : q₀ ≤ q₁) : Cuts f D X lo' hi' p₁ q₁ τ :=
  ⟨⟨h3.trans_lt h.1.1, h.1.2.trans_le h4⟩, fun a b k1 k2 k3 k4 => h.2 a b (h1.trans k1) (k2.trans h3)
    (h4.trans k3) (k4.trans h2)⟩

/-- **A cut near a point of a curved piece is a knot of all best cores**, if the sample is tight. -/
theorem cut_near (hf : Density f) (hD : IsDomain f D) (h : Curved f a b) (hx : x ∈ Ioo a b)
    {U : Set ℝ} (hU : U ∈ 𝓝 x) : ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ Icc (x - δ) (x + δ) ⊆ U ∩ Ioo a b ∧
      ∀ (n : ℕ) (X : Fin n → ℝ), 0 < n → Function.Injective X → Common f D X → Tight f ε X →
        ∀ τ, Cuts f D X (x - δ) (x + δ) (x - δ / 4) (x + δ / 4) τ → ∀ s, Gap.IsBest f D X s →
          (τ, below X τ) ∈ s := by
  obtain ⟨c, hc, H⟩ := cut_shared
  obtain ⟨δ, hδ, hsub, hosc⟩ := exists_calm h hx hc hU
  have hin : ∀ y ∈ Icc (x - δ) (x + δ), y ∈ Ioo a b := fun y hy => (hsub hy).2
  have hlo := hin _ (left_mem_Icc.2 (by linarith : x - δ ≤ x + δ))
  have hhi := hin _ (right_mem_Icc.2 (by linarith : x - δ ≤ x + δ))
  have hDsub : Icc (x - δ) (x + δ) ⊆ D := fun y hy => hD.mem (h.pos y (hin y hy)).ne'
  -- knots in [x-δ,x-δ/2] and in [x+δ/2-δ/8,x+7δ/8]
  set r := δ / 16 with hr
  have hr0 : 0 < r := by positivity
  have g1 := gain_pos hf h (show a < x - 15 * r by linarith [hlo.1])
    (show x - 15 * r < x - 9 * r by linarith) (by linarith [hhi.2])
  have g2 := gain_pos hf h (show a < x + 9 * r by linarith [hlo.1])
    (show x + 9 * r < x + 15 * r - r by linarith) (by linarith [hhi.2])
  set P := ∫ y in (x - δ / 4)..(x + δ / 4), f y with hP
  have hP0 : 0 < P := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
      (fun y hy => h.pos y (hin y ⟨by linarith [hy.1], by linarith [hy.2]⟩)) (by linarith)
  set G := min (gain f (x - 15 * r) ((x - 15 * r + (x - 9 * r)) / 2) (x - 9 * r))
    (gain f (x + 9 * r) ((x + 9 * r + (x + 15 * r - r)) / 2) (x + 15 * r - r)) with hG
  have hG0 : 0 < G := lt_min g1 g2
  have hGr : 0 < √(G * r) / 4 := by positivity
  have hε2 : ∀ ε, 0 < ε → ε ≤ √(G * r) / 4 → 4 * (ε ^ 2 / r) < G := fun ε h0 h1 => by
    have h2 : ε ^ 2 ≤ G * r / 16 := by
      calc ε ^ 2 ≤ (√(G * r) / 4) ^ 2 := by gcongr
        _ = G * r / 16 := by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    have h3 : ε ^ 2 / r ≤ G / 16 := by rw [div_le_iff₀ hr0]; linarith
    linarith
  have hε := hε2 (min (√(G * r) / 4) (P / 4)) (by positivity) (min_le_left _ _)
  have hεP : min (√(G * r) / 4) (P / 4) ≤ P / 4 := min_le_right _ _
  set ε := min (√(G * r) / 4) (P / 4)
  refine ⟨δ, ε, hδ, by positivity, hsub, fun n X hn hX hC hT τ hcut s hs => ?_⟩
  obtain ⟨p, hp, p1⟩ := knot_wide hT hf.integrable hX
    ((Icc_subset_Icc (by linarith) (by linarith)).trans hDsub) hr0 (by linarith) (by linarith)
    (hε.trans_le (min_le_left _ _)) hs
  obtain ⟨q, hq, q1⟩ := knot_wide hT hf.integrable hX
    ((Icc_subset_Icc (by linarith) (by linarith)).trans hDsub) hr0 (by linarith) (by linarith)
    (hε.trans_le (min_le_right _ _)) hs
  refine H f D n X a b _ _ _ _ τ hf hD.closed hn hX hC h hlo.1 hhi.2 hDsub ⟨hosc, ?_⟩ hcut s hs
    ⟨p, hp, by linarith [p1.1], by linarith [p1.2]⟩ ⟨q, hq, by linarith [q1.1], by linarith [q1.2]⟩
  intro p q r1 r2 r3 r4 r5 r6
  have k := (abs_le.1 (hT.err_le hf.integrable hX r5 r6 (by linarith))).1
  have hI (x y : ℝ) : IntervalIntegrable f volume x y := hf.integrable.intervalIntegrable
  have i1 := intervalIntegral.integral_add_adjacent_intervals (hI p.1 (x - δ / 4))
    (hI (x - δ / 4) (x + δ / 4))
  have i2 := intervalIntegral.integral_add_adjacent_intervals (hI p.1 (x + δ / 4))
    (hI (x + δ / 4) q.1)
  have i3 := hf.mass_nonneg r2.le
  have i4 := hf.mass_nonneg r3.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have c4 : 3 / 4 * ∫ x in p.1..q.1, f x ≤ ((q.2 : ℝ) - p.2) / n := by
    unfold err at k; linarith
  rw [le_div_iff₀ hn'] at c4
  linarith

end TameBins.Rest
