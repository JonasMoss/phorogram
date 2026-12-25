module

public import TameBins.GapAgree
public import Rigid.Rigidity

/-!
# Agreement on curved pieces

On a curved piece neither `f'` nor `f''` changes its sign. So the condition of `Rigidity` only says
that `f` varies little in comparison to its size (`variation`). With an absolute constant `c`: if two
best cores share the knots `p` and `q` in a curved piece, `f` varies by at most `c f` between them, and
there are at least 3/4 of the expected number of observations between them, then the two cores have
the same knots between `p` and `q` (`agree`). No bound for `f'` or `f''` is needed, and no relation to
the size of the sample.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss)
open Rigid (Stationary HighBins)

variable {n : ℕ} {X : Fin n → ℝ} {f f' f'' : ℝ → ℝ} {D : Set ℝ} {s s' : List Knot} {p q : Knot}
  {a b P Q : ℝ}

/-- The integral in `Rigidity`, if `f' ≥ 0` and `f''` has one sign. -/
theorem variation_mono (hPQ : P ≤ Q) (h1 : ∀ x ∈ Icc P Q, HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Icc P Q, HasDerivAt f' (f'' x) x) (hc : ContinuousOn f'' (Icc P Q))
    (h0 : ∀ x ∈ Icc P Q, 0 ≤ f' x)
    (hs : (∀ x ∈ Icc P Q, 0 ≤ f'' x) ∨ ∀ x ∈ Icc P Q, f'' x ≤ 0) :
    ∃ e, (e = P ∨ e = Q) ∧
      ∫ x in P..Q, (|f' x| + abs (∫ t in e..x, |f'' t|)) ≤ 2 * (f Q - f P) := by
  have c1 : ContinuousOn f' (Icc P Q) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have i1 : IntervalIntegrable f' volume P Q :=
    (uIcc_of_le hPQ ▸ c1).intervalIntegrable
  have ftc {x y : ℝ} (hx : x ∈ Icc P Q) (hy : y ∈ Icc P Q) : ∫ t in x..y, f'' t = f' y - f' x := by
    have hsub : uIcc x y ⊆ Icc P Q := ordConnected_Icc.uIcc_subset hx hy
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => h2 t (hsub ht))
      (hc.mono hsub).intervalIntegrable
  obtain ⟨e, he, heI, key⟩ : ∃ e, (e = P ∨ e = Q) ∧ e ∈ Icc P Q ∧
      ∀ x ∈ Icc P Q, abs (∫ t in e..x, |f'' t|) = f' x - f' e := by
    rcases hs with hs | hs
    · refine ⟨P, .inl rfl, ⟨le_rfl, hPQ⟩, fun x hx => ?_⟩
      have e1 : ∫ t in P..x, |f'' t| = ∫ t in P..x, f'' t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le hx.1] at ht; exact abs_of_nonneg (hs t ⟨ht.1, ht.2.trans hx.2⟩)
      rw [e1, abs_of_nonneg, ftc ⟨le_rfl, hPQ⟩ hx]
      exact intervalIntegral.integral_nonneg hx.1 fun t ht => hs t ⟨ht.1, ht.2.trans hx.2⟩
    · refine ⟨Q, .inr rfl, ⟨hPQ, le_rfl⟩, fun x hx => ?_⟩
      have e1 : ∫ t in Q..x, |f'' t| = ∫ t in Q..x, -f'' t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_ge hx.2] at ht; exact abs_of_nonpos (hs t ⟨hx.1.trans ht.1, ht.2⟩)
      rw [e1, intervalIntegral.integral_symm, abs_neg, abs_of_nonneg,
        intervalIntegral.integral_neg, ftc hx ⟨hPQ, le_rfl⟩, neg_sub]
      exact intervalIntegral.integral_nonneg hx.2 fun t ht =>
        neg_nonneg.2 (hs t ⟨hx.1.trans ht.1, ht.2⟩)
  refine ⟨e, he, ?_⟩
  have e2 : ∫ x in P..Q, (|f' x| + abs (∫ t in e..x, |f'' t|)) =
      ∫ x in P..Q, (f' x + (f' x - f' e)) := intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le hPQ] at hx
    simp only [key x hx, abs_of_nonneg (h0 x hx)]
  have e3 : ∫ x in P..Q, f' x = f Q - f P :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => h1 t (uIcc_of_le hPQ ▸ ht)) i1
  rw [e2, intervalIntegral.integral_add i1 (i1.sub intervalIntegrable_const),
    intervalIntegral.integral_sub i1 intervalIntegrable_const, e3,
    intervalIntegral.integral_const, smul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.2 hPQ) (h0 e heI)]

/-- The integral in `Rigidity` is at most twice the variation of `f`, if `f'` and `f''` do not change
their signs. -/
theorem variation (hPQ : P ≤ Q) (h1 : ∀ x ∈ Icc P Q, HasDerivAt f (f' x) x)
    (h2 : ∀ x ∈ Icc P Q, HasDerivAt f' (f'' x) x) (hc : ContinuousOn f'' (Icc P Q))
    (h0 : (∀ x ∈ Icc P Q, 0 ≤ f' x) ∨ ∀ x ∈ Icc P Q, f' x ≤ 0)
    (hs : (∀ x ∈ Icc P Q, 0 ≤ f'' x) ∨ ∀ x ∈ Icc P Q, f'' x ≤ 0) :
    ∃ e, (e = P ∨ e = Q) ∧
      ∫ x in P..Q, (|f' x| + abs (∫ t in e..x, |f'' t|)) ≤ 2 * |f Q - f P| := by
  rcases h0 with h0 | h0
  · obtain ⟨e, he, h⟩ := variation_mono hPQ h1 h2 hc h0 hs
    exact ⟨e, he, h.trans (by linarith [le_abs_self (f Q - f P)])⟩
  · obtain ⟨e, he, h⟩ := variation_mono (f := fun x => -f x) (f' := fun x => -f' x)
      (f'' := fun x => -f'' x) hPQ (fun x hx => (h1 x hx).neg) (fun x hx => (h2 x hx).neg) hc.neg
      (fun x hx => neg_nonneg.2 (h0 x hx))
      (hs.symm.imp (fun h x hx => neg_nonneg.2 (h x hx)) fun h x hx => neg_nonpos.2 (h x hx))
    simp only [abs_neg] at h
    exact ⟨e, he, h.trans (by linarith [neg_abs_le (f Q - f P)])⟩

/-- The derivatives on a curved piece. -/
theorem curved_deriv (h : Curved f a b) : (∀ x ∈ Ioo a b, HasDerivAt f (deriv f x) x) ∧
    (∀ x ∈ Ioo a b, HasDerivAt (deriv f) (deriv (deriv f) x) x) ∧
    ContinuousOn (deriv (deriv f)) (Ioo a b) ∧
    ((∀ x ∈ Ioo a b, 0 < deriv f x) ∨ ∀ x ∈ Ioo a b, deriv f x < 0) ∧
    ((∀ x ∈ Ioo a b, 0 ≤ deriv (deriv f) x) ∨ ∀ x ∈ Ioo a b, deriv (deriv f) x ≤ 0) := by
  have d1 : DifferentiableOn ℝ f (Ioo a b) := h.smooth.differentiableOn (by norm_num)
  have s1 : ContDiffOn ℝ 1 (deriv f) (Ioo a b) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1
      (by simpa [one_add_one_eq_two] using h.smooth)).2.2
  have d2 : DifferentiableOn ℝ (deriv f) (Ioo a b) := s1.differentiableOn (by norm_num)
  have c2 : ContinuousOn (deriv (deriv f)) (Ioo a b) :=
    s1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hd (x) (hx : x ∈ Ioo a b) : HasDerivAt f (deriv f x) x :=
    (d1.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hd2 (x) (hx : x ∈ Ioo a b) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    (d2.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  refine ⟨hd, hd2, c2, ?_, ?_⟩
  · by_contra! hc
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hc
    obtain ⟨z, hz, h0⟩ := isPreconnected_Ioo.intermediate_value hx hy d2.continuousOn ⟨hx', hy'⟩
    exact h.slope z hz h0
  · refine h.convex.imp (fun hc x hx => ?_) fun hc x hx => ?_
    · have hm : MonotoneOn (deriv f) (Ioo a b) :=
        hc.monotoneOn_deriv fun x hx => (hd x hx).differentiableAt
      rw [← derivWithin_of_isOpen isOpen_Ioo hx]
      exact hm.derivWithin_nonneg
    · have hm : AntitoneOn (deriv f) (Ioo a b) :=
        hc.antitoneOn_deriv fun x hx => (hd x hx).differentiableAt
      rw [← derivWithin_of_isOpen isOpen_Ioo hx]
      exact hm.derivWithin_nonpos

theorem curved_mono (h : Curved f a b) :
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  obtain ⟨h1, -, -, h2, -⟩ := curved_deriv h
  have hc : ContinuousOn f (Ioo a b) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  refine h2.imp (fun h2 => ?_) fun h2 => ?_
  · exact strictMonoOn_of_deriv_pos (convex_Ioo a b) hc fun x hx => h2 x (interior_subset hx)
  · exact strictAntiOn_of_deriv_neg (convex_Ioo a b) hc fun x hx => h2 x (interior_subset hx)

/-- **Agreement on a curved piece**, with an absolute constant. Two best cores that share two knots
between which `f` varies little and there are enough observations have the same knots between them. -/
theorem agree : ∃ c : ℝ, 0 < c ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (X : Fin n → ℝ) (a b : ℝ)
    (p q : Knot) (s s' : List Knot), Density f → 0 < n → Common f D X → Curved f a b → a < p.1 →
    p.1 < q.1 → q.1 < b → (∀ x ∈ Icc p.1 q.1, ∀ y ∈ Icc p.1 q.1, |f x - f y| ≤ c * f y) →
    3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2 → IsBest f D X s → IsBest f D X s' →
    p ∈ s → q ∈ s → p ∈ s' → q ∈ s' →
      ∃ u v u' v' m, s = u ++ p :: (m ++ q :: v) ∧ s' = u' ++ p :: (m ++ q :: v') := by
  obtain ⟨C, hC, hR⟩ := Rigid.rigidity
  refine ⟨min (C / 2) (1 / 32), by positivity, ?_⟩
  intro f D n X a b p q s s' hf hn hX hcv ha hpq hb hosc hcount hs hs' hp hq hp' hq'
  obtain ⟨d1, d2, d3, d4, d5⟩ := curved_deriv hcv
  have sub : Icc p.1 q.1 ⊆ Ioo a b := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hmono : StrictMonoOn f (Icc p.1 q.1) ∨ StrictAntiOn f (Icc p.1 q.1) :=
    (curved_mono hcv).imp (·.mono sub) (·.mono sub)
  -- the least value
  obtain ⟨x₀, hx₀, hmin⟩ : ∃ x₀ ∈ Icc p.1 q.1, ∀ x ∈ Icc p.1 q.1, f x₀ ≤ f x := by
    rcases hmono with h | h
    · exact ⟨p.1, ⟨le_rfl, hpq.le⟩, fun x hx => h.monotoneOn ⟨le_rfl, hpq.le⟩ hx hx.1⟩
    · exact ⟨q.1, ⟨hpq.le, le_rfl⟩, fun x hx => h.antitoneOn hx ⟨hpq.le, le_rfl⟩ hx.2⟩
  have l0 : 0 < f x₀ := hcv.pos x₀ (sub hx₀)
  set l := f x₀
  have ho (x) (hx : x ∈ Icc p.1 q.1) (y) (hy : y ∈ Icc p.1 q.1) (z : ℝ)
      (hz : min (C / 2) (1 / 32) ≤ z) : |f x - f y| ≤ z * l := by
    -- both values lie between `l` and `l + z l`
    have k1 := (le_abs_self _).trans (hosc x hx x₀ hx₀)
    have k2 := (le_abs_self _).trans (hosc y hy x₀ hx₀)
    have k3 := hmin x hx
    have k4 := hmin y hy
    have k5 : min (C / 2) (1 / 32) * l ≤ z * l := by gcongr
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨u, m, v, rfl⟩ := exists_split hs.1.chain hp hq hpq
  obtain ⟨u', m', v', rfl⟩ := exists_split hs'.1.chain hp' hq' hpq
  have hm : MonotoneOn f (Icc p.1 q.1) ∨ AntitoneOn f (Icc p.1 q.1) :=
    hmono.imp (·.monotoneOn) (·.antitoneOn)
  have hh {m : List Knot} (h : Rigid.IsBest f n (knots D X) p q (p :: (m ++ [q]))) :
      HighBins n (l / 2) (p :: (m ++ [q])) :=
    highBins hf.integrable hn h l0 hm hmin (fun x hx => by
      have := ho x hx p.1 ⟨le_rfl, hpq.le⟩ _ (min_le_right _ _); linarith) hcount
  have e : m = m' := by
    refine middle_eq (P := p.1) (Q := q.1) hX
      (fun x hx => (d1 x (sub (Ioo_subset_Icc_self hx))).continuousAt) ?_ _ p q u m v u' m' v'
      le_rfl le_rfl le_rfl hs hs' (hh (isBest_part hs)) (hh (isBest_part hs'))
    intro p' q' t t' k1 k2 k3 b1 b2 s1 s2 g1 g2
    have sub' : Icc p'.1 q'.1 ⊆ Icc p.1 q.1 := Icc_subset_Icc k1 k3
    obtain ⟨e, he, hv⟩ := variation k2.le (fun x hx => d1 x (sub (sub' hx)))
      (fun x hx => d2 x (sub (sub' hx))) (d3.mono (sub'.trans sub))
      (d4.imp (fun h x hx => (h x (sub (sub' hx))).le) fun h x hx => (h x (sub (sub' hx))).le)
      (d5.imp (fun h x hx => h x (sub (sub' hx))) fun h x hx => h x (sub (sub' hx)))
    refine hR f (deriv f) (deriv (deriv f)) n (knots D X) p' q' t t' l e hn k2 l0 he
      (fun x hx => (d1 x (sub (sub' hx))).hasDerivWithinAt)
      (fun x hx => (d2 x (sub (sub' hx))).hasDerivWithinAt) (d3.mono (sub'.trans sub))
      (hmono.imp (·.mono sub') (·.mono sub')) (fun x hx => hmin x (sub' hx)) ?_
      (knots_mono D X) b1 b2 s1 s2 g1 g2
    have := ho q'.1 (sub' ⟨k2.le, le_rfl⟩) p'.1 (sub' ⟨le_rfl, k2.le⟩) _ (min_le_left _ _)
    linarith
  subst e
  exact ⟨u, v, u', v', m, rfl, rfl⟩

end TameBins.Gap
