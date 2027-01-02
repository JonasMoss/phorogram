module

public import TwoNormal.Interface
import TameBins.GapCurved
import Mathlib.Tactic

/-!
# Contacts of best histograms

At a contact in the bin `(p,q)` of a best histogram the integral of `f` from `p` lies on the chord,
like the data (`meet_mean`). For a density close to `g` this is impossible for three places in one
flat or curved piece of `g`, if their distance is not very small (`Tilted.no_three`).
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Near
open TameBins CantorBins
open TameBins.Gap (IsBest knots)
open TameBins.FlatPiece (sl ph core_iff loss_cut core_insert)
open FreeCuts (Knot below upto loss mean)

variable {n : ℕ} {X : Fin n → ℝ} {f g F : ℝ → ℝ} {u v : List Knot} {p q : Knot} {x : ℝ}

/-- `x` is a contact in the bin `(p,q)`. -/
def Meet (X : Fin n → ℝ) (p q : Knot) (x : ℝ) : Prop := p.1 < x ∧ x < q.1 ∧ (∀ i, X i ≠ x) ∧
  (below X x : ℝ) = p.2 + sl p q * (x - p.1)

theorem chord (h : p.1 < q.1) : (q.2 : ℝ) = p.2 + sl p q * (q.1 - p.1) := by
  have := (sub_pos.2 h).ne'
  unfold sl; field_simp; ring

/-- The two parts of a bin with a contact have the same slope. -/
theorem Meet.slopes (h : Meet X p q x) :
    sl p (x, below X x) = sl p q ∧ sl (x, below X x) q = sl p q := by
  obtain ⟨h1, h2, -, h3⟩ := h
  have p1 := (sub_pos.2 h1).ne'
  have p2 := (sub_pos.2 h2).ne'
  constructor
  · rw [sl, h3]; simp only; field_simp; ring
  · rw [sl, h3, chord (h1.trans h2)]; simp only; field_simp; ring

/-- A new knot in a bin. -/
theorem core_split (h : TameBins.Gap.IsCore (Icc 0 1) X (u ++ p :: q :: v)) {z : Knot}
    (h1 : p.1 < z.1) (h2 : z.1 < q.1) (h3 : below X z.1 ≤ z.2) (h4 : z.2 ≤ upto X z.1) :
    TameBins.Gap.IsCore (Icc 0 1) X (u ++ p :: z :: q :: v) ∧
      (∀ a ∈ u ++ [p], a.1 < z.1) ∧ ∀ b ∈ q :: v, z.1 < b.1 := by
  obtain ⟨-, g1, g2, -⟩ := core_iff.1 h
  obtain ⟨-, k1, k2⟩ := List.pairwise_append.1 g1
  have k1 := List.pairwise_cons.1 k1
  have k3 := List.pairwise_cons.1 k1.2
  have b1 : p.1 ∈ Icc (0 : ℝ) 1 := (g2 p (by simp)).1
  have b2 : q.1 ∈ Icc (0 : ℝ) 1 := (g2 q (by simp)).1
  have hz : z ∈ knots (Icc 0 1) X := ⟨⟨b1.1.trans h1.le, h2.le.trans b2.2⟩, h3, h4⟩
  have a1 : ∀ a ∈ u ++ [p], a.1 < z.1 := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact (k2 a ha p (by simp)).1.trans h1
    · rw [List.mem_singleton.1 ha]; exact h1
  have a2 : ∀ b ∈ q :: v, z.1 < b.1 := fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h2
    · exact h2.trans (k3.1 b hb).1
  have a3 := core_insert (u := u ++ [p]) (v := q :: v) (by simpa using h) hz a1 a2 (by simp)
    (by simp)
  exact ⟨by simpa using a3, a1, a2⟩

/-- **Equal means.** A contact of a best histogram divides its bin into two parts with the same
mean of `f`. Otherwise a knot close to the contact would pay. -/
theorem meet_ph (hf : Integrable f) (hn : 0 < n) (h : IsBest f (Icc 0 1) X (u ++ p :: q :: v))
    (hpq : p.2 < q.2) (hx : Meet X p q x) :
    ph f n p (x, below X x) = ph f n (x, below X x) q := by
  obtain ⟨h1, h2, hX, he⟩ := id hx
  obtain ⟨r, r0, hr⟩ := Stair.count_const hX
  obtain ⟨s1, s2⟩ := hx.slopes
  set κ := below X x
  have hs : 0 < sl p q :=
    div_pos (sub_pos.2 (by exact_mod_cast hpq)) (sub_pos.2 (h1.trans h2))
  let K : ℝ → ℝ := fun y => sl p (y, κ) - sl (y, κ) q
  let M : ℝ → ℝ := fun y => ph f n p (y, κ) - ph f n (y, κ) q
  have p1 := sub_pos.2 h1
  have p2 := sub_pos.2 h2
  -- a new knot close to `x` does not pay
  have key {y : ℝ} (y1 : p.1 < y) (y2 : y < q.1) (y3 : |y - x| < r) :
      0 ≤ K y * (K y - 2 * M y) := by
    obtain ⟨-, c1, c2⟩ := hr y y3
    obtain ⟨c, a1, a2⟩ := core_split h.1 (z := (y, κ)) y1 y2 c1.le c2.ge
    obtain ⟨c, hc, e⟩ := loss_cut hf hn a1 a2
    have h3 := h.2 _ ‹_›
    simp only [List.append_assoc, List.singleton_append] at e
    rw [e] at h3
    simp only [TameBins.FlatPiece.lph_concat, TameBins.FlatPiece.lsl_concat,
      TameBins.FlatPiece.rph_cons, TameBins.FlatPiece.rsl_cons] at h3
    have h4 := nonneg_of_mul_nonneg_right (le_add_iff_nonneg_right _ |>.1 h3) hc
    simp only [K, M]; linarith
  have eK {y : ℝ} (y1 : p.1 < y) (y2 : y < q.1) :
      K y = sl p q * ((x - y) * ((q.1 - p.1) / ((y - p.1) * (q.1 - y)))) := by
    have q1 := (sub_pos.2 y1).ne'
    have q2 := (sub_pos.2 y2).ne'
    have e1 := chord (h1.trans h2)
    have e2 : K y = ((κ : ℝ) - p.2) / (y - p.1) - ((q.2 : ℝ) - κ) / (q.1 - y) := rfl
    rw [e2, he, e1]; field_simp; ring
  have sgn {y : ℝ} (y1 : p.1 < y) (y2 : y < q.1) :
      0 < (q.1 - p.1) / ((y - p.1) * (q.1 - y)) :=
    div_pos (by linarith) (mul_pos (sub_pos.2 y1) (sub_pos.2 y2))
  have right : ∀ᶠ y in 𝓝[>] x, K y ≤ 2 * M y := by
    filter_upwards [Ioo_mem_nhdsGT h2, Ioo_mem_nhdsGT (lt_add_of_pos_right x r0)] with y y1 y2
    have k1 := key (h1.trans y1.1) y1.2 (by rw [abs_lt]; constructor <;> linarith [y2.1, y2.2])
    have k2 : K y < 0 := by
      rw [eK (h1.trans y1.1) y1.2]
      exact mul_neg_of_pos_of_neg hs (mul_neg_of_neg_of_pos (by linarith [y1.1])
        (sgn (h1.trans y1.1) y1.2))
    by_contra k3
    exact absurd k1 (not_le.2 (mul_neg_of_neg_of_pos k2 (by linarith)))
  have left : ∀ᶠ y in 𝓝[<] x, 2 * M y ≤ K y := by
    filter_upwards [Ioo_mem_nhdsLT h1, Ioo_mem_nhdsLT (sub_lt_self x r0)] with y y1 y2
    have k1 := key y1.1 (y1.2.trans h2) (by rw [abs_lt]; constructor <;> linarith [y2.1, y2.2])
    have k2 : 0 < K y := by
      rw [eK y1.1 (y1.2.trans h2)]
      exact mul_pos hs (mul_pos (by linarith [y1.2]) (sgn y1.1 (y1.2.trans h2)))
    by_contra k3
    exact absurd k1 (not_le.2 (mul_neg_of_pos_of_neg k2 (by linarith)))
  -- the limit at `x`
  have cp (c : ℝ) : Continuous fun y => ∫ t in c..y, f t :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) c
  have cK : ContinuousAt K x := by
    refine ContinuousAt.sub ?_ ?_
    · exact ContinuousAt.div (f := fun _ => (κ : ℝ) - p.2) (g := fun y => y - p.1)
        continuousAt_const (by fun_prop) p1.ne'
    · exact ContinuousAt.div (f := fun _ => (q.2 : ℝ) - κ) (g := fun y => q.1 - y)
        continuousAt_const (by fun_prop) p2.ne'
  have cM : ContinuousAt M x := by
    refine ContinuousAt.sub ?_ ?_
    · exact continuousAt_const.mul ((cp _).continuousAt.div (by fun_prop) p1.ne')
    · refine continuousAt_const.mul (ContinuousAt.div ?_ (by fun_prop) p2.ne')
      have : (fun y => ∫ t in y..q.1, f t) = fun y => -∫ t in q.1..y, f t :=
        funext fun y => intervalIntegral.integral_symm _ _
      change ContinuousAt (fun y => ∫ t in y..q.1, f t) x
      rw [this]; exact (cp _).neg.continuousAt
  have l1 := le_of_tendsto_of_tendsto (cK.tendsto.mono_left nhdsWithin_le_nhds)
    ((cM.tendsto.mono_left nhdsWithin_le_nhds).const_mul 2) right
  have l2 := le_of_tendsto_of_tendsto ((cM.tendsto.mono_left nhdsWithin_le_nhds).const_mul 2)
    (cK.tendsto.mono_left nhdsWithin_le_nhds) left
  have l3 : K x = 0 := by simp only [K, s1, s2, sub_self]
  have l4 : M x = 0 := by linarith
  exact sub_eq_zero.1 l4

/-- The ends of a bin and its contacts. -/
def Spot (X : Fin n → ℝ) (p q : Knot) (x : ℝ) : Prop := x = p.1 ∨ x = q.1 ∨ Meet X p q x

/-- **The integral of `f` lies on the chord** at the ends and at the contacts of a bin. -/
theorem meet_mean (hf : Integrable f) (hn : 0 < n) (h : IsBest f (Icc 0 1) X (u ++ p :: q :: v))
    (hpq : p.2 < q.2) (h0 : p.1 < q.1) (hx : Spot X p q x) :
    ∫ t in p.1..x, f t = mean f p q * (x - p.1) := by
  have g0 := (sub_pos.2 h0).ne'
  rcases hx with rfl | rfl | hx
  · simp
  · rw [mean]; field_simp
  have h1 := meet_ph hf hn h hpq hx
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h2 := mul_left_cancel₀ hn' h1
  have g1 := (sub_pos.2 hx.1).ne'
  have g2 := (sub_pos.2 hx.2.1).ne'
  have h3 := intervalIntegral.integral_add_adjacent_intervals (a := p.1) (b := x) (c := q.1)
    (hf.intervalIntegrable (μ := volume)) hf.intervalIntegrable
  unfold mean at h2 ⊢
  simp only at h2
  rw [div_eq_div_iff g1 g2] at h2
  rw [← h3]; field_simp
  linarith

/-! ## Three places in one piece -/

/-- The integral of a strictly increasing function is not linear at three places. -/
theorem mono_three (hF : Integrable F) {a b c M : ℝ} (hab : a < b) (hbc : b < c)
    (hm : StrictMonoOn F (Ioo a c)) (h1 : ∫ t in a..b, F t = M * (b - a)) :
    ∫ t in b..c, F t ≠ M * (c - b) := by
  intro h2
  have hb : b ∈ Ioo a c := ⟨hab, hbc⟩
  have i (a b : ℝ) : IntervalIntegrable F volume a b := hF.intervalIntegrable
  have ic (a b : ℝ) : IntervalIntegrable (fun _ => F b) volume a b := intervalIntegrable_const
  have k1 := intervalIntegral.intervalIntegral_pos_of_pos_on ((ic a b).sub (i a b))
    (fun x hx => sub_pos.2 (hm ⟨hx.1, hx.2.trans hbc⟩ hb hx.2)) hab
  have ic : IntervalIntegrable (fun _ => F b) volume b c := intervalIntegrable_const
  have k2 := intervalIntegral.intervalIntegral_pos_of_pos_on ((i b c).sub ic)
    (fun x hx => sub_pos.2 (hm hb ⟨hab.trans hx.1, hx.2⟩ hx.1)) hbc
  rw [intervalIntegral.integral_sub intervalIntegrable_const (i _ _),
    intervalIntegral.integral_const, smul_eq_mul, h1] at k1
  rw [intervalIntegral.integral_sub (i _ _) ic, intervalIntegral.integral_const, smul_eq_mul,
    h2] at k2
  have g1 := sub_pos.2 hab
  have g2 := sub_pos.2 hbc
  have k3 : M < F b := by by_contra h; nlinarith
  nlinarith

/-- The mean of a function close to a tilt. -/
theorem tilt_mean (hf : Integrable f) {a b κ δ e M : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioo a b, |f x - (κ + δ * x)| ≤ e) (h1 : ∫ t in a..b, f t = M * (b - a)) :
    |M - (κ + δ * ((a + b) / 2))| ≤ e := by
  have g := sub_pos.2 hab
  have i : IntervalIntegrable (fun x => κ + δ * x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have k1 : ∫ t in a..b, (f t - (κ + δ * t)) = (M - (κ + δ * ((a + b) / 2))) * (b - a) := by
    rw [intervalIntegral.integral_sub hf.intervalIntegrable i, h1, intervalIntegral.integral_add
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    ring
  have k2 := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b) (C := e)
    (f := fun t => f t - (κ + δ * t)) (by
      filter_upwards [Measure.ae_ne volume b] with x hx hx'
      rw [uIoc_of_le hab.le] at hx'
      exact h x ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩)
  rw [k1, Real.norm_eq_abs, abs_mul, abs_of_pos g] at k2
  exact le_of_mul_le_mul_right k2 g

/-- A flat interval does not meet a curved piece. -/
theorem curved_flat {a b : ℝ} (h : Curved g a b) {S : Set ℝ} (hS : IsFlat g S) :
    Disjoint S (Ioo a b) := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.not_disjoint_iff_nonempty_inter.1 hne
  obtain ⟨c, -, hc⟩ := hS.const
  have hinf : (S ∩ Ioo a b).Infinite :=
    infinite_of_mem_nhds x ((hS.isOpen.inter isOpen_Ioo).mem_nhds hx)
  have hi := hinf.sdiff hc
  obtain ⟨y, hy⟩ := hi.nonempty
  obtain ⟨z, hz⟩ := (hi.sdiff (finite_singleton y)).nonempty
  have e {y} (hy : y ∈ (S ∩ Ioo a b) \ {x ∈ S | g x ≠ c}) : g y = c :=
    by_contra fun h => hy.2 ⟨hy.1.1, h⟩
  have hinj : InjOn g (Ioo a b) := (Gap.curved_mono h).elim (·.injOn) (·.injOn)
  exact hz.2 (hinj hz.1.1.2 hy.1.2 ((e hz.1).trans (e hy).symm))

/-- **Three places in one piece** are too many, if their distance is not very small. -/
theorem no_three {ρ : ℝ} (hf : Tilted g ρ f) {Z : Finset ℝ}
    (hZ : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → (∀ z ∈ Z, z ∉ Ioo a b) →
      (∃ c, 0 < c ∧ ∀ x ∈ Ioo a b, g x = c) ∨ Curved g a b)
    {a b c M : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ 1) (hd : 4 * ρ < c - a)
    (h1 : ∫ t in a..b, f t = M * (b - a)) (h2 : ∫ t in b..c, f t = M * (c - b)) :
    ∃ z ∈ Z, z ∈ Ioo a c := by
  by_contra! hno
  have hac := hab.trans hbc
  have hi := hf.density.integrable
  rcases hZ a c h0 hac hc hno with ⟨d, d0, hd'⟩ | hcv
  · have hS : IsFlat g (Ioo a c) := ⟨isOpen_Ioo, nonempty_Ioo.2 hac, ordConnected_Ioo, d, d0, by
      convert finite_empty (α := ℝ) using 1
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
      exact hd' x⟩
    obtain ⟨κ, δ, δ0, h⟩ := hf.flat _ hS
    have k1 := abs_le.1 (tilt_mean hi hab (fun x hx => h x ⟨hx.1, hx.2.trans hbc⟩) h1)
    have k2 := abs_le.1 (tilt_mean hi hbc (fun x hx => h x ⟨hab.trans hx.1, hx.2⟩) h2)
    nlinarith [k1.1, k1.2, k2.1, k2.2]
  · obtain ⟨d, hd'⟩ := hf.slope a c h0 hac hc fun S hS => curved_flat hcv hS
    rcases Gap.curved_mono hcv with hm | hm
    · refine mono_three hi hab hbc (fun x hx y hy hxy => ?_) h1 h2
      rw [hd' x hx, hd' y hy]; linarith [hm hx hy hxy]
    · refine mono_three (F := fun x => -f x) (M := -M) hi.neg hab hbc
        (fun x hx y hy hxy => ?_) (by simp [h1]) (by simp [h2])
      simp only
      rw [hd' x hx, hd' y hy]; linarith [hm hx hy hxy]

end TwoNormal.Near
