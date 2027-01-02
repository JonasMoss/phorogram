module

public import StringLine.Sample
public import StringLine.Height
public import TautString.Measurable

/-! # The string on a long interval and the string on [0,1]

`couple`: let two strings have the same walls on (a,a'), and let both paths be within θ of F. If F is
convex enough on two intervals at the left and concave enough on two intervals at the right,
then the slopes and the histograms agree between these intervals.

`unit_drawn`: the string of the sample that was moved to [0,1] by `unitMap`, on the old scale.

`sup_rare`: the largest error of the empirical distribution function exceeds θ with probability at
most C/(θ⁴n²). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString TailCounts

variable {n m m' : ℕ} {ε θ l u l' u' a a' p q r x : ℝ} {L U S s H L' U' S' s' H' F f : ℝ → ℝ}
  {t w t' w' : ℕ → ℝ} {X : Fin n → ℝ}

/-- F is concave on p < r < q with a margin that allows for errors θ. -/
def Bent (F : ℝ → ℝ) (θ p r q : ℝ) : Prop :=
  p < r ∧ r < q ∧ (F q - F r)*(r-p) + 2*θ*(q-p) < (F r - F p)*(q-r)

theorem Bent.close (h : Bent F θ p r q) (hS : ∀ x ∈ Icc p q, |S x - F x| ≤ θ) :
    (S q - S r)*(r-p) < (S r - S p)*(q-r) := by
  obtain ⟨h1, h2, h3⟩ := h
  have g1 := abs_le.mp (hS p ⟨le_rfl, (h1.trans h2).le⟩)
  have g2 := abs_le.mp (hS r ⟨h1.le, h2.le⟩)
  have g3 := abs_le.mp (hS q ⟨(h1.trans h2).le, le_rfl⟩)
  have e1 : (S q - S r)*(r-p) ≤ (F q - F r + 2*θ)*(r-p) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e2 : (F r - F p - 2*θ)*(q-r) ≤ (S r - S p)*(q-r) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

/-- **The strings agree between the outer intervals.** -/
theorem couple (hD : Drawn L U ε l u s H S m t w) (hD' : Drawn L' U' ε l' u' s' H' S' m' t' w')
    (hL : ∀ x ∈ Ioo a a', L x = L' x) (hU : ∀ x ∈ Ioo a a', U x = U' x)
    {e₀ e₁ e₂ g₀ g₁ g₂ r₁ r₂ r₃ r₄ : ℝ} (ha : a < e₀) (ha' : g₂ < a') (heg : e₂ ≤ g₀)
    (hl : l ≤ e₀) (hl' : l' ≤ e₀) (hu : g₂ ≤ u) (hu' : g₂ ≤ u')
    (hS : ∀ x ∈ Icc e₀ g₂, |S x - F x| ≤ θ) (hS' : ∀ x ∈ Icc e₀ g₂, |S' x - F x| ≤ θ)
    (h1 : Bent (fun x => -F x) θ e₀ r₁ e₁) (h2 : Bent (fun x => -F x) θ e₁ r₂ e₂)
    (h3 : Bent F θ g₀ r₃ g₁) (h4 : Bent F θ g₁ r₄ g₂) (hx : x ∈ Icc e₂ g₀) :
    s x = s' x ∧ H x = H' x := by
  have o1 := h1.1.trans h1.2.1
  have o2 := h2.1.trans h2.2.1
  have o3 := h3.1.trans h3.2.1
  have o4 := h4.1.trans h4.2.1
  have neg {S : ℝ → ℝ} (hS : ∀ x ∈ Icc e₀ g₂, |S x - F x| ≤ θ) (x : ℝ) (hx : x ∈ Icc e₀ g₂) :
      |-S x - -F x| ≤ θ := by
    rw [show -S x - -F x = -(S x - F x) by ring, abs_neg]; exact hS x hx
  have up {L U S : ℝ → ℝ} {l u : ℝ} {m : ℕ} {t w : ℕ → ℝ} (h : LTaut L U S ε l u m t w)
      (hS : ∀ x ∈ Icc e₀ g₂, |S x - F x| ≤ θ) {p r q : ℝ} (hb : Bent (fun x => -F x) θ p r q)
      (hp : e₀ ≤ p) (hq : q ≤ g₂) (hl : l ≤ p) (hu : q ≤ u) :
      ∃ i, 0 < i ∧ i < m ∧ t i ∈ Ioo p q ∧ S (t i) = U (t i) + ε := by
    have g1 := hb.close (S := fun x => -S x) fun x hx => neg hS x ⟨hp.trans hx.1, hx.2.trans hq⟩
    obtain ⟨i, g2, g3, g4, -, g5⟩ := h.exists_up hl hb.1 hb.2.1 hu (by linarith)
    exact ⟨i, g2, g3, g4, g5⟩
  have down {L U S : ℝ → ℝ} {l u : ℝ} {m : ℕ} {t w : ℕ → ℝ} (h : LTaut L U S ε l u m t w)
      (hS : ∀ x ∈ Icc e₀ g₂, |S x - F x| ≤ θ) {p r q : ℝ} (hb : Bent F θ p r q)
      (hp : e₀ ≤ p) (hq : q ≤ g₂) (hl : l ≤ p) (hu : q ≤ u) :
      ∃ i, 0 < i ∧ i < m ∧ t i ∈ Ioo p q ∧ S (t i) = L (t i) - ε := by
    have g1 := hb.close fun x hx => hS x ⟨hp.trans hx.1, hx.2.trans hq⟩
    obtain ⟨i, g2, g3, g4, -, g5⟩ := h.exists_down hl hb.1 hb.2.1 hu g1
    exact ⟨i, g2, g3, g4, g5⟩
  -- the left meeting point
  obtain ⟨i, -, -, i1, i2⟩ := up hD.taut hS h1 le_rfl (by linarith) hl (by linarith)
  obtain ⟨i', -, -, i1', i2'⟩ := up hD'.taut hS' h1 le_rfl (by linarith) hl' (by linarith)
  obtain ⟨y, hy, hSy⟩ := hD.taut.meet_up hD'.taut hl hl' (by linarith : e₁ ≤ u) (by linarith)
    (fun x hx => hU x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (Ioo_subset_Icc_self i1)
    (Ioo_subset_Icc_self i1') i2 i2'
  -- the right meeting point
  obtain ⟨k, -, -, k1, k2⟩ := down hD.taut hS h4 (by linarith) le_rfl (by linarith) hu
  obtain ⟨k', -, -, k1', k2'⟩ := down hD'.taut hS' h4 (by linarith) le_rfl (by linarith) hu'
  obtain ⟨z, hz, hSz⟩ := hD.taut.meet_down hD'.taut (by linarith : l ≤ g₁) (by linarith) hu hu'
    (fun x hx => hL x ⟨by linarith [hx.1], by linarith [hx.2]⟩) (Ioo_subset_Icc_self k1)
    (Ioo_subset_Icc_self k1') k2 k2'
  -- knots of S between the meeting points and x
  obtain ⟨j, -, j1, j2, -⟩ := up hD.taut hS h2 (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨b, -, b1, b2, -⟩ := down hD.taut hS h3 (by linarith) (by linarith) (by linarith) (by linarith)
  have hyl : l ≤ y := hl.trans hy.1
  have hyl' : l' ≤ y := hl'.trans hy.1
  have hzu : z ≤ u := hz.2.trans hu
  have hzu' : z ≤ u' := hz.2.trans hu'
  refine hD.same hD' hyl hyl' hzu hzu' (hD.taut.agree hD'.taut hyl hyl' hzu hzu'
    (fun x hx => hL x ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hz.2]⟩)
    (fun x hx => hU x ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hz.2]⟩) hSy hSz)
    (j := j) (k := b) j1.le b1 ?_ ?_ ?_ (.inl ?_)
  · linarith [j2.2, hx.1]
  · linarith [b2.1, hx.2]
  · linarith [b2.2, hz.1]
  · linarith [j2.1, hy.2]

/-! ### The moved sample -/

/-- The string of the moved sample, on the scale of the line. -/
theorem unit_drawn {γ : ℝ → ℝ} (h : Core f γ p q) {B : Bins} {v : ℝ × ℝ → ℝ}
    (hs : IsString (fun i => unitMap f p q (X i)) ε B v) (hX : Good fun i => unitMap f p q (X i))
    (hn : 0 < n) (hε : 1/n ≤ ε) : ∃ L U S m t w,
      Drawn L U ε (lowEnd f p) (highEnd f q) (fun x => stepFn B v ((x-lowEnd f p)/span f p q)/span f p q)
        (fun x => tautHist (fun i => unitMap f p q (X i)) B v ((x-lowEnd f p)/span f p q)/span f p q)
        S m t w ∧ S (lowEnd f p) = 0 ∧ ∀ x ∈ Ioo p q, L x = upCdf X x ∧ U x = loCdf X x := by
  have hW := h.span_pos
  obtain ⟨m, t, w, hD⟩ := (isStringOn_unit hs).drawn one_pos
    (fun i => Ioo_subset_Icc_self (hX.2 i)) hX.1 hn hε
  have hD1 := hD.scale hW (lowEnd f p)
  rw [mul_zero, add_zero, mul_one, show lowEnd f p + span f p q = highEnd f q by unfold span; ring] at hD1
  have h0 : loCdf (fun i => unitMap f p q (X i)) 0 = 0 := loCdf_low fun i => (hX.2 i).1.le
  refine ⟨_, _, _, _, _, _, hD1, by simp only [sub_self, zero_div]; rw [hD.left, h0], fun x hx => ?_⟩
  have e (i : Fin n) : (unitMap f p q (X i) ≤ (x-lowEnd f p)/span f p q ↔ X i ≤ x) ∧
      (unitMap f p q (X i) < (x-lowEnd f p)/span f p q ↔ X i < x) := by
    unfold unitMap
    rw [div_le_div_iff_of_pos_right hW, div_lt_div_iff_of_pos_right hW, sub_le_sub_iff_right,
      sub_lt_sub_iff_right]
    exact h.push_le hx (X i)
  constructor
  · unfold upCdf; congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [(e i).1]
  · unfold loCdf; congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [(e i).2]

/-! ### The largest error -/

/-- The largest error of the empirical distribution function. -/
def supErr (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := dev one (times f X) 1 0

theorem supErr_measurable (hf : SquareDensity f) (n : ℕ) : Measurable (supErr (n := n) f) :=
  (dev_measurable_left one_h1 1 0).comp (times_measurable hf n)

/-- Both walls are within the largest error of the distribution function. -/
theorem walls_near (hf : SquareDensity f) (X : Fin n → ℝ) (x : ℝ) :
    upCdf X x ≤ lineCDF f x + supErr f X ∧ lineCDF f x - supErr f X ≤ loCdf X x := by
  have hm := lineCDF_mem hf x
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : gapErr one (times f X) 0 (lineCDF f x) ≤ supErr f X :=
    gapErr_le_dev one_h1 h0 one_pos ⟨by norm_num, by norm_num⟩ h0
      ⟨by linarith [hm.1], by linarith [hm.2]⟩ hm
  have h2 : loCdf (times f X) 0 = 0 := loCdf_low fun i => (lineCDF_mem hf (X i)).1
  have h3 : upCdf X x ≤ upCdf (times f X) (lineCDF f x) := by
    unfold upCdf
    gcongr with i
    split_ifs with h2 h3 <;> norm_num
    exact h3 (lineCDF_mono hf h2)
  have h4 : loCdf (times f X) (lineCDF f x) ≤ loCdf X x := by
    unfold loCdf
    gcongr with i
    split_ifs with h2 h3 <;> norm_num
    exact h3 ((lineCDF_mono hf).reflect_lt h2)
  have h5 := abs_le.mp ((closed_le_gapErr (f := one) (X := times f X)).trans h1)
  have h6 := abs_le.mp ((rightOpen_le_gapErr (f := one) (X := times f X)).trans h1)
  rw [prim_unit, prim_unit, h2] at h5 h6
  constructor <;> linarith [h5.2, h6.1]

/-- A path between the walls is close to F. -/
theorem path_near (hf : SquareDensity f) (hD : Drawn L U ε l u s H S m t w)
    (hx : x ∈ Icc l u) (hL : L x = upCdf X x) (hU : U x = loCdf X x) :
    |S x - lineCDF f x| ≤ ε + supErr f X := by
  obtain ⟨h1, h2⟩ := walls_near hf X x
  have h3 := hD.taut.low x hx
  have h4 := hD.taut.high x hx
  have h5 := loCdf_le_upCdf X x
  rw [hL] at h3; rw [hU] at h4
  rw [abs_le]; constructor <;> linarith

/-- The interval of a string covers the points that are not too far out. -/
theorem ends_near (hf : SquareDensity f) (hX : Within X l u) (hp : supErr f X < lineCDF f p)
    (hq : supErr f X < 1 - lineCDF f q) : l ≤ p ∧ q ≤ u := by
  constructor
  · by_contra! h1
    have h2 : upCdf X p = 0 := by
      unfold upCdf
      rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h2 => by linarith [(hX i).1], zero_div]
    linarith [loCdf_le_upCdf X p, (walls_near hf X p).2]
  · by_contra! h1
    have h3 : ∀ i, X i ≤ q := fun i => (hX i).2.trans h1.le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- there is no observation
      have h4 := (walls_near hf X p).2
      have h5 : loCdf X p = 0 := by simp [loCdf]
      linarith
    · linarith [upCdf_high hn h3, (walls_near hf X q).1]

/-- **A large error is rare.** -/
theorem sup_rare (hf : SquareDensity f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ θ : ℝ, 0 < θ →
    lineSample f n {X | θ ≤ supErr f X} ≤ ENNReal.ofReal (C/θ^4*(1/n)^2) := by
  obtain ⟨M, hM0, hM⟩ := dev_moment one_h1
  refine ⟨M 4, hM0 4, fun n hn θ hθ => ?_⟩
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨h1, h2⟩ := hM n hn 1 (by linarith) 0 ⟨le_rfl, zero_le_one⟩ 4
  have e : {X : Fin n → ℝ | θ ≤ supErr f X} = times f ⁻¹' {V | θ ≤ dev one V 1 0} := rfl
  have hm : MeasurableSet {V : Fin n → ℝ | θ ≤ dev one V 1 0} :=
    measurableSet_le measurable_const (dev_measurable_left one_h1 1 0)
  rw [e, ← Measure.map_apply (times_measurable hf n) hm, unit_law hf n]
  have h3 : ENNReal.ofReal (θ^4) * GeneralPilot.sampleLaw one n {V | θ ≤ dev one V 1 0} ≤
      ∫⁻ V : Fin n → ℝ, ENNReal.ofReal (dev one V 1 0 ^ 4) ∂GeneralPilot.sampleLaw one n := by
    refine le_trans (mul_le_mul_right (measure_mono fun V hV => ?_) _)
      (mul_meas_ge_le_lintegral ((dev_measurable_left one_h1 1 0).pow_const 4).ennreal_ofReal _)
    have hV : θ ≤ dev one V 1 0 := hV
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun V => by
    have := dev_nonneg (f := one) (X := V) (l := 1) (x := 0); simp only [Pi.zero_apply]; positivity)] at h3
  have h4 : (∫ V : Fin n → ℝ, dev one V 1 0 ^ 4 ∂GeneralPilot.sampleLaw one n) ≤ M 4*(1/n)^2 := by
    refine h2.trans_eq ?_
    rw [show 4 = 2*2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  have h5 : 0 < θ^4 := by positivity
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos h5,
    ENNReal.le_div_iff_mul_le (.inl (by simpa using h5)) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h3.trans (ENNReal.ofReal_le_ofReal h4)

end OracleCount.StringLine
