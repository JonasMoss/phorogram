import Placement

/-! Single independent pilot, with a forward difference on each adjacent pair.
The last pair serves both of its cells. -/
namespace Phorograms.Pilot
open MeasureTheory ProbabilityTheory Histogram Placement
noncomputable section

variable {δ F D r h : ℝ}

def intensity (δ F D : ℝ) := max δ (best (D^2/12) (F+δ))
def splits (r h δ F D : ℝ) := ⌈r*h*intensity δ F D⌉₊
def actual (r h δ F D : ℝ) := (splits r h δ F D : ℝ) / (r*h)

theorem rounding (hr : 0 < r) (hh : 0 < h) (hd : 0 < δ) :
    0 < splits r h δ F D ∧ intensity δ F D ≤ actual r h δ F D ∧
    actual r h δ F D < intensity δ F D + 1/(r*h) := by
  have hq : 0 < intensity δ F D := lt_of_lt_of_le hd (le_max_left _ _)
  have hw := mul_pos hr hh
  unfold actual splits
  refine ⟨Nat.ceil_pos.mpr (mul_pos hw hq), ?_, ?_⟩
  · rw [le_div_iff₀ hw, mul_comm]
    exact Nat.le_ceil _
  · rw [div_lt_iff₀ hw, add_mul, one_div, inv_mul_cancel₀ hw.ne', mul_comm (intensity _ _ _)]
    exact Nat.ceil_lt_add_one (by positivity)

theorem optimal (hd : 0 < δ) (hf : 0 ≤ F) {u : ℝ} (hu : δ ≤ u) :
    cost (D^2/12) (F+δ) (intensity δ F D) ≤ cost (D^2/12) (F+δ) u := by
  let a := D^2/12
  let b := F+δ
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hp := hd.trans_le hu
  change cost a b (max δ (best a b)) ≤ cost a b u
  rcases le_total δ (best a b) with he|he
  · rw [max_eq_right he, (equality ha hb (hd.trans_le he)).mpr rfl]
    exact sharp ha hb hp
  rw [max_eq_left he]
  have hc := pow_le_pow_left₀ (show 0 ≤ best a b by unfold best; positivity) he 3
  rw [cube a b ha hb, div_le_iff₀ hb] at hc
  have h1 : a*(u+δ) ≤ b*u^2*δ^2 := by
    calc
      _ ≤ 2*a*u := by nlinarith
      _ ≤ δ^3*b*u := mul_le_mul_of_nonneg_right hc hp.le
      _ ≤ b*u^2*δ^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ b*u*δ^2 by positivity)]
  unfold cost
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h1)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {L : ℕ} {X : Fin L → Ω → ℝ} {f g : ℝ → ℝ} {a : ℝ}

def slope (X : Fin L → Ω → ℝ) (a h : ℝ) (ω : Ω) :=
  (freq X (a+h) (a+h+h) ω - freq X a (a+h) ω) / h^2

def meanSlope (f : ℝ → ℝ) (a h : ℝ) :=
  ((∫ x in a+h..a+h+h, f x) - ∫ x in a..a+h, f x) / h^2

theorem slope_noise (hL : 0 < L) (S : Sample μ X f)
    (ha : 0 ≤ a) (hh : 0 < h) (he : a+h+h ≤ 1) :
    Integrable (fun ω => (slope X a h ω - meanSlope f a h)^2) μ ∧
    (∫ ω, (slope X a h ω - meanSlope f a h)^2 ∂μ) ≤
      2 * ((∫ x in a..a+h, f x) + ∫ x in a+h..a+h+h, f x) / L / h^4 := by
  obtain ⟨i₁,v₁⟩ := freq_error hL S.measurable S.indep
    (fun i => S.law i a (a+h) ha (by linarith) (by linarith))
  obtain ⟨i₂,v₂⟩ := freq_error hL S.measurable S.indep
    (fun i => S.law i (a+h) (a+h+h) (by linarith) (by linarith) he)
  let U := fun ω => freq X a (a+h) ω - ∫ x in a..a+h, f x
  let V := fun ω => freq X (a+h) (a+h+h) ω - ∫ x in a+h..a+h+h, f x
  have eq (ω : Ω) : slope X a h ω - meanSlope f a h = (V ω - U ω)/h^2 := by
    unfold slope meanSlope U V
    ring
  have hs : MemLp (fun ω => slope X a h ω - meanSlope f a h) 2 μ := by
    have hm (b c : ℝ) : MemLp (freq X b c) 2 μ := by
      apply avg_L2
      intro i
      have hi : Measurable (hit b c) := measurable_const.indicator measurableSet_Ioc
      apply MemLp.of_bound (hi.comp (S.measurable i)).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun ω => by simp [hit, Set.indicator]; split <;> simp
    unfold slope
    simp_rw [div_eq_mul_inv]
    exact (((hm _ _).sub (hm _ _)).mul_const _).sub (memLp_const _)
  refine ⟨hs.integrable_sq, ?_⟩
  have upper : Integrable (fun ω => 2 * (U ω ^2 + V ω ^2) / h^4) μ :=
    ((i₁.add i₂).const_mul _).div_const _
  apply le_trans (integral_mono hs.integrable_sq upper (fun ω => ?_))
  · rw [integral_div, integral_const_mul, integral_add i₁ i₂]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_div_assoc, add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add v₁ v₂) (by norm_num)
  · simp only [eq, div_pow, ← pow_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (V ω + U ω)]

open intervalIntegral

/-- Adjacent population heights differentiate any absolutely continuous
target up to the oscillation of its derivative on the two cells. -/
theorem slope_bias (H : Density f g) (ha : 0 ≤ a) (hh : 0 < h)
    (he : a+h+h ≤ 1) {s B : ℝ}
    (osc : ∀ y ∈ Set.Icc a (a+h+h), |g y - s| ≤ B) :
    |meanSlope f a h - s| ≤ B := by
  have hs : IntervalIntegrable (fun x => f (x+h)) volume a (a+h) :=
    (IntervalIntegrable.comp_add_right_iff).mpr
      (subint H.hf (by linarith) (by linarith) he)
  have hf := subint H.hf ha (by linarith : a ≤ a+h) (by linarith)
  have hx : ∀ x ∈ Set.uIoc a (a+h), ‖f (x+h)-f x-h*s‖ ≤ B*h := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith : a ≤ a+h)] at hx
    have hx0 := ha.trans hx.1.le
    have hx1 : x+h ≤ 1 := by linarith [hx.2]
    have hl : x ≤ x+h := by linarith
    have ht : ∀ y ∈ Set.uIoc x (x+h), ‖g y - s‖ ≤ B := by
      intro y hy
      rw [Set.uIoc_of_le hl] at hy
      exact osc y ⟨hx.1.le.trans hy.1.le, by linarith [hx.2,hy.2]⟩
    have hv := norm_integral_le_of_norm_le_const ht
    rw [intervalIntegral.integral_sub (subint H.hd hx0 hl hx1) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, abs_of_pos hh,
      ← H.inc x (x+h) hx0 hl hx1] at hv
    exact hv
  have hv := norm_integral_le_of_norm_le_const hx
  rw [intervalIntegral.integral_sub (hs.sub hf) intervalIntegrable_const,
    intervalIntegral.integral_sub hs hf, integral_comp_add_right,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    abs_of_pos hh, Real.norm_eq_abs] at hv
  unfold meanSlope
  rw [div_sub' (by positivity), abs_div, abs_of_pos (by positivity : 0 < h^2),
    div_le_iff₀ (by positivity)]
  rw [sq, mul_assoc h h, ← mul_assoc B]; exact hv


/-- Integral characterization of the additional derivative for H². -/
structure Second (g d : ℝ → ℝ) : Prop where
  hd : IntervalIntegrable d volume 0 1
  hd2 : IntervalIntegrable (fun t => d t ^ 2) volume 0 1
  inc : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → g v - g u = ∫ t in u..v, d t

variable {d : ℝ → ℝ}

theorem oscillation (H : Second g d) {b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |g y - g x| ≤ Real.sqrt ((b-a)*(∫ t in a..b, d t ^ 2)) := by
  have ab := hx.1.trans hx.2
  have ord (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
      (g v-g u)^2 ≤ (b-a)*(∫ t in a..b, d t ^ 2) := by
    rw [H.inc _ _ (ha.trans hu) huv (hv.trans hb)]
    apply (int_sq huv (subint H.hd (ha.trans hu) huv (hv.trans hb))
      (subint H.hd2 (ha.trans hu) huv (hv.trans hb))).trans
    exact mul_le_mul (by linarith)
      (integral_mono_interval hu huv hv (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (subint H.hd2 ha ab hb)) (intervalIntegral.integral_nonneg huv fun _ _ => sq_nonneg _)
      (sub_nonneg.mpr ab)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rcases le_total x y with hxy|hyx
  · exact ord x y hx.1 hxy hy.2
  · rw [sub_sq_comm]
    exact ord y x hy.1 hyx hx.2

theorem slope_mse (hL : 0 < L) (S : Sample μ X f) (H : Density f g)
    (H2 : Second g d) (ha : 0 ≤ a) (hh : 0 < h) (he : a+h+h ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc a (a+h+h)) :
    (∫ ω, (slope X a h ω - g x)^2 ∂μ) ≤
      4 * (∫ t in a..a+h+h, f t) / L / h^4 +
      4*h * (∫ t in a..a+h+h, d t ^ 2) := by
  obtain ⟨hi,hn⟩ := slope_noise hL S ha hh he
  rw [integral_add_adjacent_intervals
    (subint H.hf ha (by linarith : a ≤ a+h) (by linarith))
    (subint H.hf (by linarith : 0 ≤ a+h) (by linarith : a+h ≤ a+h+h) he)] at hn
  have ho := slope_bias H ha hh he (fun _ hy => oscillation H2 ha he hx hy)
  have hs := pow_le_pow_left₀ (abs_nonneg _) ho 2
  rw [sq_abs, Real.sq_sqrt (mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _))] at hs
  let e := meanSlope f a h - g x
  have hu := (hi.const_mul 2).add (integrable_const (μ := μ) (2*e^2))
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hu
    (Filter.Eventually.of_forall fun ω => ?_)).trans
  · simp only [Pi.add_apply]
    rw [MeasureTheory.integral_add (hi.const_mul 2) (integrable_const _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
    unfold e
    simp only [div_eq_mul_inv] at hn ⊢
    linarith
  · simp only [Pi.add_apply, e]
    nlinarith [sq_nonneg (slope X a h ω - 2 * meanSlope f a h + g x)]


/-- Cost after rounding, compared with any competing positive intensity.
The true density value b may be zero. -/
theorem rounded_cost (hr : 0 < r) (hh : 0 < h) (hd : 0 < δ)
    (hf : 0 ≤ F) {b u : ℝ} (hb : 0 ≤ b) (hu : δ ≤ u) :
    cost (D^2/12) b (actual r h δ F D) ≤
      cost (D^2/12) (F+δ) u + |b-F| * intensity δ F D + b/(r*h) := by
  obtain ⟨_,hl,hh'⟩ := rounding (F := F) (D := D) hr hh hd
  have hp : 0 < intensity δ F D := hd.trans_le (le_max_left _ _)
  have hc := optimal (D := D) hd hf hu
  have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ D^2/12)
    (by positivity : 0 < intensity δ F D ^ 2) (pow_le_pow_left₀ hp.le hl 2)
  have h2 := mul_le_mul_of_nonneg_left hh'.le hb
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (b-F)) hp.le
  unfold cost at *
  simp only [div_eq_mul_inv] at *
  nlinarith [mul_pos hd hp]

/-- Squared fluctuation of a line around the value at the midpoint. -/
lemma linear_loss (a b s : ℝ) :
    (∫ x in a..b, (s*(x-(a+b)/2))^2) = (b-a)^3*s^2/12 := by
  have hh := loss_expand
    ((by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable a b)
    ((by fun_prop : Continuous fun x : ℝ => x^2).intervalIntegrable a b) ((a+b)/2)
  unfold loss at hh
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, hh, integral_pow, integral_id]
  norm_num
  ring

/-- Deterministic comparison for a final subcell. The squared-bias term
has sharp leading coefficient 1/12 as η tends to zero. -/
theorem bias_compare (H : Density f g) {b η : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hη : 0 < η) (s : ℝ) :
    loss f a b ((∫ x in a..b, f x)/(b-a)) ≤
      (1+η)*((b-a)^3*s^2/12) +
      (1+1/η)*(b-a)^2*(∫ x in a..b, (g x-s)^2) := by
  let c := f a + s*((a+b)/2-a)
  have hf := subint H.hf ha hab.le hb
  have hf2 := subint H.hf2 ha hab.le hb
  have hg := subint H.hd ha hab.le hb
  have hg2 := subint H.hd2 ha hab.le hb
  have hw := sub_pos.mpr hab
  have hs : IntervalIntegrable (fun x => (g x - s)^2) volume a b := by
    simp_rw [show ∀ x, (g x - s)^2 = g x^2 - 2*s*g x + s^2 by intro x; ring]
    exact (hg2.sub (hg.const_mul _)).add intervalIntegrable_const
  have hi : IntervalIntegrable (fun x => (f x - c)^2) volume a b := by
    simp_rw [show ∀ x, (f x - c)^2 = f x^2 - 2*c*f x + c^2 by intro x; ring]
    exact (hf2.sub (hf.const_mul _)).add intervalIntegrable_const
  let R := (b-a)*(∫ x in a..b, (g x - s)^2)
  have hr (x : ℝ) (hx : x ∈ Set.Icc a b) : (f x - f a - s*(x-a))^2 ≤ R := by
    have hv := int_sq hx.1
      (subint (hg.sub (intervalIntegrable_const (c := s))) le_rfl hx.1 hx.2)
      (subint hs le_rfl hx.1 hx.2)
    rw [intervalIntegral.integral_sub (subint hg le_rfl hx.1 hx.2) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← H.inc _ _ ha hx.1 (hx.2.trans hb),
      mul_comm (x-a) s] at hv
    exact hv.trans (mul_le_mul (by linarith [hx.2])
      (integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hs)
      (intervalIntegral.integral_nonneg hx.1 fun _ _ => sq_nonneg _) hw.le)
  have ce := centered hab hf hf2 (c*(b-a))
  rw [mul_div_cancel_right₀ _ hw.ne'] at ce
  apply le_trans (b := loss f a b c)
  · rw [ce]
    exact le_add_of_nonneg_right (by positivity)
  let l := fun x : ℝ => (s*(x-(a+b)/2))^2
  have il : IntervalIntegrable l volume a b :=
    (by unfold l; fun_prop : Continuous l).intervalIntegrable _ _
  have ip (x : ℝ) (hx : x ∈ Set.Icc a b) :
      (f x-c)^2 ≤ (1+η)*l x + (1+1/η)*R := by
    apply le_trans _ (add_le_add_right
      (mul_le_mul_of_nonneg_left (hr x hx) (by positivity : 0 ≤ 1+1/η)) _)
    unfold c l
    field_simp
    nlinarith [sq_nonneg (η*(s*(x-(a+b)/2)) - (f x-f a-s*(x-a)))]
  have hh := integral_mono_on hab.le hi ((il.const_mul (1+η)).add intervalIntegrable_const) ip
  rw [intervalIntegral.integral_add (il.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hh
  unfold l R at hh
  rw [linear_loss] at hh
  unfold loss
  exact hh.trans_eq (by ring)

/-- A final grid carries the pilot height and slope for the parent of
each final bin. In particular they may be random before conditioning. -/
structure Refinement (P : Grid) (r h δ : ℝ) where
  F : ℕ → ℝ
  D : ℕ → ℝ
  nonneg : ∀ j < P.m, 0 ≤ F j
  width : ∀ j < P.m, P.width j = h / splits r h δ (F j) (D j)

namespace Refinement
variable {P : Grid} (A : Refinement P r h δ)
def mean (f : ℝ → ℝ) (j : ℕ) := P.mass f j / P.width j
def penalty (A : Refinement P r h δ) (f : ℝ → ℝ) (j : ℕ) :=
  |mean (P := P) f j - A.F j| * intensity δ (A.F j) (A.D j)
def residual (A : Refinement P r h δ) (g : ℝ → ℝ) (j : ℕ) :=
  P.mass (fun x => (g x - A.D j)^2) j

theorem cell_upper (hr : 0 < r) (hh : 0 < h) (hd : 0 < δ)
    (H : Density f g) {η : ℝ} (hη : 0 < η) {j : ℕ} (hj : j < P.m)
    {u : ℝ} (hu : δ ≤ u) :
    r^2 * P.bias f j + P.mass f j / (r * P.width j) ≤
    (1+η) * (P.width j * (cost ((A.D j)^2/12) (A.F j+δ) u + A.penalty f j)
      + P.mass f j / (r*h)) + (1+1/η)/δ^2 * A.residual g j := by
  obtain ⟨ha,hab,hb⟩ := P.ends j hj
  have hw := P.pos hj
  have hm : 0 ≤ P.mass f j :=
    intervalIntegral.integral_nonneg hab.le fun x hx => H.nonneg x ⟨ha.trans hx.1,hx.2.trans hb⟩
  have ht : 0 ≤ A.residual g j :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have hq := (rounding (F := A.F j) (D := A.D j) hr hh hd).2.1
  have he : actual r h δ (A.F j) (A.D j) = 1/(r*P.width j) := by
    rw [A.width j hj]
    unfold actual
    rw [← mul_div_assoc, one_div, inv_div]
  have hupp := rounded_cost (D := A.D j) hr hh hd (A.nonneg j hj)
    (div_nonneg hm hw.le) hu
  rw [he] at hupp hq
  have ht' : δ ≤ 1/(r*P.width j) := le_trans (le_max_left _ _) hq
  have hv : r^2 * P.width j ^ 2 ≤ 1/δ^2 := by
    rw [← mul_pow, one_div, ← inv_pow]
    rw [one_div] at ht'
    exact pow_le_pow_left₀ (by positivity) ((le_inv_comm₀ (by positivity) hd).mpr ht') 2
  have hp : r^2 * (P.width j ^ 3 * A.D j ^ 2 / 12) + P.mass f j / (r*P.width j) ≤
      P.width j * (cost ((A.D j)^2/12) (A.F j+δ) u + A.penalty f j) +
      P.mass f j / (r*h) := by
    have hl := mul_le_mul_of_nonneg_left hupp hw.le
    unfold penalty mean
    unfold cost at hl ⊢
    convert hl using 1 <;> field_simp
  have hbias : P.bias f j ≤ (1+η)*(P.width j ^ 3 * A.D j ^ 2 / 12) +
      (1+1/η)*P.width j ^ 2 * A.residual g j :=
    bias_compare H ha hab hb hη (A.D j)
  have hrem := mul_le_mul_of_nonneg_right hv
    (mul_nonneg (by positivity : 0 ≤ 1+1/η) ht)
  have hnoise : 0 ≤ η * (P.mass f j / (r*P.width j)) := by positivity
  have hmain := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1+η)
  have haux := mul_le_mul_of_nonneg_left hbias (sq_nonneg r)
  simp only [div_eq_mul_inv] at hrem hnoise hmain haux ⊢
  linarith only [hrem,hnoise,hmain,haux]

def proxy (A : Refinement P r h δ) (u : ℕ → ℝ) :=
  ∑ j ∈ Finset.range P.m, P.width j * cost ((A.D j)^2/12) (A.F j+δ) (u j)
def mismatch (A : Refinement P r h δ) (f : ℝ → ℝ) :=
  ∑ j ∈ Finset.range P.m, P.width j * A.penalty f j
def slopeLoss (A : Refinement P r h δ) (g : ℝ → ℝ) :=
  ∑ j ∈ Finset.range P.m, A.residual g j

/-- Conditional oracle comparison on the independent final sample. -/
theorem risk_upper (hr : 0 < r) (hh : 0 < h) (hd : 0 < δ) (H : Density f g)
    {η : ℝ} (hη : 0 < η) (hL : 0 < L) (S : Sample μ X f) (hn : r^3 = L)
    (u : ℕ → ℝ) (hu : ∀ j < P.m, δ ≤ u j) :
    r^2 * μ[P.error X f] ≤ (1+η)*(A.proxy u + A.mismatch f + 1/(r*h)) +
      (1+1/η)/δ^2 * A.slopeLoss g := by
  rw [(P.exact_mise hL S H.hf H.hf2).2, Finset.mul_sum]
  have loc (j : ℕ) (hj : j < P.m) :
      r^2 * (P.bias f j + (P.mass f j - P.mass f j ^ 2) / L / P.width j) ≤
      r^2 * P.bias f j + P.mass f j / (r * P.width j) := by
    have hw := P.pos hj
    rw [← hn]
    field_simp
    nlinarith [sq_nonneg (P.mass f j)]
  apply (Finset.sum_le_sum (fun j hj => (loc j (Finset.mem_range.mp hj)).trans
    (A.cell_upper hr hh hd H hη (Finset.mem_range.mp hj) (hu j (Finset.mem_range.mp hj))))).trans
  simp_rw [mul_add (P.width _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_div, P.total H.hf, H.mass,
    Finset.sum_add_distrib]
  exact le_rfl
end Refinement


/-- A measurable, integrable error budget on a pair of adjacent pilot cells. -/
def pairBudget (X : Fin L → Ω → ℝ) (f d : ℝ → ℝ) (a h : ℝ) (ω : Ω) :=
  4*h * (slope X a h ω - meanSlope f a h)^2 +
    8*h^2 * (∫ t in a..a+h+h, d t ^ 2)

omit [MeasurableSpace Ω] in
theorem pair_dominates (H : Density f g) (H2 : Second g d) (ha : 0 ≤ a)
    (hh : 0 < h) (he : a+h+h ≤ 1) (ω : Ω) :
    loss g a (a+h+h) (slope X a h ω) ≤ pairBudget X f d a h ω := by
  have he' : a ≤ a+h+h := by linarith
  let E := ∫ t in a..a+h+h, d t ^ 2
  let v := slope X a h ω
  have hi : IntervalIntegrable (fun x => (g x - v)^2) volume a (a+h+h) := by
    simp_rw [show ∀ x, (g x - v)^2 = g x^2 - 2*v*g x + v^2 by intro x; ring]
    exact ((subint H.hd2 ha he' he).sub
      ((subint H.hd ha he' he).const_mul _)).add intervalIntegrable_const
  have ht (x : ℝ) (hx : x ∈ Set.Icc a (a+h+h)) :
      (g x-v)^2 ≤ 2*(v-meanSlope f a h)^2 + 4*h*E := by
    have ho := slope_bias H ha hh he (fun _ hy => oscillation H2 ha he hx hy)
    have hs := pow_le_pow_left₀ (abs_nonneg _) ho 2
    rw [sq_abs, Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr he')
      (intervalIntegral.integral_nonneg he' fun _ _ => sq_nonneg _))] at hs
    unfold E
    nlinarith [sq_nonneg (v+g x-2*meanSlope f a h)]
  have hu := integral_mono_on he' hi intervalIntegrable_const ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hu
  unfold loss pairBudget
  exact hu.trans_eq (by unfold E v; ring)

theorem pair_expectation (hL : 0 < L) (S : Sample μ X f) (H : Density f g)
    (d : ℝ → ℝ) (ha : 0 ≤ a) (hh : 0 < h) (he : a+h+h ≤ 1) :
    Integrable (pairBudget X f d a h) μ ∧
    μ[pairBudget X f d a h] ≤ 8/((L:ℝ)*h^3) * (∫ t in a..a+h+h, f t) +
      8*h^2 * (∫ t in a..a+h+h, d t ^ 2) := by
  obtain ⟨hi,hv⟩ := slope_noise hL S ha hh he
  rw [integral_add_adjacent_intervals
    (subint H.hf ha (by linarith : a ≤ a+h) (by linarith))
    (subint H.hf (by linarith : 0 ≤ a+h) (by linarith : a+h ≤ a+h+h) he)] at hv
  unfold pairBudget
  refine ⟨(hi.const_mul _).add (integrable_const _), ?_⟩
  rw [MeasureTheory.integral_add (hi.const_mul _) (integrable_const _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4*h)).trans
  have : (L:ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp; ring)

def budget (X : Fin L → Ω → ℝ) (f d : ℝ → ℝ) (k : ℕ) (ω : Ω) :=
  ∑ j ∈ Finset.range (k-1), pairBudget X f d (j * (1/(k:ℝ))) (1/k) ω

lemma pair_overlap {k : ℕ} (hk : 2 ≤ k) (hh : h = 1/(k:ℝ))
    (hf : IntervalIntegrable f volume 0 1) (hp : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x) :
    (∑ j ∈ Finset.range (k-1), ∫ x in j*h..j*h+h+h, f x) ≤
      2 * (∫ x in (0:ℝ)..1, f x) := by
  have hkp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hh' : 0 < h := by rw [hh]; positivity
  let t := fun j : ℕ => (j:ℝ)*h
  have last : t k = 1 := by unfold t; rw [hh]; field_simp
  have step (j : ℕ) : t (j+1) = t j+h := by simp [t, add_mul]
  have hm : Monotone t := by intro i j hij; unfold t; gcongr
  have hz : t 0 = 0 := by simp [t]
  have localInt (j : ℕ) (hj : j < k) : IntervalIntegrable f volume (t j) (t (j+1)) :=
    subint hf (by rw [← hz]; exact hm (Nat.zero_le j)) (hm (by omega))
      (by rw [← last]; exact hm hj)
  have pair (j : ℕ) (hj : j ∈ Finset.range (k-1)) :
      (∫ x in j*h..j*h+h+h, f x) =
        (∫ x in t j..t (j+1), f x) + ∫ x in t (j+1)..t (j+1+1), f x := by
    have hj' := Finset.mem_range.mp hj
    rw [integral_add_adjacent_intervals (localInt j (by omega)) (localInt _ (by omega)),
      step (j+1), step j]
  rw [Finset.sum_congr rfl pair, Finset.sum_add_distrib,
    sum_integral_adjacent_intervals (a := t) (fun j hj => localInt j (by omega)),
    sum_integral_adjacent_intervals (a := fun j => t (j+1))
      (fun j hj => localInt _ (by omega)), two_mul]
  have pos : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 1)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hp x ⟨hx.1.le,hx.2⟩
  have hn (j : ℕ) : 0 ≤ t j := by unfold t; positivity
  have hu (j : ℕ) (hj : j ≤ k) : t j ≤ 1 := by rw [← last]; exact hm hj
  exact add_le_add
    (integral_mono_interval (hn _) (hm (by omega)) (hu _ (by omega)) pos hf)
    (integral_mono_interval (hn _) (hm (by omega)) (hu _ (by omega)) pos hf)

theorem budget_bound (hL : 0 < L) (S : Sample μ X f) (H : Density f g)
    (H2 : Second g d) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (budget X f d k) μ ∧
    μ[budget X f d k] ≤ 16*(k:ℝ)^3/L + 16*(∫ x in (0:ℝ)..1, d x ^ 2)/(k:ℝ)^2 := by
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let w := 1/(k:ℝ)
  have hw : 0 < w := by unfold w; positivity
  have loc (j : ℕ) (hj : j ∈ Finset.range (k-1)) := by
    have hj' := Finset.mem_range.mp hj
    have he : j*w+w+w ≤ 1 := by
      have hjk : (j:ℝ)+1+1 ≤ k := by exact_mod_cast (by omega : j+1+1 ≤ k)
      unfold w
      field_simp
      linarith
    exact pair_expectation hL S H d (by positivity : 0 ≤ j*w) hw he
  unfold budget
  refine ⟨integrable_finsetSum _ (fun j hj => (loc j hj).1), ?_⟩
  rw [integral_finsetSum _ (fun j hj => (loc j hj).1)]
  apply (Finset.sum_le_sum (fun j hj => (loc j hj).2)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have ht := pair_overlap hk (show w = _ from rfl) H.hf H.nonneg
  rw [H.mass] at ht
  apply (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8/((L:ℝ)*w^3)))
    (mul_le_mul_of_nonneg_left (pair_overlap hk (show w = _ from rfl) H2.hd2
      (fun _ _ => sq_nonneg _)) (by positivity : 0 ≤ 8*w^2))).trans
  apply le_of_eq
  unfold w
  have lp : (0:ℝ) < L := by positivity
  field_simp
  ring

/-- All but the last adjacent pair contribute just the left cell. The
last pair contributes its full interval. -/
def slopeISE (X : Fin L → Ω → ℝ) (g : ℝ → ℝ) (k : ℕ) (ω : Ω) :=
  let w := 1/(k:ℝ)
  ∑ j ∈ Finset.range (k-1), loss g (j*w)
    (if j+2 = k then j*w+w+w else j*w+w) (slope X (j*w) w ω)

theorem slope_risk (hL : 0 < L) (S : Sample μ X f) (H : Density f g)
    (H2 : Second g d) {k : ℕ} (hk : 2 ≤ k) :
    Integrable (slopeISE X g k) μ ∧
    μ[slopeISE X g k] ≤ 16*(k:ℝ)^3/L + 16*(∫ x in (0:ℝ)..1, d x ^ 2)/(k:ℝ)^2 := by
  let w := 1/(k:ℝ)
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨hi,hb⟩ := budget_bound hL S H H2 hk
  have he (j : ℕ) (hj : j ∈ Finset.range (k-1)) : j*w+w+w ≤ 1 := by
    have hj' := Finset.mem_range.mp hj
    have hjk : (j:ℝ)+1+1 ≤ k := by exact_mod_cast (by omega : j+1+1 ≤ k)
    unfold w
    field_simp
    linarith
  let b := fun j : ℕ => if j+2 = k then j*w+w+w else j*w+w
  have ends (j : ℕ) : j*w ≤ b j ∧ b j ≤ j*w+w+w := by
    unfold b
    split <;> constructor <;> linarith
  have hdom (ω : Ω) : ‖slopeISE X g k ω‖ ≤ budget X f d k ω := by
    have hz : 0 ≤ slopeISE X g k ω :=
      Finset.sum_nonneg fun j _ => intervalIntegral.integral_nonneg (ends j).1
        (fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg hz]
    apply Finset.sum_le_sum
    intro j hj
    have h0 : 0 ≤ j*w := by positivity
    have hend := he j hj
    apply le_trans _ (pair_dominates H H2 h0 hw hend ω)
    let v := slope X (j*w) w ω
    have hle : j*w ≤ j*w+w+w := (ends j).1.trans (ends j).2
    have hv : IntervalIntegrable (fun x => (g x-v)^2) volume (j*w) (j*w+w+w) := by
      simp_rw [show ∀ x, (g x - v)^2 = g x^2 - 2*v*g x + v^2 by intro x; ring]
      exact ((subint H.hd2 h0 hle hend).sub
        ((subint H.hd h0 hle hend).const_mul _)).add intervalIntegrable_const
    exact integral_mono_interval le_rfl (ends j).1 (ends j).2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hv
  have hm (a b : ℝ) : Measurable (freq X a b) := by
    have hs : Measurable (hit a b) := measurable_const.indicator measurableSet_Ioc
    unfold freq avg
    exact (Finset.measurable_fun_sum _ (fun i _ => hs.comp (S.measurable i))).mul_const _
  have hme : Measurable (slopeISE X g k) := by
    unfold slopeISE
    dsimp only
    apply Finset.measurable_fun_sum
    intro j hj
    have h0 : 0 ≤ j*w := by positivity
    have hend := (ends j).2.trans (he j hj)
    have hl := loss_expand (subint H.hd h0 (ends j).1 hend)
      (subint H.hd2 h0 (ends j).1 hend)
    change Measurable (fun ω => loss g (j*w) (b j) (slope X (j*w) w ω))
    have ms : Measurable (slope X (j*w) w) :=
      ((hm _ _).sub (hm _ _)).div_const _
    simp_rw [hl]
    fun_prop
  have hint := hi.mono' hme.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  exact ⟨hint, (integral_mono hint hi fun ω =>
    (le_abs_self _).trans (hdom ω)).trans hb⟩

lemma intensity_sq (hd : 0 < δ) (h1 : δ ≤ 1) (hf : 0 ≤ F) :
    (intensity δ F D)^2 ≤ 1 + D^2/δ := by
  have hq : 0 < intensity δ F D := hd.trans_le (le_max_left _ _)
  rcases le_or_gt (intensity δ F D) 1 with hl|hl
  · nlinarith [div_nonneg (sq_nonneg D) hd.le]
  have ht : intensity δ F D = best (D^2/12) (F+δ) := by
    unfold intensity at *
    rcases le_total δ (best (D^2/12) (F+δ)) with h|h
    · exact max_eq_right h
    rw [max_eq_left h] at hl
    linarith
  have hc : intensity δ F D ^3 = 2*(D^2/12)/(F+δ) := by
    rw [ht, cube _ _ (by positivity) (by positivity)]
  have hb : intensity δ F D ^3 ≤ D^2/δ := by
    rw [hc]
    exact div_le_div₀ (sq_nonneg D) (by nlinarith [sq_nonneg D]) hd (by linarith)
  nlinarith [mul_nonneg (sq_nonneg (intensity δ F D)) (sub_nonneg.mpr hl.le)]

lemma shrink_penalty (hd : 0 < δ) (h1 : δ ≤ 1) (hf : 0 ≤ F) (b : ℝ) :
    |b-F| * intensity δ F D ≤ (b-F)^2/δ^2 + δ^2 + δ*D^2 := by
  have ht := mul_le_mul_of_nonneg_left (intensity_sq (D := D) hd h1 hf) (sq_nonneg δ)
  have he : δ^2*(1+D^2/δ) = δ^2+δ*D^2 := by field_simp
  rw [he] at ht
  apply le_trans _ (add_le_add_right ht ((b-F)^2/δ^2) |>.trans_eq (add_assoc _ _ _).symm)
  have hu := sq_nonneg (|b-F| / δ - δ*intensity δ F D)
  rw [sub_sq, div_pow, sq_abs, mul_pow, ← mul_assoc, mul_assoc 2,
    div_mul_cancel₀ _ hd.ne'] at hu
  linarith [div_nonneg (sq_nonneg (b-F)) (sq_nonneg δ),
    mul_nonneg (sq_nonneg δ) (sq_nonneg (intensity δ F D))]

namespace Refinement
variable {P : Grid} (A : Refinement P r h δ)
def heightLoss (A : Refinement P r h δ) (f : ℝ → ℝ) :=
  ∑ j ∈ Finset.range P.m, loss f (P.t j) (P.t (j+1)) (A.F j)

lemma mean_error {b v : ℝ} (hab : a < b) (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b) :
    (b-a)*((∫ x in a..b, f x)/(b-a)-v)^2 ≤ loss f a b v := by
  have hw := sub_pos.mpr hab
  have hc := centered hab hf hf2 (v*(b-a))
  rw [mul_div_cancel_right₀ _ hw.ne'] at hc
  rw [hc]
  apply le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _)
  apply le_of_eq
  field_simp
  ring

lemma slope_energy {b v η : ℝ} (hab : a < b) (hη : 0 < η)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) :
    (b-a)*v^2 ≤ (1+η)*(∫ x in a..b, g x ^ 2) + (1+1/η)*loss g a b v := by
  have hs : IntervalIntegrable (fun x => (g x-v)^2) volume a b := by
    simp_rw [show ∀ x, (g x-v)^2 = g x^2-2*v*g x+v^2 by intro x; ring]
    exact (hg2.sub (hg.const_mul _)).add intervalIntegrable_const
  have hpt (x : ℝ) (_ : x ∈ Set.Icc a b) :
      v^2 ≤ (1+η)*g x^2 + (1+1/η)*(g x-v)^2 := by
    field_simp
    nlinarith [sq_nonneg (η*g x + (g x-v))]
  have hv := integral_mono_on hab.le intervalIntegrable_const
    ((hg2.const_mul (1+η)).add (hs.const_mul _)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hg2.const_mul _) (hs.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hv
  exact hv

theorem mismatch_bound (hd : 0 < δ) (h1 : δ ≤ 1) (H : Density f g) :
    A.mismatch f ≤ A.heightLoss f / δ^2 + δ^2 +
      δ*(2*(∫ x in (0:ℝ)..1, g x ^ 2) + 2*A.slopeLoss g) := by
  have loc (j : ℕ) (hj : j ∈ Finset.range P.m) :
      P.width j * A.penalty f j ≤ loss f (P.t j) (P.t (j+1)) (A.F j)/δ^2 +
      P.width j*δ^2 + δ*(2*P.mass (fun x => g x^2) j + 2*A.residual g j) := by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨ha,hab,hb⟩ := P.ends j hj'
    have hme : P.width j*(mean (P := P) f j-A.F j)^2 ≤
        loss f (P.t j) (P.t (j+1)) (A.F j) :=
      mean_error hab (subint H.hf ha hab.le hb) (subint H.hf2 ha hab.le hb)
    have hse := slope_energy (v := A.D j) hab (show (0:ℝ) < 1 by norm_num)
      (subint H.hd ha hab.le hb) (subint H.hd2 ha hab.le hb)
    norm_num at hse
    have hv : P.width j*A.D j^2 ≤
        2*P.mass (fun x => g x^2) j + 2*A.residual g j := hse
    apply (mul_le_mul_of_nonneg_left
      (shrink_penalty (D := A.D j) hd h1 (A.nonneg j hj') (mean (P := P) f j))
      (P.pos hj').le).trans
    rw [mul_add, mul_add, ← mul_div_assoc, mul_left_comm (P.width j) δ]
    exact add_le_add (add_le_add_left (div_le_div_of_nonneg_right hme (sq_nonneg δ)) _)
      (mul_le_mul_of_nonneg_left hv hd.le)
  apply (Finset.sum_le_sum loc).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    P.widths, one_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, P.total H.hd2]
  exact le_rfl

/-- Integrated population cost for a competitor constant on each final cell. -/
def designCost (P : Grid) (f g : ℝ → ℝ) (u : ℕ → ℝ) :=
  ∑ j ∈ Finset.range P.m, cost (P.mass (fun x => g x^2) j / 12) (P.mass f j) (u j)

theorem proxy_bound (hd : 0 < δ) (H : Density f g)
    (u : ℕ → ℝ) {M : ℝ} (hu : ∀ j < P.m, δ ≤ u j ∧ u j ≤ M) :
    A.proxy u ≤ (1+δ)*designCost P f g u +
      (1+1/δ)/(12*δ^2)*A.slopeLoss g + A.heightLoss f/δ +
      δ*(M^2+M) := by
  have loc (j : ℕ) (hj : j ∈ Finset.range P.m) :
      P.width j * cost (A.D j^2/12) (A.F j+δ) (u j) ≤
        (1+δ)*cost (P.mass (fun x => g x^2) j/12) (P.mass f j) (u j) +
        (1+1/δ)/(12*δ^2)*A.residual g j +
        loss f (P.t j) (P.t (j+1)) (A.F j)/δ + P.width j*(δ*(M^2+M)) := by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨ha,hab,hb⟩ := P.ends j hj'
    obtain ⟨hlo,hhi⟩ := hu j hj'
    have hp := hd.trans_le hlo
    have hw := P.pos hj'
    have hm : 0 ≤ P.mass f j :=
      intervalIntegral.integral_nonneg hab.le fun x hx => H.nonneg x ⟨ha.trans hx.1,hx.2.trans hb⟩
    have hr : 0 ≤ A.residual g j :=
      intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
    have hv : P.width j * A.D j^2 ≤ (1+δ)*P.mass (fun x => g x^2) j +
        (1+1/δ)*A.residual g j :=
      slope_energy hab hd (subint H.hd ha hab.le hb) (subint H.hd2 ha hab.le hb)
    have hsq : P.width j*(P.mass f j/P.width j - A.F j)^2 ≤
        loss f (P.t j) (P.t (j+1)) (A.F j) :=
      mean_error hab (subint H.hf ha hab.le hb) (subint H.hf2 ha hab.le hb)
    have hden : P.width j * (A.D j^2/12/(u j)^2) ≤
        (1+δ)*(P.mass (fun x => g x^2) j/12/(u j)^2) +
        (1+1/δ)/(12*δ^2)*A.residual g j := by
      have h0 := div_le_div_of_nonneg_right hv (by positivity : 0 ≤ 12*(u j)^2)
      have h1 := div_le_div_of_nonneg_left
        (show 0 ≤ (1+1/δ)*A.residual g j by positivity) (by positivity : 0 < 12*δ^2)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hlo 2) (by norm_num))
      rw [add_div] at h0
      simp only [div_eq_mul_inv, mul_inv_rev] at h0 h1 ⊢
      linarith only [h0,h1]
    have hy (z : ℝ) : z*u j ≤ z^2/δ + δ*M^2 := by
      have h0 := pow_le_pow_left₀ hp.le hhi 2
      field_simp
      nlinarith [sq_nonneg (z-δ*u j), mul_le_mul_of_nonneg_left h0 (sq_nonneg δ),
        sq_nonneg z, sq_nonneg (δ*u j)]
    have hm' := mul_le_mul_of_nonneg_left (hy (A.F j - P.mass f j/P.width j)) hw.le
    rw [sub_sq_comm, mul_add, ← mul_div_assoc, ← mul_assoc, mul_sub,
      mul_div_cancel₀ _ hw.ne'] at hm'
    have hheight := div_le_div_of_nonneg_right hsq hd.le
    have he := mul_le_mul_of_nonneg_left hhi (mul_pos hw hd).le
    unfold cost
    linarith only [hm',hheight,hden,he,show 0 ≤ δ*P.mass f j*u j by positivity]
  apply (Finset.sum_le_sum loc).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, P.widths, one_mul]
  exact le_rfl

def charge (δ : ℝ) := (1+1/δ)/δ^2

def upper (δ base energy mesh M heightErr slopeErr : ℝ) :=
  (1+δ)*((1+δ)*base + (1+1/δ)/(12*δ^2)*slopeErr + heightErr/δ +
    δ*(M^2+M) + (heightErr/δ^2+δ^2 + δ*(2*energy+2*slopeErr)) + mesh) +
    charge δ*slopeErr

theorem conditional_bound (hr : 0 < r) (hh : 0 < h) (hd : 0 < δ) (h1 : δ ≤ 1)
    (H : Density f g) (hL : 0 < L) (S : Sample μ X f) (hn : r^3 = L)
    (u : ℕ → ℝ) {M : ℝ} (hu : ∀ j < P.m, δ ≤ u j ∧ u j ≤ M)
    {base U V : ℝ} (hc : designCost P f g u ≤ base)
    (hU : A.heightLoss f ≤ U) (hV : A.slopeLoss g ≤ V) :
    r^2 * μ[P.error X f] ≤
      upper δ base (∫ x in (0:ℝ)..1, g x ^ 2) (1/(r*h)) M U V := by
  apply (A.risk_upper hr hh hd H hd hL S hn u (fun j hj => (hu j hj).1)).trans
  have h₁ := A.proxy_bound hd H u hu
  have h₂ := A.mismatch_bound hd h1 H
  unfold upper charge
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_left
    apply add_le_add
    · apply h₁.trans
      gcongr
    · apply h₂.trans
      gcongr
  · gcongr

end Refinement

open Refinement

/-- Average over independent pilots. U and V may be any integrable
upper bounds on the two pilot losses. -/
theorem average_bound {Z U V : Ω → ℝ} {base E mesh M B C : ℝ}
    (hd : 0 < δ) (hZ : Integrable Z μ) (hi : Integrable U μ) (hj : Integrable V μ)
    (hU : μ[U] ≤ B) (hV : μ[V] ≤ C)
    (bound : ∀ᵐ ω ∂μ, Z ω ≤ upper δ base E mesh M (U ω) (V ω)) :
    μ[Z] ≤ upper δ base E mesh M B C := by
  let p := fun x y => upper δ base E mesh M x y
  let b := (1+δ)*(1/δ+1/δ^2)
  let c := (1+δ)*((1+1/δ)/(12*δ^2)+2*δ) + charge δ
  have hp (x y : ℝ) : p x y = p 0 0 + b*x + c*y := by
    unfold p upper b c
    ring
  have hz := (integrable_const (μ := μ) (p 0 0)).add (hi.const_mul b)
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c charge; positivity
  have hx : Z ≤ᵐ[μ] (fun ω => p 0 0 + b*U ω + c*V ω) := by
    filter_upwards [bound] with ω hw
    exact hw.trans_eq (hp _ _)
  apply (integral_mono_ae hZ (hz.add (hj.const_mul c)) hx).trans
  change (∫ ω, p 0 0 + b*U ω + c*V ω ∂μ) ≤ p B C
  rw [MeasureTheory.integral_add (f := fun ω => p 0 0+b*U ω) hz (hj.const_mul c),
    MeasureTheory.integral_add (integrable_const _) (hi.const_mul b),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const, probReal_univ, one_smul, hp B C]
  gcongr

open Filter Topology

/-- A fourth-power pilot MSE suffices for first-order efficiency. -/
theorem upper_limit {ε base mesh : ℕ → ℝ} {J E M B C : ℝ}
    (hp : ∀ n, 0 < ε n) (hd : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto base atTop (𝓝 J)) (hm : Tendsto mesh atTop (𝓝 0)) :
    Tendsto (fun n => upper (ε n) (base n) E (mesh n) M (B*ε n^4) (C*ε n^4))
      atTop (𝓝 J) := by
  let p := fun (x y z : ℝ) =>
    (1+x)*((1+x)*y + (x+1)*C*x/12 + B*x^3 +
      x*(M^2+M) + (B*x^2+x^2+x*(2*E+2*(C*x^4))) + z) + (x+1)*C*x
  have ht : Tendsto (fun n => p (ε n) (base n) (mesh n)) atTop (𝓝 (p 0 J 0)) := by
    have cont : Continuous (fun w : ℝ × ℝ × ℝ => p w.1 w.2.1 w.2.2) := by
      unfold p
      fun_prop
    have ht₁ : Tendsto (fun n => (ε n,base n,mesh n)) atTop (𝓝 ((0:ℝ),J,(0:ℝ))) :=
      hd.prodMk_nhds (hb.prodMk_nhds hm)
    have ht₂ := (cont.tendsto ((0:ℝ),J,(0:ℝ))).comp ht₁
    exact ht₂
  have he : p 0 J 0 = J := by unfold p; ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards with n
  have hn := hp n
  unfold p Refinement.upper charge
  field_simp

end
end Phorograms.Pilot
