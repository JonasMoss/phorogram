module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-! A fixed signed winning site and ordinate, as in cart-walls.md.
The input measures are the two side laws restricted by all upper tests.
Their product law is a hypothesis of this calculation. No Gaussian
disintegration, quadrature accuracy or contact limit is asserted here. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.WallStep

open MeasureTheory Set

/-- With the incoming law restricted to inherited tests, summing
the masses assigned to individual signed winners recovers that law's
entire mass. A measurable tie rule is allowed. -/
theorem sum_sites {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (winner : X → ι)
    (hw : ∀ t, MeasurableSet (winner ⁻¹' {t})) :
    (∑ t, μ.real (winner ⁻¹' {t})) = μ.real univ := by
  simpa using sum_measureReal_preimage_singleton (μ := μ) (f := winner)
    Finset.univ (fun t _ => hw t)

section Product

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν]

/-- The incoming mass at the pin includes both upper tests even if
one or both child scores are discarded. -/
theorem mass : (μ.prod ν).real univ = μ.real univ * ν.real univ := by
  simpa using measureReal_prod_prod (μ := μ) (ν := ν) univ univ

/-- Lower passage at level -y includes the pinned contrast m itself.
Here l and r give the largest negative contrasts on the two sides. -/
theorem passage (l : X → ℝ) (r : Y → ℝ) (m y : ℝ) :
    (μ.prod ν).real {p | max (-m) (max (l p.1) (r p.2)) ≤ y} =
      if -m ≤ y then μ.real {x | l x ≤ y} * ν.real {x | r x ≤ y} else 0 := by
  split
  next h =>
    rw [← measureReal_prod_prod]
    congr 1
    ext p
    simp [max_le_iff, h]
  next h => simp [max_le_iff, h]

variable {μ ν} [IsFiniteMeasure μ] {v : X × Y → ℝ}

omit [IsFiniteMeasure ν] [IsFiniteMeasure μ] in
/-- A null tie event lets weak passage at m replace strict agreement. -/
theorem agreement {m : ℝ} (h : ∀ᵐ p ∂μ.prod ν, v p ≠ m) :
    (μ.prod ν).real {p | v p < m} = (μ.prod ν).real {p | v p ≤ m} := by
  apply measureReal_congr
  filter_upwards [h] with p hp
  exact lt_iff_le_and_ne.trans (and_iff_left hp)

/-- For a nonpositive signed maximum the score stops. The boundary
v = τ pays a² and so belongs to the subtracted passage mass. -/
theorem stop (hv : Measurable v) (b a τ : ℝ) :
    (∫ p, if τ < v p then b else a^2 ∂μ.prod ν) =
      b * (μ.real univ * ν.real univ) - (b-a^2) * (μ.prod ν).real {p | v p ≤ τ} := by
  have hs := measurableSet_le hv (measurable_const (a := τ))
  have e : (fun p => if τ < v p then b else a^2) =
      fun p => b - {p | v p ≤ τ}.indicator (fun _ => b-a^2) p := by
    ext p
    by_cases h : v p ≤ τ
    · simp [indicator, h, h.not_gt]
    · simp [indicator, h, not_le.mp h]
  rw [e, integral_sub (integrable_const _) ((integrable_const _).indicator hs),
    integral_const, integral_indicator_const _ hs, mass, smul_eq_mul, smul_eq_mul]
  ring

/-- Numerator for a positive signed winner. The mass M uses strict
agreement, and H uses weak passage at max m τ. Only the child numerators
NL and NR may be zeroed to implement a history cutoff. -/
def step (g z M H DL DR NL NR : ℝ) : ℝ :=
  min g (z^2) * M + g * (DL*DR-H) + NL*DR + DL*NR

/-- Integrate the two disjoint charges and both retained child scores.
Using a strict first test also handles atoms at v = m. -/
theorem descend (hv : Measurable v) {L : X → ℝ} {R : Y → ℝ}
    (hl : Integrable L μ) (hr : Integrable R ν) (g z m τ : ℝ) :
    (∫ p, (if v p < m then min g (z^2) else 0) +
        (if max m τ < v p then g else 0) + L p.1 + R p.2 ∂μ.prod ν) =
      step g z ((μ.prod ν).real {p | v p < m}) ((μ.prod ν).real {p | v p ≤ max m τ})
        (μ.real univ) (ν.real univ) (∫ x, L x ∂μ) (∫ y, R y ∂ν) := by
  have hs := measurableSet_lt hv (measurable_const (a := m))
  have ht := measurableSet_le hv (measurable_const (a := max m τ))
  have h₁ := (integrable_const (μ := μ.prod ν) (min g (z^2))).indicator hs
  have h₂ := (integrable_const (μ := μ.prod ν) g).indicator ht.compl
  have e : (fun p => if max m τ < v p then g else 0) =
      {p | v p ≤ max m τ}ᶜ.indicator (fun _ => g) := by
    ext p
    simp [indicator]
  have e' : (fun p => if v p < m then min g (z^2) else 0) =
      {p | v p < m}.indicator (fun _ => min g (z^2)) := by
    ext p
    simp [indicator]
  simp_rw [congrFun e, congrFun e']
  rw [integral_add ((h₁.fun_add h₂).fun_add (hl.comp_fst ν)) (hr.comp_snd μ),
    integral_add (h₁.fun_add h₂) (hl.comp_fst ν), integral_add h₁ h₂,
    integral_indicator_const _ hs, integral_indicator_const _ ht.compl,
    measureReal_compl ht, mass, integral_fun_fst, integral_fun_snd]
  simp only [smul_eq_mul, step]
  ring

end Product

/-- Exact loss at a retained positive split. The primed numerators
can include losses passed up from deeper levels. -/
theorem prune (g z M H DL DR NL NR NL' NR' : ℝ) :
    step g z M H DL DR NL NR - step g z M H DL DR NL' NR' =
      (NL-NL')*DR + DL*(NR-NR') := by
  unfold step
  ring

/-- At a stopped node increase total mass and decrease passage mass
to obtain an upper bound. Reverse the roles for a lower bound. -/
theorem stop_mono {b a P P' T T' : ℝ} (ha : a^2 ≤ b) (hp : P ≤ P') (ht : T' ≤ T) :
    b*P - (b-a^2)*T ≤ b*P' - (b-a^2)*T' :=
  sub_le_sub (mul_le_mul_of_nonneg_left hp ((sq_nonneg _).trans ha))
    (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha))

/-- For a positive split H has the opposite order to the other inputs.
No positivity of the approximate crossing difference is required. -/
theorem step_mono {g z M H DL DR NL NR M' H' DL' DR' NL' NR' : ℝ}
    (hg : 0 ≤ g) (hm : M ≤ M') (hh : H' ≤ H)
    (hdl : 0 ≤ DL) (hdr : 0 ≤ DR) (hnl : 0 ≤ NL) (hnr : 0 ≤ NR)
    (hl : DL ≤ DL') (hr : DR ≤ DR') (hu : NL ≤ NL') (hv : NR ≤ NR') :
    step g z M H DL DR NL NR ≤ step g z M' H' DL' DR' NL' NR' := by
  unfold step
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hm (le_min hg (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul hl hr hdr (hdl.trans hl)) hh) hg))
    (mul_le_mul hu hr hdr (hnl.trans hu))) (mul_le_mul hl hv hnr (hdl.trans hl))

section Walls

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {C A : Set X} {f : X → ℝ} {U b : ℝ}

/-- C is the event for the tighter wall, A is the unknown true event,
and U can be the mass under a looser wall. Apply nonnegativity to the
score and to its unused bias to bound the conditional mean on A. -/
theorem bracket (hf : Integrable f μ) (hb : ∀ x, f x ∈ Icc 0 b)
    (hsub : C ⊆ A) (ha : 0 < μ.real A) (hu : μ.real A ≤ U) :
    (∫ x in C, f x ∂μ) / U ≤ (∫ x in A, f x ∂μ) / μ.real A ∧
    (∫ x in A, f x ∂μ) / μ.real A ≤
      ((∫ x in C, f x ∂μ) + b*(U-μ.real C)) / U := by
  have lower : ∀ g : X → ℝ, Integrable g μ → (∀ x, 0 ≤ g x) →
      (∫ x in C, g x ∂μ) / U ≤ (∫ x in A, g x ∂μ) / μ.real A := by
    intro g hg hn
    apply (div_le_div_of_nonneg_left (integral_nonneg hn) ha hu).trans
    apply div_le_div_of_nonneg_right _ ha.le
    exact setIntegral_mono_set hg.integrableOn (ae_of_all _ hn) (ae_of_all _ hsub)
  refine ⟨lower f hf (fun x => (hb x).1), ?_⟩
  have h := lower (fun x => b - f x) ((integrable_const b).sub hf)
    (fun x => sub_nonneg.mpr (hb x).2)
  rw [integral_sub (integrable_const _) hf.integrableOn,
    integral_sub (integrable_const _) hf.integrableOn, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, div_le_div_iff₀ (ha.trans_le hu) ha] at h
  rw [div_le_div_iff₀ ha (ha.trans_le hu)]
  linarith only [h]

/-- Two histories can change both the accepted paths and the score.
The common event C need not have positive mass. On C, charge the
absolute difference of the two numerators. Outside C, charge full bias
for the missing fraction of the enclosing mass U. -/
theorem replacement {B : Set X} {g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfb : ∀ x, f x ∈ Icc 0 b) (hgb : ∀ x, g x ∈ Icc 0 b)
    (hca : C ⊆ A) (hcb : C ⊆ B) (ha : 0 < μ.real A) (hb : 0 < μ.real B)
    (hua : μ.real A ≤ U) (hub : μ.real B ≤ U) :
    |(∫ x in A, f x ∂μ) / μ.real A - (∫ x in B, g x ∂μ) / μ.real B| ≤
      (|(∫ x in C, f x ∂μ) - (∫ x in C, g x ∂μ)| + b*(U-μ.real C)) / U := by
  obtain ⟨fl, fu⟩ := bracket hf hfb hca ha hua
  obtain ⟨gl, gu⟩ := bracket hg hgb hcb hb hub
  have hu := (ha.trans_le hua).le
  have e (t : ℝ) : |t| / U = |t / U| := by rw [abs_div, abs_of_nonneg hu]
  rw [abs_le, add_div, e, sub_div]
  rw [add_div] at fu gu
  constructor
  · linarith only [fl, gu, neg_le_abs ((∫ x in C, f x ∂μ)/U - (∫ x in C, g x ∂μ)/U)]
  · linarith only [fu, gl, le_abs_self ((∫ x in C, f x ∂μ)/U - (∫ x in C, g x ∂μ)/U)]

end Walls

/-- On a segment with a fixed set of active walls, A and B give their
endpoint values and F their values at relative time t. Parabolic bounds
around each chord imply piecewise linear bounds around the chord of the
minima. The extra upper term pays for a change of minimizing wall.
For a segment of length h and second derivatives in [-d,1], use
E = h²/2 and H = d*h²/2. The individual chord estimates are inputs. -/
theorem envelope {ι : Type*} (A B F : ι → ℝ) {u v w t E H gap : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (he : 0 ≤ E) (hh : 0 ≤ H)
    (ha : ∀ i, u ≤ A i) (hb : ∀ i, v ≤ B i)
    (hl : ∃ i, A i = u ∧ B i ≤ v + gap)
    (hr : ∃ i, B i = v ∧ A i ≤ u + gap)
    (hw : IsLeast (Set.range F) w)
    (hf : ∀ i, F i ∈ Icc ((1-t)*A i + t*B i - E*(t*(1-t)))
                          ((1-t)*A i + t*B i + H*(t*(1-t)))) :
    w ∈ Icc ((1-t)*u + t*v - E*min t (1-t))
            ((1-t)*u + t*v + (H+gap)*min t (1-t)) := by
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  have hp : t*(1-t) ≤ min t (1-t) :=
    le_min (mul_le_of_le_one_right ht0 (sub_le_self _ ht0))
      (mul_le_of_le_one_left ht1 ht.2)
  constructor
  · obtain ⟨i, hi⟩ := hw.1
    have h1 := mul_le_mul_of_nonneg_left (ha i) ht1
    have h2 := mul_le_mul_of_nonneg_left (hb i) ht0
    linarith only [hi, h1, h2, (hf i).1, mul_le_mul_of_nonneg_left hp he]
  · have h := mul_le_mul_of_nonneg_left hp hh
    rcases le_total t (1-t) with hle | hle
    · rw [min_eq_left hle] at h ⊢
      obtain ⟨i, hi, hj⟩ := hl
      have hu := (hw.2 (Set.mem_range_self i)).trans (hf i).2
      rw [hi] at hu
      linarith only [hu, h, mul_le_mul_of_nonneg_left hj ht0]
    · rw [min_eq_right hle] at h ⊢
      obtain ⟨i, hi, hj⟩ := hr
      have hu := (hw.2 (Set.mem_range_self i)).trans (hf i).2
      rw [hi] at hu
      linarith only [hu, h, mul_le_mul_of_nonneg_left hj ht1]

/-- Complete the square in the reflected Gaussian bound. Here u is the
sum of endpoint gaps, d the absolute change of the wall and R the radius
used in the complex derivative estimate. -/
theorem reflection_exponent (u d R : ℝ) :
    -(u-d)^2/2 + (u+d)*R + R^2/2 ≤ R^2 + 2*d*R := by
  linarith only [sq_nonneg (u-d-R)]

/-- Replace the integrations at successive interior knots by quadrature.
The single replacement bound, including both surrounding masses, and
the omitted tail are analytic inputs. -/
theorem passage_error (f : ℕ → ℝ) (n : ℕ) {exact err tail : ℝ}
    (ht : |f 0 - exact| ≤ tail)
    (hs : ∀ i < n, |f (i+1) - f i| ≤ err) :
    |f n - exact| ≤ n * err + tail := by
  have h : |f n - f 0| ≤ n * err := by
    rw [← Finset.sum_range_sub f]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range n)
      (fun i hi => hs i (Finset.mem_range.mp hi))
  exact (abs_sub_le _ (f 0) _).trans (add_le_add h ht)

/-- Repeated conditional upper bounds on equally spaced strip tests.
No independence is required. -/
theorem strip_tests (p : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (hs : ∀ i < n, p (i+1) ≤ p i * c) : p n ≤ p 0 * c^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact (hs n (Nat.lt_succ_self _)).trans
      (mul_le_mul_of_nonneg_right (ih fun i hi => hs i (by omega)) hc)

/-- D is incoming contact mass and A adds the zero-height ceiling.
S also imposes the competing lower wall. The payment interval covers
the contribution of nonpositive maxima to the unconditional mean
under the incoming contact law, in raw cost units. -/
theorem sign_payment {D A S dl du al au ε b : ℝ}
    (hd : D ∈ Icc dl du) (ha : A ∈ Icc al au)
    (hd0 : 0 < dl) (ha0 : 0 ≤ al) (hb : 0 ≤ b)
    (hs : S / D ∈ Icc 0 ε) :
    (1 - A / D ∈ Icc (1 - au / dl) (1 - al / du)) ∧
    (b*A - 7*b*S/16)/D ∈ Icc (b*(al/du - 7*ε/16)) (b*(au/dl)) := by
  have hp := hd0.trans_le hd.1
  have hl := div_le_div₀ (ha0.trans ha.1) ha.1 hp hd.2
  have hu := div_le_div₀ ((ha0.trans ha.1).trans ha.2) ha.2 hd0 hd.1
  refine ⟨⟨sub_le_sub_left hu _, sub_le_sub_left hl _⟩, ?_⟩
  rw [show (b*A - 7*b*S/16)/D = b*(A/D - 7*(S/D)/16) by ring]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hl, hs.2]) hb,
         mul_le_mul_of_nonneg_left (by linarith only [hu, hs.1]) hb⟩

/-- Mixed passage forces a winner in the designated region if the
smaller height bound fails. No assumption of a unique winner is needed. -/
theorem winner_region {ι : Type*} {z : ι → ℝ} {a b : ℝ} {s : Set ι} {t : ι}
    (hw : ∀ i, z i ≤ z t)
    (hin : ∀ i ∈ s, z i ≤ b) (hout : ∀ i ∉ s, z i ≤ a)
    (hex : ¬ ∀ i, z i ≤ a) : t ∈ s ∧ z t ∈ Ioc a b := by
  have h : a < z t := lt_of_not_ge fun he => hex fun i => (hw i).trans he
  have ht : t ∈ s := Classical.byContradiction fun hn => h.not_ge (hout t hn)
  exact ⟨ht,h,hin t ht⟩

/-- Take a lower bound on the mixed mass and an upper bound on the
subtracted mass. The latter can include paths outside the mixed event. -/
theorem winner_mass {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {mixed subtracted target : Set X} {lo hi : ℝ}
    (h : mixed \ subtracted ⊆ target)
    (hl : lo ≤ μ.real mixed) (hu : μ.real subtracted ≤ hi) :
    max 0 (lo-hi) ≤ μ.real target := by
  have hs : mixed ⊆ target ∪ subtracted := by
    intro x hx
    by_cases hx' : x ∈ subtracted
    · exact Or.inr hx'
    · exact Or.inl (h ⟨hx,hx'⟩)
  have ht := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
  exact max_le measureReal_nonneg (by linarith)

/-- The child contrast numerator at x equals the parent's numerator
there minus the chord through the selected parent pin at k. Coordinates
run from the same endpoint for both intervals. -/
theorem child_chord (W P x k l : ℝ) (hk : 0 < k) :
    W - x/k*P + x*(k-x)/2 =
      W + x*(l-x)/2 - x/k*(P+k*(l-k)/2) := by
  field_simp
  ring

/-- A nonnegative pin bounds the child from above and lets a lower
test transfer back to the original path. Here c is the pin contribution,
V the original numerator and r the child's bridge radius. -/
theorem child_strip {V c r M u : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (hu : V ≤ u) (hm : u ≤ M*r) (hl : -M ≤ (V-c)/r) :
    (V-c)/r ≤ M ∧ -M*r ≤ V := by
  rw [le_div_iff₀ hr] at hl
  exact ⟨(div_le_iff₀ hr).2 (by linarith), by linarith⟩

/-- With length at most 27/16, a short side of fraction s ≤ 3/8
must be forced. On full gain this ensures a payment of at least
37/64 of the bias, including forced tips. -/
theorem child_credit {s l tips : ℝ} (hs : s ∈ Icc (1/4 : ℝ) (1/2))
    (hl : l ≤ 27/16) (ht : 0 ≤ tips) (hf : s*l ≤ 67/100 → s^3 ≤ tips) :
    37/64 ≤ 3*s*(1-s) + tips := by
  by_cases h : s ≤ 3/8
  · have hf' := hf (by
      have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ s by linarith [hs.1])
      linarith)
    have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1-s by linarith [hs.2])
      (show 1-s ≤ 3/4 by linarith [hs.1]) 3
    linarith
  · nlinarith [mul_nonneg (show 0 ≤ s-3/8 by linarith)
      (show 0 ≤ 1/2-s by linarith [hs.2])]

/-- A weighted sum of cell masses can be priced using nested tail
masses. Set the tail after the last cell to zero. -/
theorem tail_price (p value : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), value i * (p i - p (i+1))) =
      value 0 * p 0 + (∑ i ∈ Finset.range n, (value (i+1)-value i)*p (i+1)) -
        value n * p (n+1) := by
  induction n with
  | zero => simp [mul_sub]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := n)]
    ring

/-- A finite witness need only certify the larger payment on its event.
The first term may be negative and is independent of the witness test. -/
theorem witness_price {E : Prop} [Decidable E] {q f g : ℝ}
    (hfloor : f ≤ q) (hbonus : E → g ≤ q) (p : ℝ) :
    min f (g - p) + (if E then p else 0) ≤ q := by
  by_cases h : E
  · rw [ite_eq_left h]
    linarith only [min_le_right f (g-p), hbonus h]
  · rw [ite_eq_right h, add_zero]
    exact (min_le_left _ _).trans hfloor

/-- A uniform bonus above the actual floor, independent of the chosen
price. This compares the two payments on each realization. -/
theorem witness_gain {E : Prop} [Decidable E] {q f g u l : ℝ}
    (hfloor : f ≤ q) (hbonus : E → g ≤ q) (hu : f ≤ u) (hl : l ≤ g) :
    (if E then max 0 (l - u) else 0) ≤ q - f := by
  by_cases h : E
  · rw [ite_eq_left h]
    exact max_le (sub_nonneg.mpr hfloor) (sub_le_sub (hl.trans (hbonus h)) hu)
  · rw [ite_eq_right h]
    exact sub_nonneg.mpr hfloor

/-- On a positive band above the threshold, both ideal and floor use the
same signal S. Lower it to s in the difference and check two endpoints. -/
theorem witness_bonus {s S a m c : ℝ} (hs : s ≤ S)
    (ha : 0 ≤ a) (hm : m ∈ Icc a c) :
    max 0 (min (a*(2*s-a)) (c*(2*s-c))) ≤ S^2 - min (S^2) ((m-S)^2) := by
  have h : min (a*(2*s-a)) (c*(2*s-c)) ≤ m*(2*s-m) := by
    rcases le_total (a+m) (2*s) with hl | hr
    · refine (min_le_left _ _).trans ?_
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hl)]
    · refine (min_le_right _ _).trans ?_
      have hc : 2*s ≤ c+m := by linarith [hm.1, hm.2]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr hc)]
  apply max_le (sub_nonneg.mpr (min_le_left _ _))
  exact h.trans (by
    nlinarith only [min_le_right (S^2) ((m-S)^2),
      mul_nonneg (ha.trans hm.1) (sub_nonneg.mpr hs)])

/-- A and C are nested height caps. N means that all knot tests miss
the competing peak. The same N must be used at both heights. -/
theorem witness_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {A C N : Set X} (h : A ⊆ C)
    (ha : MeasurableSet A) (hn : MeasurableSet N) :
    μ.real ((C \ A) \ N) =
      (μ.real C - μ.real A) - (μ.real (C ∩ N) - μ.real (A ∩ N)) := by
  have hs : A ∩ N ⊆ C ∩ N := fun _ hx => ⟨h hx.1, hx.2⟩
  have he : (C \ A) ∩ N = (C ∩ N) \ (A ∩ N) := by ext x; simp; tauto
  have hm := measureReal_inter_add_sdiff (μ := μ) (s := C \ A) hn
  rw [he, measureReal_sdiff hs (ha.inter hn), measureReal_sdiff h ha] at hm
  linarith

/-- A price p where the slopes of a finite band lower bound straddle
zero maximizes that bound. A tied layer can take either slope. -/
theorem witness_optimal {ι : Type*} [Fintype ι]
    (w f g r : ι → ℝ) {p z : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, r i ∈ Icc (0:ℝ) 1)
    (hl : ∀ i, g i - f i < p → r i = 1)
    (hu : ∀ i, p < g i - f i → r i = 0)
    (hz : ∑ i, w i * r i = z) (t : ℝ) :
    (∑ i, w i * min (f i) (g i - t)) + t*z ≤
      (∑ i, w i * min (f i) (g i - p)) + p*z := by
  have h (i : ι) : min (f i) (g i - t) ≤
      min (f i) (g i - p) + (p-t)*r i := by
    rcases lt_trichotomy (g i - f i) p with h | h | h
    · rw [hl i h, min_eq_right (show g i - p ≤ f i by linarith)]
      linarith only [min_le_right (f i) (g i - t)]
    · rw [min_eq_left (show f i ≤ g i - p by linarith)]
      rcases le_total t p with htp | hpt
      · exact (min_le_left _ _).trans (le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.mpr htp) (hr i).1))
      · have hm := mul_nonneg (sub_nonneg.mpr hpt) (sub_nonneg.mpr (hr i).2)
        linarith only [hm, h, min_le_right (f i) (g i - t)]
    · rw [hu i h, mul_zero, add_zero, min_eq_left (show f i ≤ g i - p by linarith)]
      exact min_le_left _ _
  have hk (i : ι) : w i * min (f i) (g i - t) ≤
      w i * min (f i) (g i - p) + (p-t)*(w i*r i) := by
    convert mul_le_mul_of_nonneg_left (h i) (hw i) using 1
    ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hk i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz] at hsum
  linarith

/-- At a positive signed cut, the two square roots in the chord
residual satisfy R² − (1−x)² r² = x(1−x). Here x is measured inward
from the cut, r = √(1−p), and the search covers the first quarter. -/
theorem cut_line {m A x r R y : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ A) (hr : 0 < r)
    (hx : x ∈ Icc (0 : ℝ) (1/4)) (hid : R^2 - ((1-x)*r)^2 = x*(1-x))
    (hy : y ≤ 2*m*(R-(1-x)*r) - 4*A*x*(1-x)) :
    y ≤ 4*x*(m/(4*r) - 3*A/4) := by
  have hp : 0 < 1-x := by linarith [hx.2]
  have hgap : 2*r*(R-(1-x)*r) ≤ x := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hid, sq_nonneg (R-(1-x)*r)]
  have hh : 2*m*(R-(1-x)*r) ≤ 4*x*(m/(4*r)) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hgap hm]
  have h := mul_nonneg (mul_nonneg ha hx.1) (sub_nonneg.mpr hx.2)
  linarith

/-- The convex upper wall at the old endpoint is below its quarter
chord. W is the residual there at time u/4 and P the value at the cut. -/
theorem outer_line {W U P u s y : ℝ} (hs : 0 < s) (hw : W ≤ u*U)
    (hy : y = 2*(W-u*P/4)/s) :
    y ≤ u*(2*U/s-P/(2*s)) := by
  rw [hy]
  field_simp
  linarith

/-- The full bonus applies above the moving threshold t. The smaller
bonus applies above a fixed threshold a, with zero bonus elsewhere. -/
def peakStep (S a t full small : ℝ) : ℝ :=
  if t < S then full else if a < S then small else 0

/-- As the path rises, S decreases and the threshold t increases.
This checks monotonicity of the whole payment, including band changes. -/
theorem peakStep_mono {S S' a t t' f f' p p' : ℝ} (hs : S' ≤ S)
    (ht : t ≤ t') (hf : f' ≤ f) (hp : p' ≤ p) (hz : 0 ≤ p) (hl : p ≤ f) :
    peakStep S' a t' f' p' ≤ peakStep S a t f p := by
  unfold peakStep
  split_ifs <;> linarith

/-- The bonus is covered by the local score plus the assigned child
costs P. B is their baseline, F the full target and p the smaller bonus.
On agreement in a negative band z ≤ w. A zero p needs no noise test. -/
theorem peakStep_le {S a t A m v τ B F P p g z w : ℝ}
    (hs : a < S → S-A ≤ v) (ha : A+τ ≤ a) (ht : max a (A+m) ≤ t)
    (htie : v ≠ m) (hb : B ≤ P) (hp : p ≤ F-B)
    (hsmall : p ≤ 0 ∨ (z ≤ w ∧ w ≤ 0 ∧ p ≤ w^2 ∧ p ≤ g))
    (hfull : max m τ < v → F ≤ P)
    (hagree : τ < v → v < m → B + min g (z^2) ≤ P) :
    B + peakStep S a t (F-B) p ≤ P := by
  have ha' := (le_max_left a (A+m)).trans ht
  have hm := (le_max_right a (A+m)).trans ht
  unfold peakStep
  split
  next h =>
    have hv := hs (ha'.trans_lt h)
    have hf := hfull (max_lt (by linarith) (by linarith))
    linarith
  split
  next h =>
    have hv : τ < v := by linarith [hs h]
    rcases lt_or_gt_of_ne htie with he | he
    · rcases hsmall with hz | ⟨hzw,hw,hp',hg⟩
      · linarith
      · have hsq : w^2 ≤ z^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hzw) (neg_nonneg.mpr hw)]
        exact (add_le_add_right (le_min hg (hp'.trans hsq)) B).trans (hagree hv he)
    · linarith [hfull (max_lt he hv)]
  simpa using hb

/-- A high maximum forces a large positive noise on agreement. -/
theorem escape_noise {A a m z w : ℝ} (ha : A ≤ a)
    (hm : 0.866*A+w < m) (hz : m ≤ A+z) (hw : 0 ≤ w-0.134*a) :
    (w-0.134*a)^2 ≤ z^2 := by
  exact pow_le_pow_left₀ hw (by linarith) 2

/-- Inside a cap use its conditional lower expectation c, and outside
use the pointwise escape payment e. No lower bound on the cap mass
is required. -/
theorem cap_credit {p c e a b : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (ha : p*c ≤ a) (hb : (1-p)*e ≤ b) : min c e ≤ a+b := by
  have h := mul_le_mul_of_nonneg_left (min_le_left c e) hp.1
  have k := mul_le_mul_of_nonneg_left (min_le_right c e) (sub_nonneg.mpr hp.2)
  linarith

/-! See oracle/notes/cart-walls.md, "Winning heights between ordered walls".
All comparisons here are at a fixed winning location. The Gaussian
likelihood inequalities for the two side kernels are inputs. -/

/-- Both sides of a pin preserve the same cross-product comparison. -/
theorem height_product {a b c d A B C D : ℝ}
    (h : a*d ≤ b*c) (k : A*D ≤ B*C) (hp : 0 ≤ A*D) (hq : 0 ≤ b*c) :
    a*A*(d*D) ≤ b*B*(c*C) := by
  linarith [mul_le_mul h k hp hq]

/-- Aggregate a likelihood ratio comparison over disjoint ordered bands.
The cross-product form does not require a positive lower mass. -/
theorem height_bands {ι : Type*} (s t : Finset ι) (g b : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ t, b i * g j ≤ g i * b j) :
    (∑ i ∈ s, b i)*(∑ j ∈ t, g j) ≤ (∑ i ∈ s, g i)*(∑ j ∈ t, b j) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => h i hi j hj

/-- Within one height band, reweighting towards smaller heights decreases
the average of an increasing probability of avoiding a negative switch. -/
theorem height_passage {ι : Type*} [LinearOrder ι] (s : Finset ι) (g b v : ι → ℝ)
    (hr : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → b i * g j ≤ g i * b j)
    (hv : MonotoneOn v (s : Set ι)) :
    (∑ i ∈ s, g i*v i)*(∑ j ∈ s, b j) ≤ (∑ i ∈ s, g i)*(∑ j ∈ s, b j*v j) := by
  have pair (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      g i*v i*b j + g j*v j*b i ≤ g i*(b j*v j) + g j*(b i*v i) := by
    rcases le_total i j with h|h
    · linarith [mul_nonneg (sub_nonneg.mpr (hr i hi j hj h))
        (sub_nonneg.mpr (hv hi hj h))]
    · linarith [mul_nonneg (sub_nonneg.mpr (hr j hj i hi h))
        (sub_nonneg.mpr (hv hj hi h))]
  have h := Finset.sum_le_sum (s := s) fun i hi =>
    Finset.sum_le_sum (s := s) fun j hj => pair i j hi hj
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith

/-- Select the less expensive endpoint for the multiplier of a signed
continuation value. -/
theorem height_min {x y r : ℝ} (hx : 0 ≤ x) (lo : r*x ≤ y) (hi : y ≤ x) (v : ℝ) :
    x*min v (r*v) ≤ y*v := by
  rcases le_total 0 v with h|h
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hx).trans (by
      linarith [mul_le_mul_of_nonneg_right lo h])
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hx).trans
      (mul_le_mul_of_nonpos_right hi h)

/-- A backward pass certifies a lower sum even when some bands have
negative surplus. x is the unknown mass divided by the loose mass.
w includes the loose mass, and V n is zero beyond the last band. -/
theorem height_fold (n : ℕ) (x r w V : ℕ → ℝ)
    (hx : ∀ i < n, 0 ≤ x i)
    (lo : ∀ i < n, r i * x i ≤ x (i+1)) (hi : ∀ i < n, x (i+1) ≤ x i)
    (hend : V n = 0)
    (step : ∀ i < n, V i ≤ w i + min (V (i+1)) (r i * V (i+1))) :
    x 0 * V 0 ≤ ∑ i ∈ Finset.range n, x i * w i := by
  let f := fun i => x i * V i
  have h : (∑ i ∈ Finset.range n, (f (i+1) - f i)) ≥
      ∑ i ∈ Finset.range n, -(x i * w i) := by
    apply Finset.sum_le_sum
    intro i hm
    have he := Finset.mem_range.mp hm
    dsimp [f]
    linarith [height_min (hx i he) (lo i he) (hi i he) (V (i+1)),
      mul_le_mul_of_nonneg_left (step i he) (hx i he)]
  rw [Finset.sum_range_sub, Finset.sum_neg_distrib] at h
  simp only [f, hend, mul_zero] at h
  linarith

/-- Necessary upper bounds in the pointwise relaxation of cart-walls.md.
The prices are for the designated two-line states at lengths 16 * 2^n.
The two hypotheses come from adversarial walls in the paper argument. -/
theorem pointwise_limit (V : ℕ → ℝ) (base : V 0 ≤ 11.30)
    (step : ∀ n, V (n + 1) ≤ 2 * V n + 1.27) (n : ℕ) :
    V n + 1.27 ≤ 12.57 * 2 ^ n := by
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    rw [pow_succ]
    linarith [step n]

/-- Even including one common unit at the root, the stated relaxation
cannot certify the desired lower bound along this sequence. -/
theorem pointwise_normalized {v L : ℝ} (hv : 0 ≤ v)
    (hL : L ≤ 3.635) (n : ℕ) (h : v + 1.27 ≤ 12.57 * 2 ^ n) :
    L * (v + 1) < 2.856 * (16 * 2 ^ n) := by
  have hp : (0:ℝ) < 2 ^ n := by positivity
  linarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ v + 1 by linarith)]

/-- In a height band the loose upper masses only need a common lower
bound on the preceding loose mass. See cart-walls.md, 'One bound across
all winning locations'. The likelihood inequality is a hypothesis. -/
theorem location_band {ι : Type*} (s : Finset ι) (g b d : ι → ℝ)
    {P D v w : ℝ} (hP : 0 ≤ P) (hD : 0 < D)
    (hg : ∀ i ∈ s, 0 ≤ g i)
    (mass : ∀ i ∈ s, D * g i ≤ P * b i)
    (price : 0 ≤ D * (v-w) + ∑ i ∈ s, b i * min 0 (d i-w)) :
    (P + ∑ i ∈ s, g i) * w ≤ P*v + ∑ i ∈ s, g i * d i := by
  have hterm : ∀ i ∈ s, P * (b i * min 0 (d i-w)) ≤ D * (g i * (d i-w)) := by
    intro i hi
    rw [← mul_assoc, ← mul_assoc]
    rcases le_total 0 (d i-w) with h|h
    · rw [min_eq_left h, mul_zero]
      exact mul_nonneg (mul_nonneg hD.le (hg i hi)) h
    · rw [min_eq_right h]
      exact mul_le_mul_of_nonpos_right (mass i hi) h
  have hh := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hh
  simp only [mul_sub (g _) _ _, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
  apply le_of_mul_le_mul_left _ hD
  linarith [mul_nonneg hP price]

/-- Use both bounds on the ratio of each location mass to the preceding
cumulative mass. A positive contribution uses the lower ratio. -/
theorem two_sided_band {ι : Type*} (s : Finset ι) (g lo hi d : ι → ℝ)
    {P v w : ℝ} (hP : 0 ≤ P)
    (bounds : ∀ i ∈ s, P * lo i ≤ g i ∧ g i ≤ P * hi i)
    (price : 0 ≤ v-w + ∑ i ∈ s, min (lo i * (d i-w)) (hi i * (d i-w))) :
    (P + ∑ i ∈ s, g i) * w ≤ P*v + ∑ i ∈ s, g i * d i := by
  have hterm : ∀ i ∈ s,
      P * min (lo i * (d i-w)) (hi i * (d i-w)) ≤ g i * (d i-w) := by
    intro i hi'
    rcases le_total 0 (d i-w) with h|h
    · refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hP) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bounds i hi').1 h
    · refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hP) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonpos_right (bounds i hi').2 h
  have hh := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hh
  simp only [mul_sub (g _) _ _, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
  linarith [mul_nonneg hP price]

/-- A height floor from a derivative floor. The active portion of an old
test begins with nonnegative slack at the new endpoint. -/
theorem parabola_floor {f f' : ℝ → ℝ} {d k a t : ℝ} (ht : 0 ≤ t)
    (h0 : 0 ≤ f 0) (hder : ∀ u ∈ Icc 0 t, HasDerivAt f (f' u) u)
    (h : ∀ u ∈ Icc 0 t, d + k*(a+u) ≤ f' u) :
    (d+k*a)*t + k*t^2/2 ≤ f t := by
  let g (x : ℝ) := f x - ((d+k*a)*x + k*x^2/2)
  have hgd : ∀ x ∈ Icc 0 t, HasDerivAt g (f' x - ((d+k*a) + k*x)) x := by
    intro x hx
    have ha := (hder x hx).sub (((hasDerivAt_id' x).const_mul (d+k*a)).add
        ((((hasDerivAt_id' x).pow 2).const_mul k).div_const 2))
    convert ha using 1
    ring
  have hm : MonotoneOn g (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hgd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hgd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hgd x (interior_subset hx)).deriv]
      linarith [h x (interior_subset hx)]
  have hf := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  unfold g at hf
  linarith

/-- The retained fractions of the two arms of a signed pin multiply.
In cart-walls.md (R), L and R are lower bounds on the child
numerators, after applying the reference mass conversions. -/
theorem retained_pin {x y d l r L R a b : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : L ≤ x*l) (hr : R ≤ y*r)
    (h : b ≤ x*y*(d-a) + y*L + x*R) :
    a*(x*y) + b ≤ x*y*(d+l+r) := by
  linarith [mul_le_mul_of_nonneg_left hl hy, mul_le_mul_of_nonneg_left hr hx]

/-- Test the four corners of a rectangle of affine child prices.
The interpolation parameters may include either endpoint. -/
theorem retained_corners {A B C D b u v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h₀ : b ≤ A) (h₁ : b ≤ A+B) (h₂ : b ≤ A+C)
    (h₃ : b ≤ A+B+C+D) :
    b ≤ A+B*u+C*v+D*u*v := by
  have hu₁ := sub_nonneg.mpr hu'
  have hv₁ := sub_nonneg.mpr hv'
  linarith [mul_le_mul_of_nonneg_left h₀ (mul_nonneg hu₁ hv₁),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu hv₁),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hu₁ hv),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hu hv)]

/-- An affine lower price for each retained mass follows by
integration. The hypotheses include the probability comparison. -/
theorem retained_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {mass price floor : Ω → ℝ} {a : ℝ}
    (hm : Integrable mass μ) (hf : Integrable floor μ)
    (hp : Integrable price μ)
    (h : ∀ᵐ x ∂μ, a * mass x + floor x ≤ price x) :
    a * (∫ x, mass x ∂μ) + (∫ x, floor x ∂μ) ≤ ∫ x, price x ∂μ := by
  have k := integral_mono_ae ((hm.const_mul a).add hf) hp h
  simp only [Pi.add_apply] at k
  rwa [integral_add (hm.const_mul a) hf, integral_const_mul] at k

/-- In (15) in cart-walls.md, f is the loose density and c its
miss part. The atom has mass max F M. Its price d and the surplus
bounds a (crossing), b (miss) already include the children. -/
theorem location_atom {f c F M a b d w : ℝ}
    (hf : 0 ≤ f) (hc : c ≤ f) (hF : F ≤ f) (hM : c ≤ M)
    (hm : 0 ≤ M) (hba : b ≤ a) (hwa : w ≤ a)
    (hd : max F M * d ≤ max F M * a - M * (a-b)) :
    max F M * min 0 (d-w) ≤ f * (a-w) - c * (a-b) := by
  have h := mul_le_mul_of_nonneg_left (min_le_right (0 : ℝ) (d-w))
    (hm.trans (le_max_right F M))
  rcases le_or_gt (max F M) f with hmax|hmax
  · linarith [mul_le_mul_of_nonneg_right hmax (sub_nonneg.mpr hwa),
      mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hba)]
  · have he : max F M = M := by
      exact max_eq_right (le_of_not_ge (fun hle =>
        (not_lt_of_ge (by rwa [max_eq_left hle] : max F M ≤ f)) hmax))
    have hmle := hmax.le
    rw [he] at h hmle hd ⊢
    rcases le_total w b with hbw|hbw
    · linarith [mul_nonpos_of_nonneg_of_nonpos hm (min_le_left 0 (d-w)),
        mul_nonneg hf (sub_nonneg.mpr hbw),
        mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hba)]
    · linarith [mul_le_mul_of_nonpos_right hmle (sub_nonpos.mpr hbw),
        mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hba)]

/-- Recenter a cumulative loose-law surplus. This uses an exact
virtual update, not the adverse atoms. See cart-walls.md (16). -/
theorem recenter {D F v w P : ℝ}
    (h : D*(v-w) = P) (y : ℝ) :
    (D+F)*(w-y) = D*(v-y) + F*(w-y)-P := by
  linarith

/-- The gain in (17) uses the lower mass above the center and
the full adverse mass below it. All price hypotheses are pointwise. -/
theorem centered_atom {F B f w e l y : ℝ}
    (hf : 0 ≤ f) (hB : 0 ≤ B) (hF : F ≤ f) (hw : y ≤ w) (hl : e ≤ l)
    (hb : B * min 0 (e-y) ≤ f*(l-y)) :
    F*(w-y) - F*max 0 (w-e) - (B-F)*max 0 (y-e) ≤
      f*(min l w-y) := by
  rcases le_total y e with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), mul_zero, sub_zero]
    rcases le_total w e with t|t
    · rw [max_eq_left (sub_nonpos.mpr t), mul_zero, sub_zero,
        min_eq_right (t.trans hl)]
      exact mul_le_mul_of_nonneg_right hF (sub_nonneg.mpr hw)
    · rw [max_eq_right (sub_nonneg.mpr t)]
      have hm := le_min hl t
      linarith [mul_le_mul_of_nonneg_right hF (sub_nonneg.mpr h),
        mul_le_mul_of_nonneg_left (sub_le_sub_right hm y) hf]
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr (h.trans hw))]
    rw [min_eq_right (sub_nonpos.mpr h)] at hb
    rcases le_total l w with t|t
    · rw [min_eq_left t]
      linarith
    · rw [min_eq_right t]
      linarith [mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr h),
        mul_nonneg hf (sub_nonneg.mpr hw)]

/-- Convert a positive surplus lower bound using an upper denominator. -/
theorem centered_raise {J y U D v : ℝ}
    (hp : 0 < D) (hU : D ≤ U) (h : J ≤ D*(v-y)) (hj : 0 < J) :
    y + J/U ≤ v := by
  have hv := pos_of_mul_pos_right (hj.trans_le h) hp.le
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (hp.trans_le hU), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right hU hv.le)

/-- Under extra tests only a submeasure of the pin density is
retained. An adverse atom therefore still bounds the shortfall at a
given slope. See cart-walls.md, "A full-mass calculation". -/
theorem retained_shortfall {B f t e l u a : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t) (htf : t ≤ f) (hlu : l ≤ u)
    (hb : B * min 0 (e-a) ≤ f*(l-a)) :
    a*t - B*max 0 (a-e) ≤ t*u := by
  have h := mul_le_mul_of_nonneg_left hlu ht
  rcases le_total a l with k|k
  · linarith [mul_le_mul_of_nonneg_left k ht,
      mul_nonneg hB (le_max_left 0 (a-e))]
  · have r : min 0 (e-a) = -max 0 (a-e) := by
      rcases le_total a e with i|i
      · rw [min_eq_left (sub_nonneg.mpr i), max_eq_left (sub_nonpos.mpr i), neg_zero]
      · rw [min_eq_right (sub_nonpos.mpr i), max_eq_right (sub_nonneg.mpr i), neg_sub]
    rw [r] at hb
    linarith [mul_le_mul_of_nonpos_right htf (sub_nonpos.mpr k)]

/-- An arm mass lower bound suffices in the denominator of (19). -/
theorem retained_slope {a z q m u : ℝ}
    (hq : 0 ≤ q) (hm : 0 < m) (hz : m ≤ z)
    (h : a*z - q ≤ z*u) : a - q/m ≤ u := by
  have h1 := hm.trans_le hz
  have h2 : a - u ≤ q/z := by
    rw [le_div_iff₀ h1]
    linarith
  linarith [div_le_div_of_nonneg_left hq hm hz]

/-- At full mass keep the favorable part as well, with its
separate lower density. See cart-walls.md (20). -/
theorem fresh_atom {B F f e l y : ℝ}
    (hf : 0 ≤ f) (hF : F ≤ f) (hl : e ≤ l)
    (hb : B * min 0 (e-y) ≤ f*(l-y)) :
    F*max 0 (e-y) - B*max 0 (y-e) ≤ f*(l-y) := by
  rcases le_total y e with h|h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
    linarith [mul_le_mul_of_nonneg_right hF (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hl hf]
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    rw [min_eq_right (sub_nonpos.mpr h)] at hb
    linarith

/-- One change of center in (20). P and D are the cumulative
payment and mass so far. N and M are those of the next band. -/
theorem fresh_prefix {P D N M y z S T d : ℝ}
    (h : S ≤ P-z*D) (ht : T ≤ N-y*M)
    (hd : d ≤ (z-y)*D) :
    S+d+T ≤ (P+N)-y*(D+M) := by
  linarith

/-- Level-set step in cart-walls.md (21). Here w and u are the old
and enlarged masses, t is the probability of the test event. -/
theorem enlarged_level {k w u t : ℝ} (hk : 0 < k) (hw : 0 ≤ w)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : w*(k+1)/(k+w) ≤ u) :
    min w t ≤ u*t + k*(u-w) := by
  have he := (div_le_iff₀ (by linarith : 0 < k+w)).mp h
  rcases le_total w t with ht|ht
  · rw [min_eq_left ht]
    linarith [mul_le_mul_of_nonneg_left ht hu.1]
  · rw [min_eq_right ht]
    linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hu.2)]

/-- Converting the comparison of projected savings to a cost
comparison, as in cart-walls.md (22). -/
theorem enlarged_savings {d k b v s z : ℝ} (hd : 0 ≤ d) (hv : v ≤ z)
    (h : b-s ≤ (1+d)*(b-z)+b*d*k) :
    v-d*(b-v+b*k) ≤ s := by
  linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+d by linarith)]

/-- Sum of the two arm losses at one parent pin. The increase in
the density ratio is shared by both arms. -/
theorem enlarged_pair {x y a b B D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (1+x)*(1+y) = 1+D) (ha : a ≤ B) (hb : b ≤ B) (hp : 0 ≤ B) :
    x*a+y*b ≤ D*B := by
  have ht : x+y ≤ D := by linarith [mul_nonneg hx hy]
  linarith [mul_le_mul_of_nonneg_left ha hx, mul_le_mul_of_nonneg_left hb hy,
    mul_le_mul_of_nonneg_right ht hp]

/-- Shift one mass charge to a lower height, after integration
at fixed location as in cart-walls.md (25). -/
theorem enlarged_transfer {f g r s h b : ℝ} (hf : f ≠ 0) :
    g*s*h - b*g*(r-s) = g*s*(h+b) - f*r*(b*g/f) := by
  field_simp
  ring

/-- Scalar elimination for adjacent height bands in cart-walls.md
(26). Parameter r is the kink b/(a+b) when a+b is positive. -/
theorem shifted_kink {x y v a b r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : y ≤ x)
    (hr : r*(a+b) = b) :
    x * min 0 (min (r*v) (v+a)) ≤ y*v + max 0 ((a+b)*y-b*x) := by
  have hz := le_max_left (0 : ℝ) ((a+b)*y-b*x)
  have hb := le_max_right (0 : ℝ) ((a+b)*y-b*x)
  have hk := congrArg (fun t => t*x) hr
  have h0 := mul_le_mul_of_nonneg_left (min_le_left 0 (min (r*v) (v+a))) hx
  have h1 := mul_le_mul_of_nonneg_left
    ((min_le_right (0 : ℝ) _).trans (min_le_left (r*v) (v+a))) hx
  have h2 := mul_le_mul_of_nonneg_left
    ((min_le_right (0 : ℝ) _).trans (min_le_right (r*v) (v+a))) hx
  rcases le_total y (r*x) with h|h
  · rcases le_total 0 v with hv|hv
    · linarith [mul_nonneg hy hv]
    · linarith [mul_le_mul_of_nonpos_right h hv]
  · rcases le_total 0 (v+a+b) with hv|hv
    · linarith [mul_le_mul_of_nonneg_right h hv]
    · linarith [mul_le_mul_of_nonpos_right hu hv]

/-- Sum the adjacent band comparisons. x i is an unweighted
integral of the density ratio over one height band. -/
theorem shifted_fold (n : ℕ) (x r a b w V : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i < n, x (i+1) ≤ x i)
    (hr : ∀ i < n, r i*(a i+b i) = b i)
    (hend : V n = 0)
    (step : ∀ i < n, V i ≤ w i + min 0 (min (r i*V (i+1)) (V (i+1)+a i))) :
    x 0 * V 0 ≤ ∑ i ∈ Finset.range n,
      (x i * w i + max 0 ((a i+b i)*x (i+1)-b i*x i)) := by
  let f := fun i => x i * V i
  have h : (∑ i ∈ Finset.range n, (f (i+1) - f i)) ≥
      ∑ i ∈ Finset.range n, -(x i*w i + max 0 ((a i+b i)*x (i+1)-b i*x i)) := by
    apply Finset.sum_le_sum
    intro i hm
    have hi := Finset.mem_range.mp hm
    dsimp [f]
    linarith [shifted_kink (v := V (i+1)) (hx i) (hx (i+1)) (hu i hi) (hr i hi),
      mul_le_mul_of_nonneg_left (step i hi) (hx i)]
  rw [Finset.sum_range_sub, Finset.sum_neg_distrib] at h
  simp only [f, hend, mul_zero] at h
  linarith

/-- One term of the continuous height update (27) in cart-walls.md.
The unnormalized child improvement is a, and g is the density times
the loss coefficient. A single current surplus s covers both arms
because the two logarithmic derivatives add. -/
theorem height_rate {s a g d : ℝ} (hs : 0 ≤ s)
    (hg : 0 < g) (hd : 0 ≤ d) :
    min a (a/g*s) ≤ max 0 (a-g*d) + s*d := by
  rcases le_total g s with h|h
  · linarith [min_le_left a (a/g*s), le_max_right 0 (a-g*d),
      mul_le_mul_of_nonneg_right h hd]
  · have hc := min_le_right a (a/g*s)
    have he : a/g*s = a*s/g := by ring
    rw [he] at hc ⊢
    have hm := (le_div_iff₀ hg).mp hc
    apply le_of_mul_le_mul_right _ hg
    linarith [mul_le_mul_of_nonneg_right (le_max_right 0 (a-g*d)) hs,
      mul_le_mul_of_nonneg_left h (le_max_left 0 (a-g*d))]

/-- Directed Euler step at both ends of a linear segment. -/
theorem height_segment {x y a b c h u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hx : h ≤ c + (a + b*x)) (hy : h ≤ c + (a + b*y)) :
    h ≤ c + (a + b*((1-u)*x+u*y)) := by
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left hy hu.1]

/-- Endpoint enclosure in cart-walls.md (28). The implicit
residual is strictly increasing. Monotonicity of a solution on
one band gives the two bounds h on its integral increment. -/
theorem euler_bracket {x y i : ℝ} {g : ℝ → ℝ}
    (hm : StrictMono fun t => t-g t) (hi : i = x+g i)
    (h : y-x ∈ Icc (min (g x) (g y)) (max (g x) (g y))) :
    y ∈ Icc (min (x+g x) i) (max (x+g x) i) := by
  constructor
  · rcases le_total (g x) (g y) with ht|ht
    · exact (min_le_left _ _).trans (by linarith [min_eq_left ht, h.1])
    · apply (min_le_right _ _).trans
      apply hm.le_iff_le.mp
      linarith [min_eq_right ht, h.1]
  · rcases le_total (g x) (g y) with ht|ht
    · apply le_trans _ (le_max_right _ _)
      apply hm.le_iff_le.mp
      linarith [max_eq_right ht, h.2]
    · exact le_trans (by linarith [max_eq_left ht, h.2]) (le_max_left _ _)

/-! See cart-walls.md, "Keeping a line that ends before the search".
The two changes of law are on the search interval only. -/

/-- The reflection weight at the first searched value is TP2 in
the slope and that value. Used in both likelihood comparisons. -/
theorem partial_hinge {a b x y : ℝ} (ha : a ≤ b) (hx : x ≤ y) :
    max 0 (a-y)*max 0 (b-x) ≤ max 0 (a-x)*max 0 (b-y) := by
  rcases le_total a y with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), zero_mul]
    exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
  · rw [max_eq_right (sub_nonneg.mpr h),
        max_eq_right (sub_nonneg.mpr (hx.trans (h.trans ha))),
        max_eq_right (sub_nonneg.mpr (hx.trans h)),
        max_eq_right (sub_nonneg.mpr (h.trans ha))]
    linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx)]

/-- Lower and upper parts of the slope measure. The cross inequality
is required only on the two indicated supports. -/
theorem partial_tail {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (g f : X → ℝ) (hg : Integrable g μ) (hf : Integrable f μ)
    (kg : Integrable g ν) (kf : Integrable f ν)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f x*g y ≤ g x*f y) :
    (∫ x, f x ∂μ)*(∫ y, g y ∂ν) ≤ (∫ x, g x ∂μ)*(∫ y, f y ∂ν) := by
  rw [← integral_mul_const, ← integral_mul_const]
  apply integral_mono_ae (hf.mul_const _) (hg.mul_const _)
  filter_upwards [h] with x h
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono_ae (kg.const_mul _) (kf.const_mul _) h

/-- If the loose slope tail has unnormalized mass at most d*p+t,
the mass normalization need only be bounded below by d and a constant l. -/
theorem partial_normalize {g G f F d p t l : ℝ}
    (hG : 0 < G) (h : (F-f)*g ≤ (G-g)*f) (hd : d ≤ F) (hl : 0 < l) (hlF : l ≤ F)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hbound : f ≤ d*p+t) :
    g/G ≤ p+t/l := by
  have hF := hl.trans_le hlF
  have hx : g/G ≤ f/F := by
    rw [div_le_div_iff₀ hG hF]
    linarith
  apply hx.trans
  have h1 : f/F ≤ p + t/F := by
    rw [div_le_iff₀ hF, add_mul, div_mul_cancel₀ _ hF.ne']
    linarith [mul_le_mul_of_nonneg_right hd hp]
  exact h1.trans (add_le_add_right (div_le_div_of_nonneg_left ht hl hlF) p)

/-- Sum the credits for qualifying slopes. Each delta is the
price difference between two consecutive full-quarter states. -/
theorem partial_price {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ)
    (A : ℕ → Set X) (p delta : ℕ → ℝ) (base : ℝ) (cost : X → ℝ)
    (ha : ∀ j, MeasurableSet (A j)) (hd : ∀ j, 0 ≤ delta j)
    (hp : ∀ j, p j ≤ μ.real (A j)) (hi : Integrable cost μ)
    (h : ∀ᵐ x ∂μ, base + ∑ j ∈ Finset.range n,
         (A j).indicator (fun _ => delta j) x ≤ cost x) :
    base + ∑ j ∈ Finset.range n, p j * delta j ≤ ∫ x, cost x ∂μ := by
  let f (j : ℕ) := (A j).indicator (fun _ => delta j)
  have hf (j : ℕ) : Integrable (f j) μ :=
    (integrable_const _).indicator (ha j)
  have hs := integrable_finsetSum (Finset.range n) fun j _ => hf j
  have a := integral_mono_ae ((integrable_const base).fun_add hs) hi h
  refine le_trans ?_ a
  rw [integral_add (integrable_const _) hs, integral_const,
    integral_finsetSum _ (fun j _ => hf j)]
  simp only [probReal_univ, one_smul]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  dsimp [f]
  rw [integral_indicator_const _ (ha j), smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hp j) (hd j)

/-- The stopped/killed reflection identity (31) of cart-walls.md.
x is the unrestricted Brownian endpoint from a, y the evaluation
point of the hinge and b the outer ceiling. -/
theorem stopped_hinge {b y : ℝ} (x : ℝ) (hy : y ≤ b) :
    max 0 (x-y) - max 0 (x-2*b+y) =
      if x ≤ b then max 0 (x-y) else 2*(b-y)-max 0 (2*b-x-y) := by
  split
  · rw [max_eq_left (show x-2*b+y ≤ 0 by linarith)]
    ring
  · rw [max_eq_right (show 0 ≤ x-y by linarith)]
    rcases le_total x (2*b-y) with h|h
    · rw [max_eq_left (show x-2*b+y ≤ 0 by linarith),
        max_eq_right (show 0 ≤ 2*b-x-y by linarith)]
      ring
    · rw [max_eq_right (show 0 ≤ x-2*b+y by linarith),
        max_eq_left (show 2*b-x-y ≤ 0 by linarith)]
      ring

/-- Upper bound for the reflected contribution to the first
tail moment after (31). The last input is the normal Mills bound. -/
theorem stopped_moment {c y q r : ℝ} (hc : c ≤ y)
    (hq : 0 ≤ q) (hr : y*q ≤ r) :
    2*c*q-r ≤ r := by
  linarith [mul_le_mul_of_nonneg_right hc hq]

/-- In cart-walls.md (32) the slope along an old endpoint is
evaluated at p*u. Here A' is the signal times the curvature
coefficient divided by four, and j is sqrt p. -/
theorem curved_remote {h p u j a b shift : ℝ}
    (hu : u ≤ 1) (hc : b ≤ j*p*a) :
    j*(h-a*(1-p*u))-shift ≤ j*h-shift-j*a*(1-p)-b*(1-u) := by
  linarith [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hu)]

/-- The two unit vectors giving the signal bound in (33).
Their coordinates are nonnegative in the application. -/
theorem curved_denominator {a b c d : ℝ}
    (h : a^2+b^2 = 1) (k : c^2+d^2 = 1) :
    (a*c+b*d)^2 ≤ 1 := by
  have hprod : (a^2+b^2)*(c^2+d^2) = 1 := by rw [h, k, one_mul]
  linarith [sq_nonneg (a*d-b*c)]

/-- Reduction of the new-endpoint bound to the existing intercept
in (33) after the denominator comparison. -/
theorem curved_intercept {s x k t : ℝ} (hx : x ≤ 1/4) (hk : k ≤ 1/2)
    (ht : t ≤ s-x/2) :
    t-1+x+k*(1/4-x) ≤ s-7/8 := by
  linarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hx)]

/-- One integrand of (34) in cart-walls.md. g and f are the pin
densities under tighter and looser tests. r=factor*F is the tighter
cumulative mass. The derivative of the loose capped mean contributes
factor*f*(s-v). -/
theorem gap_split {factor f g s t v : ℝ} (hg : 0 ≤ g)
    (hr : g ≤ factor*f) (ht : t ≤ s) (hv : v ≤ s) :
    g*(v-t)+factor*f*(s-v) =
        g*(s-t)+(factor*f-g)*(s-v) ∧
    0 ≤ g*(s-t) ∧ 0 ≤ (factor*f-g)*(s-v) := by
  exact ⟨by ring, mul_nonneg hg (sub_nonneg.mpr ht),
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hv)⟩

/-- At one pin either use the conditional price or charge the loss of
the increasing statistic. This is the minorization in (35) and (36). -/
theorem gap_price {b u d g f t : ℝ} (hg : 0 ≤ g) (hr : g ≤ f)
    (hd : d ≤ u) :
    f * min (d-b) t ≤ g*(u-b)+(f-g)*t := by
  have a := mul_le_mul_of_nonneg_left
    ((min_le_left (d-b) t).trans (show d-b ≤ u-b by linarith)) hg
  have c := mul_le_mul_of_nonneg_left (min_le_right (d-b) t) (sub_nonneg.mpr hr)
  linarith

/-- Finite band cancellation in (36). p and q are the old and new
loose capped means. The actual mean tends from s to t. C and D are
the actual and loose integrals of the statistic over the band. -/
theorem gap_band {a b A B p q s t C D factor : ℝ}
    (h : a = factor*A) (hC : b*t = a*s+C) (hD : B*q = A*p+D) :
    b*(q-t)-a*(p-s) = factor*D-C-(factor*(B-A)-(b-a))*q := by
  rw [mul_sub, mul_sub, hC]
  have hw : factor*(B*q) = factor*(A*p+D) := congrArg (factor * ·) hD
  rw [h] at *
  linarith

/-- Accumulating the two child prices for signed area in (37). -/
theorem gap_transfer {p x y a b c l r k : ℝ}
    (hs : p = x+y+c) (hl : l ≤ a-k*x) (hr : r ≤ b-k*y) :
    l+r-k*c ≤ a+b-k*p := by
  rw [hs]
  linarith

/-- When a cap holds, a higher coefficient can reuse an earlier
estimate and the known upper bound on the conditional signed area. -/
theorem gap_lift {v x t p q b : ℝ} (hx : x ≤ t) (hp : p ≤ q)
    (hb : b ≤ v-p*x) :
    b-(q-p)*t ≤ v-q*x := by
  linarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx)]

/-- In (40) of cart-walls.md, x = sqrt v, c = m(0), and z is the
mean Mills ratio under the zero-slope Rayleigh law. The identity
after integration by parts recovers the full normalized area. -/
theorem radial_zero {x c z : ℝ} (hz : z = c + x^2*z - x*c) :
    x*c + (1-x^2)*z = c := by linarith

/-- Add disjoint endpoint areas and the chord over the intervening
interval to get the third bound in (41), in units of S. -/
theorem area_two {r t y z e f a b d : ℝ}
    (ha : r*y/4+e ≤ a) (hb : t*z/4+f ≤ b)
    (hd : (4-r-t)*(y+z)/4 ≤ d) :
    (1-t/4)*y+(1-r/4)*z+e+f ≤ a+b+d := by linarith

/-- Subtract the possible loss on the full contact interval in (42).
Here u bounds the subtracted coefficient v from above. -/
theorem area_reverse {x r u v : ℝ} (hx : 0 ≤ x) (hr : x ≤ r)
    (hv : v ≤ u) (a s : ℝ) :
    a-r*max 0 (u-s) ≤ a+x*(s-v) := by
  linarith [mul_le_mul_of_nonneg_left
    ((show v-s ≤ u-s by linarith).trans (le_max_right 0 (u-s))) hx,
    mul_le_mul_of_nonneg_right hr (le_max_left 0 (u-s))]

/-- A lower bound c on the chord statistic still gives the
correction at c in (44), even if the actual statistic is larger.
s is the sum of the chord endpoint means with signs reversed. -/
theorem chord_excess {c x s d m w g : ℝ} (hc : c ≤ x)
    (hs : 3*s/4 ≤ x) (hd : d = (g+4*c/3)/2)
    (hw : w = (g+s)/2) (hm : m ≤ max 0 (w-d)) :
    m/2 ≤ x-c := by
  have h : max 0 (w-d) ≤ 2*(x-c) := max_le (by linarith) (by linarith)
  linarith

/-- Minimize the local quadratic less the area term on z ≥ 2. -/
theorem chord_tail_square {z k : ℝ} (hz : 2 ≤ z) :
    4-2*k-(max 0 (k/2-2))^2 ≤ z^2-k*z := by
  rcases le_total (k/2-2) 0 with h|h
  · rw [max_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z+2-k by linarith)]
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (z-k/2)]

/-- The two alternatives of (45). Here u is T-2, delta is the
signal difference A(1-h), and j is the actual area coefficient. -/
theorem chord_tail_min {k j u delta z g : ℝ} (hk : 0 ≤ k)
    (hj : j ≤ k) (hu : 0 ≤ u) (hd : 0 ≤ delta) (hz : z = 2+u+delta) :
    min (4-2*k-(max 0 (k/2-2))^2) (g-k*(2+delta))-k*u ≤ min (z^2) g-j*z := by
  have h : 2 ≤ z := by linarith
  have h1 := mul_le_mul_of_nonneg_right hj (show 0 ≤ z by linarith)
  have h2 := chord_tail_square (k := k) h
  generalize he : min (4-2*k-(max 0 (k/2-2))^2) (g-k*(2+delta)) = m
  have hl := min_le_left (4-2*k-(max 0 (k/2-2))^2) (g-k*(2+delta))
  have hr := min_le_right (4-2*k-(max 0 (k/2-2))^2) (g-k*(2+delta))
  rw [he] at hl hr
  rcases le_total (z^2) g with h3|h3
  · rw [min_eq_left h3]
    linarith [mul_nonneg hk hu]
  · rw [min_eq_right h3]
    linarith [congrArg (k * ·) hz]

/-- In (46) of cart-walls.md, r + t*v is the chord of the
minimum of the local cap and the noise plus the child cost.
The second bound applies on a large negative switch. -/
theorem stop_chord {s n c r t v b : ℝ} (hv : 0 ≤ v) (hc : v ≤ c)
    (ht : 0 ≤ t) (hu : t ≤ 1) (h0 : r = min s n)
    (h1 : r+t*c = min s (n+c)) :
    r+t*v ≤ min s (n+v) ∧ b-t*c+t*v ≤ b := by
  have h := mul_le_mul_of_nonneg_left hc ht
  constructor
  · apply le_min
    · linarith [h1.le.trans (min_le_left _ _)]
    · linarith [h0.le.trans (min_le_right _ _),
        mul_le_mul_of_nonneg_right hu hv]
  · linarith

/-- The exact chord dominates the original child charge on both
outcomes whenever d is the original local floor. -/
theorem stop_original {n c s r t d k b : ℝ} (hk : k ≤ c)
    (ht : t ≤ 1) (h1 : r+t*c = min s (n+c)) (hd : d ≤ n)
    (hs : d+c ≤ s) :
    d+k ≤ r+t*k ∧ b-c+k ≤ b-t*c+t*k := by
  have h := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hk)
  have w : d+c ≤ min s (n+c) := le_min hs (by linarith)
  rw [← h1] at w
  constructor <;> linarith

/-- On a miss compare the chords at zero and the true child cap.
The lower chord may have been computed on a larger interval. -/
theorem stop_lower {a t r u c k : ℝ} (hk : 0 ≤ k) (hc : k ≤ c)
    (h0 : a ≤ r) (h1 : a+t*c ≤ r+u*c) :
    a+t*k ≤ r+u*k := by
  rcases le_total t u with h|h
  · linarith [mul_le_mul_of_nonneg_right h hk]
  · linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hc)]

/-- On a crossing the loss of the chord through c is at most
the tabulated loss through w plus the bias rounding error. -/
theorem stop_upper {b d c w k t u : ℝ} (hk : 0 ≤ k) (hc : k ≤ c)
    (hw : c ≤ w) (hb : d ≤ b) (hu : 0 ≤ u)
    (hm : t*c ≤ u*w+(b-d)) :
    d-u*(w-k) ≤ b-t*(c-k) := by
  rcases le_total t u with h|h
  · linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hc),
      mul_le_mul_of_nonneg_left hw hu]
  · linarith [mul_le_mul_of_nonneg_right h hk]

/-- In (48) of cart-walls.md a short parent and its short child
both use the positive part. -/
theorem reach_short {p u : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    max 0 (p*u-1) ≤ p * max 0 (u-1) := by
  apply max_le (mul_nonneg hp (le_max_left _ _))
  linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (u-1)) hp]

/-- Above length four use the whole affine expression. The child
coefficient may multiply either the whole or clipped argument. -/
theorem reach_long {h p u j a shift t : ℝ} (hj : 0 ≤ j) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (ht : u-1 ≤ t) :
    j*(h+a*(p*u-1))-shift ≤ j*h-shift-j*a*(1-p)+j*p*a*t := by
  linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg hj hp) ha)]

/-- On the actual support, the largest denominator in the
coefficient of z is at most 2*(sqrt q + sqrt (3*p)) ≤ 4.
Here x and y are the two square roots. -/
theorem reach_denominator {p x y : ℝ} (hx : x^2 = 1-p) (hy : y^2 = 3*p) :
    x+y ≤ 2 := by
  have h : (x+y)^2 ≤ 4 := by nlinarith [sq_nonneg (3*x-y)]
  nlinarith [sq_nonneg (x+y-2)]

/-- If the signed noise exceeds the allowed value in (49), the
pin violates the extended line. -/
theorem reach_exclude {p y a h l b : ℝ} (hp : 1/4 ≤ p) (hu : a ≤ b)
    (hl : l ≤ y) (he : h < l-b*(p-1/4)/2) :
    h+a*(p-1/4)/2 < y := by
  linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hp)]

/-- A normalized upper loss at a pin works for any smaller
nonnegative trial price. See cart-walls.md (50). -/
theorem profile_pin {v w d q : ℝ} (hw : w ≤ v) (hd : d ≤ 1)
    (hq : v*(1-d) ≤ q) :
    -w*d ≤ q-w := by
  linarith [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hd)]

/-- The continuous height step in (50). F and H are the capped mass
and score integral. P is the integral of the normalized upper loss
against the actual pin density at height x. The probability argument
supplies the two derivative bounds almost everywhere. -/
theorem profile_band {a b r : ℝ} {F H W P : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval F a b)
    (hg : AbsolutelyContinuousOnInterval H a b)
    (hw : AbsolutelyContinuousOnInterval W a b)
    (ha : W a * F a ≤ H a)
    (h : ∀ᵐ x, x ∈ Icc a b → 0 ≤ W x ∧ deriv W x = -r * W x ∧
       P x ≤ r * F x ∧ -W x * P x ≤ deriv H x - W x * deriv F x) :
    W b * F b ≤ H b := by
  have hs := hg.sub (hw.mul hf)
  have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv (H - W * F) := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
    filter_upwards [h, hf.ae_differentiableAt, hg.ae_differentiableAt,
      hw.ae_differentiableAt] with x hx hfx hgx hwx hi
    have hi' : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    obtain ⟨hp, hd, hr, hq⟩ := hx hi
    have hu := (hgx hi').hasDerivAt.sub ((hwx hi').hasDerivAt.mul (hfx hi').hasDerivAt)
    change 0 ≤ deriv (H - W * F) x
    rw [hu.deriv, hd]
    linarith [mul_le_mul_of_nonneg_left hr hp]
  have hh := intervalIntegral.integral_nonneg_of_ae_restrict hab hn
  rw [hs.integral_deriv_eq_sub] at hh
  simp only [Pi.mul_apply, Pi.sub_apply] at hh
  linarith

/-- In (51), p and q bound log probabilities at the interpolated
signal. c is the bound for the quadratic interpolation error. -/
theorem profile_interpolate {p q a b f g t c d : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (hp : p ≤ (1-t)*a+t*b+c) (hq : (1-t)*f+t*g ≤ q)
    (ha : d ≤ f-a) (hb : d ≤ g-b) :
    d-c ≤ q-p := by
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb ht]

/-- One column of (52) in cart-walls.md. A credited positive
balance uses the smaller current ratio. An uncovered loss can be
charged at the previous total ratio. -/
theorem joint_column {p g h s x : ℝ} (hp : g ≤ p) (hh : g ≤ h)
    (hs : 0 ≤ s) :
    g*max 0 (s+x)-h*max 0 (-(s+x)) ≤ p*s+g*x := by
  have h1 := mul_le_mul_of_nonneg_right hp hs
  rcases le_total 0 (s+x) with hu|hu
  · rw [max_eq_right hu, max_eq_left (by linarith : -(s+x) ≤ 0)]
    linarith
  · rw [max_eq_left hu, max_eq_right (by linarith : 0 ≤ -(s+x))]
    linarith [mul_le_mul_of_nonpos_right hh hu]

/-- Backward choice of the preceding total ratio in (53). Here
m is the loose mass of columns with positive balance, and y their
mass weighted by the ratios copied from the next row. -/
theorem joint_backward {d m y h r : ℝ} (hm : m < d) (hy : y ≤ m*h)
    (hr : (d-m)*r = d*h-y) :
    h ≤ r ∧ d*h = (d-m)*r + y := by
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hm)
    linarith
  · linarith

/-- Carrying a balance s shifts the adverse price from e to t.
The weaker conditional estimate with F applies above the center. -/
theorem joint_shift {e t s F B z y : ℝ} (he : e ≤ t) (hf : F ≤ B)
    (hs : B*(t-e) ≤ s)
    (hz : min (F*(e-y)) (B*(e-y)) ≤ z) :
    min (F*(t-y)) (B*(t-y)) ≤ s+z := by
  have a := mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr he)
  rcases le_total (F*(e-y)) (B*(e-y)) with h|h
  · rw [min_eq_left h] at hz
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h] at hz
    exact (min_le_right _ _).trans (by linarith)

/-- One location in (56) of cart-walls.md. The conditional surplus p
and the improvement b are already density weighted. The loss n in
the density ratio pays for the term s*n in the product derivative. -/
theorem budget_column {g h s n p b r t u : ℝ}
    (hg : 0 ≤ g) (hh : g ≤ h) (hu : 0 ≤ u)
    (hr : g*r ≤ b+s*n) (ht : t ≤ p+r+u) :
    g*t-s*n ≤ g*p+b+h*u := by
  linarith [mul_le_mul_of_nonneg_left ht hg, mul_le_mul_of_nonneg_right hh hu]

/-- Sum of the local inequalities for (56). The integral of the
nonnegative multipliers is limited by the fall in trial price. -/
theorem budget_sum {ι : Type*} [Fintype ι] (l q u : ι → ℝ)
    {h d v : ℝ} (hh : 0 ≤ h) (hu : ∑ i, u i ≤ -(d*v))
    (hl : ∀ i, l i ≤ q i + h*u i) :
    ∑ i, l i ≤ ∑ i, q i - (d*h)*v := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  linarith [mul_le_mul_of_nonneg_left hu hh]

/-- At an intermediate point of an affine band the required
nonnegative transfer is at most the interpolation of the endpoint
transfers. The two concave contributions are u and d. -/
theorem budget_mix {a b x y u d e t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : (1-t)*a+t*b ≤ u) (hd : (1-t)*x+t*y ≤ d) :
    max 0 (e-u-d) ≤ (1-t)*max 0 (e-a-x)+t*max 0 (e-b-y) := by
  have h0 := sub_nonneg.mpr ht'
  apply max_le
  · exact add_nonneg (mul_nonneg h0 (le_max_left _ _)) (mul_nonneg ht (le_max_left _ _))
  · linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (e-a-x)) h0,
      mul_le_mul_of_nonneg_left (le_max_right 0 (e-b-y)) ht]

/-- Early alternative in the detection argument of cart-walls.md.
At a low cutoff, the average negative part l on the lower set
dominates the unconditional average b. Its average positive part u
is bounded by the cutoff on the centered conditional probability. -/
theorem anchor_low {b q x l u e : ℝ}
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hx : x ≤ b*q)
    (hl : b ≤ l) (hu : u ≤ max 0 x) (he : l-u ≤ e) :
    b*(1-q) ≤ e := by
  have h := max_le (mul_nonneg hb hq) hx
  linarith

/-- At a high cutoff disjoint first violations have conditional
probability at most p-b*q of the test at the later time. -/
theorem anchor_high {p b q m : ℝ}
    (h : p-m ≤ (p-b*q)*(1-q)) :
    b*(q*(1-q)) ≤ m-p*q := by
  linarith

/-- Testing an arbitrary event against a level set of mass q.
Its positive discrepancy is controlled by the covariance with
the fixed later event. -/
theorem anchor_level {p b q z x m : ℝ} (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hx : x ≤ q) (hy : x ≤ z)
    (h : b*(q*(1-q)) ≤ m-p*q) :
    b*(x-z*q) ≤ m-p*q := by
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ hb
  rcases le_total q z with hz|hz
  · linarith [mul_le_mul_of_nonneg_right hz hq]
  · linarith [mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hu)]

/-- Subtract the triangular shift of the reference law. To the
right of its peak at r the remaining displacement is a multiple
of t-r. Here k includes the common height and fraction factors. -/
theorem anchor_shift {r t k : ℝ} (hr : r < 1) :
    k*t-k*r*(1-t)/(1-r) = k*(t-r)/(1-r) := by
  have h := sub_ne_zero.mpr (ne_of_gt hr)
  field_simp
  ring

/-- Integrability at the remote contact. If a covariance is at
least k*u/4, a later discrepancy t bounds the weighted earlier
one by (3*u²+12*u/k)*t. -/
theorem anchor_weight {k u b z t : ℝ} (hk : 0 < k) (hu : 0 < u)
    (hb : k*u/4 ≤ b) (ht : 0 ≤ t) (hz : b*(z-t) ≤ t) :
    3*u^2*z ≤ (3*u^2+12*u/k)*t := by
  have h1 : k*u*(z-t) ≤ 4*t := by
    rcases le_total t z with h|h
    · linarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hu).le (sub_nonpos.mpr h)]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h1 hu.le]

/-- Covariance of threshold indicators from two independent copies.
The swapped, oppositely ordered mass equals the colliding part of
the ordered mass in (63) of cart-walls.md. -/
theorem excursion_order {p q j hit survive : ℝ}
    (hs : j*(1-p-q+j) = hit+survive) (hh : hit = (p-j)*(q-j)) :
    j-p*q = survive := by
  linarith

/-- Projection on the centered squared length in three dimensions.
c is its covariance with the indicator, r the correlation of the
two underlying Gaussian vectors, and v the variance of the
conditional probability. -/
theorem excursion_project {r c v : ℝ} (h : (r*c)^2 ≤ 6*v) :
    r^2*(c^2/6) ≤ v := by
  linarith

/-- Cauchy--Schwarz in the two-copy tent comparison. The assumed
inequality relates the unweighted and exponentially weighted event
masses. e absorbs the normalization and the Gaussian shift. -/
theorem excursion_tent {a b k e u m : ℝ}
    (hk : 0 ≤ k) (ha : k ≤ a)
    (hc : a^2 ≤ b*e*m^2) (hu : 0 < u) (he : e*m^2 ≤ u)
    (hb : 0 ≤ b) :
    k^2/u ≤ b := by
  apply (div_le_iff₀ hu).mpr
  have ht := mul_le_mul_of_nonneg_left he hb
  nlinarith [sq_le_sq₀ hk (hk.trans ha) |>.mpr ha]

/-- For the raw shortfall in (66) of cart-walls.md the mass
ratio starts at most one. Here x is the signed lower payment
per strip, s the nonnegative balance, and l the running loss. -/
theorem retained_prefix (n : ℕ) (x r s l : ℕ → ℝ)
    (hs : s 0 = 0) (hl : l 0 = 0) (h0 : r 0 ≤ 1)
    (hr : ∀ i, i < n → r (i+1) ≤ r i)
    (hp : ∀ i, i < n → s (i+1) = max 0 (s i+x i))
    (hq : ∀ i, i < n → l (i+1) = l i + max 0 (-(s i+x i))) :
    0 ≤ s n ∧ r n ≤ 1 ∧
    r n*s n-l n ≤ ∑ i ∈ Finset.range n, r (i+1)*x i := by
  induction n with
  | zero => simp [hs, hl, h0]
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih (fun i h => hr i (Nat.lt_succ_of_lt h))
      (fun i h => hp i (Nat.lt_succ_of_lt h))
      (fun i h => hq i (Nat.lt_succ_of_lt h))
    have h := hr n (Nat.lt_succ_self n)
    have hu := h.trans hb
    have hz := joint_column (x := x n) h hu ha
    rw [hp n (Nat.lt_succ_self n), hq n (Nat.lt_succ_self n),
      Finset.sum_range_succ]
    exact ⟨le_max_left _ _, hu, by linarith⟩

/-- Conversion of the remote line weight in (67). v = sqrt p,
h is the parent slope and a is the pin term in the child slope. -/
theorem retained_remote {v p : ℝ} (hp : v^2 = p) (hv : 0 < v)
    (h a y : ℝ) :
    max 0 (v*h-a-p*y) = v*max 0 (h-a/v-v*y) := by
  rw [mul_max_of_nonneg _ _ hv.le, mul_zero, ← hp]
  congr 1
  field_simp

/-- The joint bound of cart-walls.md (68). The losses on different
locations may use the same signal endpoint mixture. -/
theorem flux_mix {ι : Type*} [Fintype ι] (l r d : ι → ℝ) {θ D : ℝ}
    (ht : 0 ≤ θ) (hu : θ ≤ 1)
    (hl : ∑ j, l j * d j ≤ D) (hr : ∑ j, r j * d j ≤ D) :
    ∑ j, ((1-θ)*l j + θ*r j) * d j ≤ D := by
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hr ht]

/-- Integrate the winning locations including both child prices.
See cart-walls.md (69). Here f is the final capped mass and r already
includes the height width. The hypotheses provide the bound for each
winning mass and the lower conditional price on each location. -/
theorem flux_band {ι : Type*} [Fintype ι] (p d r : ι → ℝ)
    {v w a f q : ℝ} (hf : 0 ≤ f)
    (hm : a + ∑ j, p j = f) (hp : ∀ j, 0 ≤ p j)
    (hu : ∀ j, p j ≤ f * r j)
    (hq : v*a + ∑ j, p j*d j ≤ q)
    (hw : ∑ j, r j * max 0 (v-d j) ≤ v-w) :
    w*f ≤ q := by
  have h : ∑ j, p j*(v-d j) ≤ f * ∑ j, r j * max 0 (v-d j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_assoc]
    have hd : v-d j ≤ max 0 (v-d j) := le_max_right _ _
    exact (mul_le_mul_of_nonneg_left hd (hp j)).trans
      (mul_le_mul_of_nonneg_right (hu j) (le_max_left _ _))
  have h' := h.trans (mul_le_mul_of_nonneg_left hw hf)
  simp_rw [mul_sub] at h'
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h'
  linarith [congrArg (fun x => x*v) hm]


section Area

variable {ι : Type*} [Fintype ι]

/-- The determinant of the Gram matrix of the two edges of a triangle.
Here a,b,c are half the three squared distances. -/
def areaSq (a b c : ℝ) := 4*a*b - (a+b-c)^2

/-- The second derivative sum for soft selection, in cart-walls.md (71).
The distance array uses unit vectors, with nonnegative Gram determinants. -/
theorem soft_area (p : ι → ℝ) (d : ι → ι → ℝ)
    (hp : ∑ i, p i = 1) (hd : ∀ i j, d i j = d j i) :
    3 * (∑ i, p i * (2 * (∑ j, p j * d i j)^2 - ∑ j, p j * (d i j)^2)) =
    ∑ i, ∑ j, ∑ k, p i * p j * p k * areaSq (d i j) (d i k) (d j k) := by
  let f (i j k : ι) := p i * p j * p k * (2*d i j*d i k - (d i j)^2)
  have h (i j k : ι) : p i * p j * p k * areaSq (d i j) (d i k) (d j k)
      = f i j k + f j k i + f k i j := by
    unfold f areaSq
    rw [hd j i, hd k i, hd k j]
    ring
  simp_rw [h, Finset.sum_add_distrib]
  have ht (g : ι → ι → ι → ℝ) :
      (∑ i, ∑ j, ∑ k, g j k i) = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have hs : (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f i j k :=
    (ht (fun i j k => f j k i)).trans (ht f)
  rw [hs, ht f, ← two_mul, show ∀ x : ℝ, 2*x+x = 3*x from fun x => by ring]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hk (j : ι) : (∑ k, f i j k) =
      p i * (2 * (p j * d i j) * (∑ k, p k * d i k) - p j * (d i j)^2) := by
    calc
      _ = ∑ k, p i * (2 * (p j * d i j) * (p k * d i k) - p j * (d i j)^2 * p k) :=
        Finset.sum_congr rfl (fun k _ => by unfold f; ring)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
                        ← Finset.mul_sum, hp, mul_one]
  simp_rw [hk]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end Area


/-- The shifted conditional ratio in cart-walls.md (79). The
stochastic comparison supplies h. Common contact masses cancel. -/
theorem tilt_ratio {u v u' v' n d : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : u*n/(v*d) ≤ u'/v') :
    n/d ≤ (u'/v')/(u/v) := by
  have e : u*n/(v*d) = n/d*(u/v) := by ring
  rw [e] at h
  exact (le_div_iff₀ (div_pos hu hv)).mpr h

/-- A mean gap detects early discrepancies. The remaining distance
has already been bounded directly at the later time. See (81). -/
theorem tilt_detect {q c b t g r d l : ℝ}
    (hq : 0 < q) (hc : c < 1) (hb : 0 < b)
    (he : b*(d-t) ≤ g) (hg : q*g/(1-c) ≤ r) (ht : t ≤ l*r) :
    d ≤ (l+(1-c)/(q*b))*r := by
  have h : (d-t)*(q*b) ≤ (1-c)*r := by
    linarith [mul_le_mul_of_nonneg_left he hq.le,
      (div_le_iff₀ (sub_pos.mpr hc)).mp hg]
  have h' := (le_div_iff₀ (mul_pos hq hb)).mpr h
  rw [add_mul, div_mul_eq_mul_div]
  linarith

/-- Upper cost of integrating the two terms in (81), after using
the excursion covariance lower bound in cart-walls.md (82). -/
theorem tilt_weight {u d e z : ℝ} (hu : 0 < u)
    (hz : z ≤ d+e*((4-u)/u)) :
    3*u^2*z ≤ 3*u^2*d+3*u*(4-u)*e := by
  have h := (le_div_iff₀ hu).mp (show z-d ≤ e*(4-u)/u by
    rw [mul_div_assoc]; linarith)
  linarith [mul_le_mul_of_nonneg_left h hu.le]

/-- Adding the relative mass increases in a frontier costs at most the
increase in their product. See cart-walls.md (91). -/
theorem frontier_product {ι : Type*} (S : Finset ι) (r : ι → ℝ)
    (h : ∀ i ∈ S, 1 ≤ r i) :
    (∑ i ∈ S, (r i - 1)) ≤ (∏ i ∈ S, r i) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := h i (by simp)
    have h2 : ∀ j ∈ s, 1 ≤ r j := fun j hj => h j (by simp [hj])
    have hsum : 0 ≤ ∑ j ∈ s, (r j - 1) :=
      Finset.sum_nonneg fun j hj => sub_nonneg.mpr (h2 j hj)
    have h3 : 1 ≤ ∏ j ∈ s, r j := by linarith [ih h2]
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    nlinarith [ih h2]

/-- The integration in (91), with disintegration supplied as a
product mass bound. The frontier index set can depend on the pins. -/
theorem frontier_integral {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : X → Finset ι) (r : X → ι → ℝ) {t : ℝ}
    (h : ∀ᵐ x ∂μ, ∀ i ∈ S x, 1 ≤ r x i)
    (hi : Integrable (fun x => ∑ i ∈ S x, (r x i - 1)) μ)
    (hp : Integrable (fun x => (∏ i ∈ S x, r x i) - 1) μ)
    (hdis : (∫ x, (∏ i ∈ S x, r x i) - 1 ∂μ) ≤ t) :
    (∫ x, ∑ i ∈ S x, (r x i - 1) ∂μ) ≤ t := by
  apply le_trans _ hdis
  exact integral_mono_ae hi hp (h.mono fun x hx => frontier_product _ _ hx)

/-- Both lines through the contact in (94) lie below the stated
lower bound, assuming the inequality between the slopes. -/
theorem motion_bend {c v s h m d : ℝ} (hs : 0 < s) (hv : 0 ≤ v)
    (hh : 0 < h) (hc : 0 ≤ c)
    (hd : d - m ≤ 4*c*h/(1+h/s)^2) :
    m*v + (d-m)*max 0 (v-h) ≤ m*v + c*v^2/(1+v/s) := by
  apply add_le_add_right
  have hpos : 0 < 1+v/s := by positivity
  rcases le_total v h with h1|h1
  · rw [max_eq_left (by linarith), mul_zero]
    positivity
  rw [max_eq_right (by linarith)]
  apply le_trans (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h1))
  field_simp
  nlinarith [mul_nonneg hc (sq_nonneg (s*v-h*v-2*h*s))]

/-- The two coefficients in the physical displacement constraint (98)
of cart-walls.md. Here v=2D/l and h is the relative signal. -/
theorem winning_radius {v h : ℝ} (hp : 0 ≤ h) (hh : h^2 + v^2 = 1) :
    h-(1-v) = v*(1-v/(1+h)) ∧
    (1-v)/(2*(1+h)) = (1-v/(1+h))^2/4 := by
  have h1 : 0 < 1+h := by linarith
  constructor <;> field_simp <;> nlinarith

/-- The term y is winning noise divided by the square root of length.
The residual limit in the saturation case is given separately. -/
theorem midpoint_reserve {d k y l v : ℝ}
    (hd : d^2 ≤ l^2/16) (hk : k^2 ≤ 1)
    (hv : k^2*d^2/4 + k*d*y ≤ v) :
    15*k^2*d^2/64 ≤ v + 16*min (y^2) (l^2/96) +
      max 0 (-v-0.15*l^2) := by
  rcases le_total (y^2) (l^2/96) with h|h
  · rw [min_eq_left h]
    nlinarith [sq_nonneg (k*d+32*y), le_max_left (0:ℝ) (-v-0.15*l^2)]
  · rw [min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg d),
      le_max_right (0:ℝ) (-v-0.15*l^2)]

/-- A one-step price including the midpoint term at lengths from 384.
The mean payment and the increase bound (97) are inputs. -/
theorem midpoint_step {cost q input output target child rate : ℝ}
    (hq : 0.494384 ≤ q)
    (hinc : output ≤ input + 7.76 + 16*q/384)
    (hcost : q+child ≤ cost)
    (hr : 0 ≤ rate) (hr' : rate ≤ 0.0635)
    (hchild : target ≤ child + rate*output) :
    target + 0.0003 ≤ cost + rate*input := by
  have hi := mul_le_mul_of_nonneg_left hinc hr
  have h := mul_le_mul_of_nonneg_right hr' (show 0 ≤ 7.76+16*q/384 by linarith)
  linarith

/-- Detecting a later box using a likelihood martingale.
The two alternatives give lower bounds for passing the box
or an upper bound on the contribution of the first failure. -/
theorem cap_detect {b p q : ℝ}
    (h : p * (1 + b - b*p) ≤ q ∨ 1-q ≤ (1-b*p)*(1-p)) :
    b*p*(1-p) ≤ q-p := by
  rcases h with h|h <;> nlinarith

/-- Charge for a missing upper tail, using likelihood averages
on its two complementary intervals. -/
theorem cap_tail {p q u r : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hr : (1-u)*((1-q)/(1-p)) + u*(q/p) ≤ r) :
    (p-q)*(p-u) ≤ p*(1-p)*(r-1) := by
  have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ p*(1-p) by
    exact mul_nonneg hp.le (by linarith))
  have h1 : 0 < 1-p := sub_pos.mpr hp'
  field_simp at h
  nlinarith

/-- Reduction of an adverse price bound to the two endpoints of
a single arm. This can be applied twice. -/
theorem cap_edge {x k c d a b : ℝ}
    (hl : 0 ≤ x) (hu : x ≤ k) (h₀ : a ≤ c)
    (h₁ : a + b*k ≤ c + d*k) :
    a + b*x ≤ c + d*x := by
  rcases le_total b d with h|h
  · nlinarith [mul_le_mul_of_nonneg_right h hl]
  · nlinarith [mul_le_mul_of_nonneg_right (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

/-- The two arms need no independence hypothesis on the loose law
under its height cap. The product inequality is a separate input. -/
theorem cap_arms {g H t b c x y d e w : ℝ} (hg : 0 ≤ g)
    (ht : 0 ≤ t) (hprod : g*((1+b*x)*(1+c*y)) ≤ H)
    (hcost : d ≤ e)
    (hprice : w-d ≤ t*((1+b*x)*(1+c*y))) :
    -(H*t) ≤ g*(e-w) := by
  nlinarith [mul_le_mul_of_nonneg_right hprod ht,
    mul_le_mul_of_nonneg_left hprice hg, mul_le_mul_of_nonneg_left hcost hg]

/-- Rounding both coefficients up in the two loss terms of
cart-walls.md (17) is safe while the positive term uses the original
lower mass. -/
theorem subcell_round {F B f b w e y : ℝ} (hf : F ≤ f) (hb : B ≤ b) (hy : y ≤ w) :
    F*max 0 (w-e)+(B-F)*max 0 (y-e) ≤
    f*max 0 (w-e)+(b-f)*max 0 (y-e) := by
  have h : max 0 (y-e) ≤ max 0 (w-e) := max_le_max le_rfl (sub_le_sub_right hy _)
  linarith [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right hb (le_max_left (0:ℝ) (y-e))]

/-- The same balance shift can be applied on each of eight pieces
of equal area. No additional reserve is required. -/
theorem subcell_shift {B s v w raw new : ℝ} (h : B*(w-v) ≤ s)
    (hprice : raw ≤ new) :
    raw+(w-v) ≤ new+(w-v) ∧
    (B/8)*((new+(w-v))-new) ≤ s/8 := by
  constructor <;> linarith

end OracleCount.Cart.WallStep
