import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Displacement of actual greedy splits from nominal dyadic midpoints

The window argument of Section 1 of oracle/notes/greedy-many-theory.md.
Coordinates and path heights use the rescaled units of that note.
A rule specifies all valid location-height pairs and returns a minimizing
cut whenever improvement is possible. A path may have two heights at a jump.
The final probability estimate assumes deterministic-window moments. No
independence of windows or measurability of a selected optimum is needed.
-/

namespace GreedyDisplacement

/-- Rescaled integrated squared error for a bin with width l and noise increment z. -/
noncomputable def loss (l z : ℝ) : ℝ := l^3 / 12 + z^2 / l

/-- Exact gain, multiplied by the strictly positive product of all three lengths. -/
theorem split_gain (u v x y : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (u+v)*u*v*(loss (u+v) (x+y) - (loss u x + loss v y)) =
      ((u+v)*u*v)^2/4 - (v*x-u*y)^2 := by
  have hl : 0 < u+v := by grind
  have h₁ : (x+y)^2 / (u+v) * (u+v) = (x+y)^2 := div_mul_cancel₀ _ (by grind)
  have h₂ : x^2/u*u = x^2 := div_mul_cancel₀ _ (by grind)
  have h₃ : y^2/v*v = y^2 := div_mul_cancel₀ _ (by grind)
  unfold loss
  grind

/-- Gain at the midpoint multiplied by the parent length. -/
theorem mid_gain (l x y : ℝ) (hl : 0 < l) :
    l*(loss l (x+y) - (loss (l/2) x + loss (l/2) y)) =
      l^4/16 - (x-y)^2 := by
  have h₁ : (x+y)^2 / l * l = (x+y)^2 := div_mul_cancel₀ _ (by grind)
  have h₂ : x^2/(l/2)*(l/2) = x^2 := div_mul_cancel₀ _ (by grind)
  have h₃ : y^2/(l/2)*(l/2) = y^2 := div_mul_cancel₀ _ (by grind)
  unfold loss
  grind

theorem mid_acceptable {l x y O : ℝ} (hl : 0 < l) (hO : 0 ≤ O) (hsmall : 8*O < l^2)
    (hx : |x| ≤ O) (hy : |y| ≤ O) :
    loss (l/2) x + loss (l/2) y < loss l (x+y) := by
  have hb : (x-y)^2 ≤ (2*O)^2 := by
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    apply sq_le_sq' <;> grind
  have h₁ := mul_self_lt_mul_self (show 0 ≤ 8*O by grind) hsmall
  have h₂ := mid_gain l x y hl
  apply (mul_lt_mul_iff_right₀ hl).mp
  grind

/-- Here z is the total noise increment, x and m the left increments at
the selected split and at the midpoint. It suffices to beat the midpoint. -/
theorem displacement_bound {l u z x m O : ℝ}
    (hu : 0 < u) (hv : u < l) (hO : 0 ≤ O)
    (hx : |m| ≤ O) (hy : |z-m| ≤ O)
    (hbest : loss u x + loss (l-u) (z-x) ≤ loss (l/2) m + loss (l/2) (z-m)) :
    l * |u-l/2| ≤ 4*O := by
  have hl := hu.trans hv
  have h₁ := split_gain u (l-u) x (z-x) hu (by grind)
  rw [show u+(l-u)=l by grind, show x+(z-x)=z by grind] at h₁
  have hn : 0 ≤ ((l-u)*x-u*(z-x))^2 := sq_nonneg _
  have h₂ := mid_gain l m (z-m) hl
  rw [show m+(z-m)=z by grind] at h₂
  have h₃ : (m-(z-m))^2 ≤ (2*O)^2 := by
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    apply sq_le_sq' <;> grind
  have h₄ : loss l z - (loss (l/2) m + loss (l/2) (z-m)) ≤ l*u*(l-u)/4 := by
    apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos hl hu) (sub_pos.mpr hv))).mp
    have hh := mul_le_mul_of_nonneg_left hbest (mul_pos (mul_pos hl hu) (sub_pos.mpr hv)).le
    grind
  have h₅ := mul_le_mul_of_nonneg_left h₄ hl.le
  apply le_of_sq_le_sq _ (by grind)
  rw [mul_pow, sq_abs]
  grind

/-- The oscillation threshold forces strict improvement and a cut strictly
inside the middle half, regardless of ties. -/
theorem greedy_displacement {l u z x m O : ℝ}
    (hu : 0 < u) (hv : u < l) (hO : 0 ≤ O) (hsmall : 16*O < l^2)
    (hx : |m| ≤ O) (hy : |z-m| ≤ O)
    (hbest : loss u x + loss (l-u) (z-x) ≤ loss (l/2) m + loss (l/2) (z-m)) :
    loss u x + loss (l-u) (z-x) < loss l z ∧
    l/4 < u ∧ u < 3*l/4 ∧ l * |u-l/2| ≤ 4*O := by
  have hl := hu.trans hv
  have hm := mid_acceptable hl hO (by grind) hx hy
  rw [show m+(z-m)=z by grind] at hm
  have hd := displacement_bound hu hv hO hx hy hbest
  have ht : |u-l/2| < l/4 := by
    apply (mul_lt_mul_iff_right₀ hl).mp
    grind
  have := abs_lt.mp ht
  exact ⟨hbest.trans_lt hm, by grind, by grind, hd⟩

/-- A cut carries the path value as well as the location. Two values at one
location can represent the two allocations of an observation. -/
structure Knot where
  t : ℝ
  z : ℝ

noncomputable def cost (a b : Knot) := loss (b.t - a.t) (b.z - a.z)
noncomputable def after (a b c : Knot) := cost a c + cost c b

/-- The selector only needs to be optimal when a strict improvement exists.
In particular it need not return an optimizer on a stopped interval. -/
structure Rule where
  valid : Knot → Prop
  pick : Knot → Knot → Knot
  midpoint : ∀ {a b}, valid a → valid b → a.t < b.t →
    ∃ m, valid m ∧ m.t = (a.t + b.t)/2
  optimal : ∀ {a b c}, valid a → valid b → valid c → a.t < c.t → c.t < b.t →
    after a b c < cost a b →
    valid (pick a b) ∧ a.t < (pick a b).t ∧ (pick a b).t < b.t ∧
    after a b (pick a b) ≤ after a b c

/-- The acceptance test from the truncated greedy algorithm. -/
def Accept (g : Rule) (a b : Knot) : Prop :=
  1 ≤ b.t - a.t ∧ after a b (g.pick a b) < cost a b ∧
  a.t + (b.t-a.t)/4 < (g.pick a b).t ∧ (g.pick a b).t < b.t - (b.t-a.t)/4

/-- Only bounds on valid path heights are required, including at jumps. -/
def Osc (g : Rule) (lo hi O : ℝ) : Prop :=
  ∀ x y, g.valid x → g.valid y → lo ≤ x.t → x.t ≤ hi →
    lo ≤ y.t → y.t ≤ hi → |x.z - y.z| ≤ O

theorem accepted_of_osc {g : Rule} {a b : Knot} {O : ℝ}
    (ha : g.valid a) (hb : g.valid b) (hl : 1 ≤ b.t - a.t)
    (ho : 0 ≤ O) (hs : 16*O < (b.t-a.t)^2) (hw : Osc g a.t b.t O) :
    g.valid (g.pick a b) ∧ Accept g a b ∧
    (b.t-a.t) * |(g.pick a b).t - (a.t+b.t)/2| ≤ 4*O := by
  have hab : a.t < b.t := by grind
  obtain ⟨m,hm,hm'⟩ := g.midpoint ha hb hab
  have h₁ : |m.z-a.z| ≤ O := hw m a hm ha (by grind) (by grind) (by grind) (by grind)
  have h₂ : |b.z-m.z| ≤ O := hw b m hb hm (by grind) (by grind) (by grind) (by grind)
  have h₃ : after a b m < cost a b := by
    unfold after cost
    rw [show m.t-a.t = (b.t-a.t)/2 by grind, show b.t-m.t = (b.t-a.t)/2 by grind,
      show b.z-a.z = m.z-a.z + (b.z-m.z) by grind]
    exact mid_acceptable (by grind) ho (by grind) h₁ h₂
  obtain ⟨hp,hu,hv,hbest⟩ := g.optimal ha hb hm (by grind) (by grind) h₃
  unfold after cost at hbest
  rw [show m.t-a.t = (b.t-a.t)/2 by grind, show b.t-m.t = (b.t-a.t)/2 by grind,
      show b.t-(g.pick a b).t = (b.t-a.t) - ((g.pick a b).t-a.t) by grind,
      show b.z-(g.pick a b).z = (b.z-a.z) - ((g.pick a b).z-a.z) by grind,
      show b.z-m.z = (b.z-a.z) - (m.z-a.z) by grind] at hbest
  have hh : |(b.z-a.z) - (m.z-a.z)| ≤ O := by
    rw [show b.z-a.z-(m.z-a.z) = b.z-m.z by grind]
    exact h₂
  obtain ⟨hi,hlft,hrgt,hd⟩ := greedy_displacement (by grind) (by grind) ho hs h₁ hh hbest
  refine ⟨hp, ⟨hl,?_,by grind,by grind⟩,?_⟩
  · unfold cost after
    unfold cost
    rw [show b.t-(g.pick a b).t = (b.t-a.t) - ((g.pick a b).t-a.t) by grind,
        show b.z-(g.pick a b).z = (b.z-a.z) - ((g.pick a b).z-a.z) by grind]
    exact hi
  · rw [show (g.pick a b).t-(a.t+b.t)/2 = ((g.pick a b).t-a.t)-(b.t-a.t)/2 by grind]
    exact hd

/-- A fourth-power formulation of O ≤ l^(3/4) avoids noninteger powers.
At relative tolerance t with l*t^4 ≥ 1 it implies O ≤ l*t. -/
theorem osc_ratio {O l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    (h : 1 ≤ l*t^4) (hO : O^4 ≤ l^3) : O ≤ l*t := by
  apply le_of_sq_le_sq _ (mul_nonneg hl.le ht)
  apply le_of_sq_le_sq _ (sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left h (pow_nonneg hl.le 3)
  grind

def Good (g : Rule) (x l : ℝ) : Prop :=
  ∃ O : ℝ, 0 ≤ O ∧ O^4 ≤ l^3 ∧ Osc g (x-l) (x+2*l) O

theorem one_level {g : Rule} {a b : Knot} {x l t : ℝ}
    (ha : g.valid a) (hb : g.valid b) (hl : 512 ≤ l)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 1 ≤ l*t^4)
    (ea : |a.t-x| ≤ 56*t) (eb : |b.t-(x+l)| ≤ 56*t)
    (hw : Good g x l) :
    g.valid (g.pick a b) ∧ Accept g a b ∧
    |(g.pick a b).t - (x+l/2)| ≤ 64*t := by
  obtain ⟨O,hO,hO',hwin⟩ := hw
  have e₁ := abs_le.mp ea
  have e₂ := abs_le.mp eb
  have hr : l/2 ≤ b.t-a.t := by grind
  have hl' : 0 < l := by grind
  have hx : Osc g a.t b.t O := by
    intro y z hy hz h₁ h₂ h₃ h₄
    exact hwin y z hy hz (by grind) (by grind) (by grind) (by grind)
  have ho := osc_ratio hl' ht hs hO'
  have ht₁ := mul_le_mul_of_nonneg_left ht' hl'.le
  have hs₁ : 16 * O < (b.t-a.t)^2 := by
    have := pow_le_pow_left₀ (show 0 ≤ l/2 by grind) hr 2
    have := mul_le_mul_of_nonneg_right hl hl'.le
    grind
  obtain ⟨hp,hA,hd⟩ := accepted_of_osc ha hb (by grind) hO hs₁ hx
  have hu : |(g.pick a b).t - (a.t+b.t)/2| ≤ 8*t := by
    apply (mul_le_mul_iff_right₀ (show 0 < b.t-a.t by grind)).mp
    have := mul_le_mul_of_nonneg_right hr ht
    grind
  refine ⟨hp,hA,abs_le.mpr ?_⟩
  have := abs_le.mp hu
  grind

/-- The nominal parent of the target split has width L. A word gives the
sequence of left (false) or right (true) child choices from the root. -/
noncomputable def span (L : ℝ) : List Bool → ℝ
  | [] => L
  | _ :: w => 2 * span L w

noncomputable def budget (r : ℝ) : List Bool → ℝ
  | [] => r
  | _ :: w => (7/8) * budget r w

/-- The target nominal midpoint, independent of the path. -/
noncomputable def target (L : ℝ) (x : ℝ) : List Bool → ℝ
  | [] => x + L/2
  | false :: w => target L x w
  | true :: w => target L (x + span L w) w

/-- Deterministic enlarged-window tests only along this nominal word. -/
def Clean (g : Rule) (L : ℝ) (x : ℝ) : List Bool → Prop
  | [] => Good g x L
  | false :: w => Good g x (2 * span L w) ∧ Clean g L x w
  | true :: w => Good g x (2 * span L w) ∧ Clean g L (x + span L w) w

open Classical in
/-- Trace the *actual* greedy branch. A rejected cut gives none for this
word and all its continuations. -/
noncomputable def run (g : Rule) (a b : Knot) (word : List Bool) : Option Knot :=
  if Accept g a b then
    match word with
    | [] => some (g.pick a b)
    | false :: w => run g a (g.pick a b) w
    | true :: w => run g (g.pick a b) b w
  else none

theorem span_eq (L : ℝ) (w : List Bool) : span L w = 2^w.length * L := by
  induction w with
  | nil => simp [span]
  | cons b w ih =>
    rw [span, ih, List.length_cons, pow_succ]
    grind

set_option maxRecDepth 16000 in
private theorem budget_spec {L r : ℝ} (hL : 512 ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (h : 1 ≤ L*r^4) (w : List Bool) :
    512 ≤ span L w ∧ 0 ≤ budget r w ∧ budget r w ≤ 1 ∧
    1 ≤ span L w * budget r w ^ 4 := by
  induction w with
  | nil => exact ⟨hL,hr,hr',h⟩
  | cons b w ih =>
    rw [span,budget]
    grind

private theorem descend {g : Rule} {L r : ℝ} (hL : 512 ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 1 ≤ L*r^4)
    (word : List Bool) {x : ℝ} {a b : Knot}
    (ha : g.valid a) (hb : g.valid b)
    (ea : |a.t-x| ≤ 56 * budget r word)
    (eb : |b.t-(x + span L word)| ≤ 56 * budget r word)
    (hw : Clean g L x word) :
    ∃ c, run g a b word = some c ∧ g.valid c ∧ |c.t - target L x word| ≤ 64*r := by
  induction word generalizing x a b with
  | nil =>
    rw [budget] at ea
    rw [budget,span] at eb
    rw [Clean] at hw
    obtain ⟨hp,hacc,hd⟩ := one_level ha hb hL hr hr' hs ea eb hw
    refine ⟨g.pick a b, ?_, hp, ?_⟩
    · rw [run, ite_eq_left hacc]
    · rw [target]
      exact hd
  | cons d w ih =>
    obtain ⟨hl,ht,ht',hscale⟩ := budget_spec hL hr hr' hs (d::w)
    have hh : Good g x (span L (d::w)) := by
      cases d <;> rw [Clean] at hw <;> exact hw.1
    obtain ⟨hp,hacc,hd⟩ := one_level ha hb hl ht ht' hscale ea eb hh
    rw [span, budget] at hd
    rw [budget] at ea
    rw [span,budget] at eb
    have hw' : 0 ≤ budget r w := (budget_spec hL hr hr' hs w).2.1
    have hp' : |(g.pick a b).t-(x+span L w)| ≤ 56 * budget r w := by
      rw [show x + span L w = x + 2 * span L w / 2 by grind]
      grind
    cases d
    · rw [Clean] at hw
      rw [run, ite_eq_left hacc, target]
      exact ih ha hp (by grind) hp' hw.2
    · rw [Clean] at hw
      rw [run, ite_eq_left hacc, target]
      apply ih hp hb hp' _ hw.2
      rw [show x + span L w + span L w = x + 2 * span L w by grind]
      grind

/-- If each enlarged nominal window along the word has oscillation at
most the three-quarter power of its nominal length, the truncated rule
accepts the entire word and retains a cut at distance ≤ 64 r from the
target midpoint. One can take r equal to the inverse fourth root of L. -/
theorem chain_displacement {g : Rule} {L r : ℝ} (hL : 512 ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 1 ≤ L*r^4)
    (word : List Bool) {a b : Knot} (ha : g.valid a) (hb : g.valid b)
    (hlen : b.t - a.t = 2^word.length * L)
    (hw : Clean g L a.t word) :
    ∃ c, run g a b word = some c ∧ g.valid c ∧ |c.t - target L a.t word| ≤ 64*r := by
  have ht := (budget_spec hL hr hr' hs word).2.1
  apply descend hL hr hr' hs word ha hb _ _ hw
  · rw [sub_self,abs_zero]
    grind
  · rw [span_eq, ← hlen, show a.t + (b.t-a.t) = b.t by grind, sub_self, abs_zero]
    grind

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One deterministic enlarged-window oscillation envelope per location and
length. It need only control the input outside a single common exceptional
set. Its moment bound is unconditional. -/
def WindowMoments (μ : Measure Ω) (g : Ω → Rule) (bad : Set Ω)
    (p : ℕ) (C L : ℝ) : Prop :=
  ∀ x l : ℝ, L ≤ l → ∃ O : Ω → ℝ,
    (∀ ω, 0 ≤ O ω) ∧
    (∀ ω, ω ∉ bad → Osc (g ω) (x-l) (x+2*l) (O ω)) ∧
    Integrable (fun ω => O ω ^ (4*p)) μ ∧
    (∫ ω, O ω ^ (4*p) ∂μ) ≤ C * l^(2*p)

variable {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → Rule}
  {bad : Set Ω} {p : ℕ} {C L : ℝ}

theorem window_probability (m : WindowMoments μ g bad p C L)
    (hL : 0 < L) (x l : ℝ) (hl : L ≤ l) :
    μ.real {ω | ω ∉ bad ∧ ¬ Good (g ω) x l} ≤ C / l^p := by
  obtain ⟨O,hn,hg,hi,hm⟩ := m x l hl
  have hpos := hL.trans_le hl
  have ht : {ω | ω ∉ bad ∧ ¬ Good (g ω) x l} ⊆ {ω | l^(3*p) ≤ O ω^(4*p)} := by
    rintro ω ⟨hw,hfail⟩
    have ht : l^3 < O ω^4 :=
      lt_of_not_ge fun h => hfail ⟨O ω,hn ω,h,hg ω hw⟩
    change l^(3*p) ≤ O ω^(4*p)
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hpos.le 3) ht.le p
  refine (measureReal_mono ht).trans ?_
  have hm' := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => pow_nonneg (hn ω) (4*p))) hi (l^(3*p))).trans hm
  apply (le_div_iff₀ (pow_pos hpos p)).mpr
  apply (mul_le_mul_iff_left₀ (pow_pos hpos (2*p))).mp
  rw [mul_assoc, ← pow_add, show p + 2*p = 3*p by omega, mul_comm _ (l^(3*p))]
  exact hm'

private theorem scale_decay {s : ℝ} (hs : 0 < s) (hp : 1 ≤ p) (hC : 0 ≤ C) :
    2 * (C / (2*s)^p) ≤ C / s^p := by
  have h : (2:ℝ) ≤ 2^p := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by grind) hp
  have h₂ := mul_le_mul_of_nonneg_right h (pow_nonneg hs.le p)
  rw [← mul_pow] at h₂
  have h₃ := div_le_div_of_nonneg_left hC
    (show 0 < 2 * s^p from mul_pos (by grind) (pow_pos hs p)) h₂
  have h₄ : 2 * (C / (2 * s^p)) = C / s^p := by
    rw [← mul_div_assoc, mul_div_mul_left C (s^p) (by grind : (2:ℝ) ≠ 0)]
  exact (mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ 2 by grind)).trans_eq h₄

private theorem span_large {L : ℝ} (hL : 0 < L) (w : List Bool) : L ≤ span L w := by
  rw [span_eq]
  exact le_mul_of_one_le_left hL.le (one_le_pow₀ (by grind))


/-- The geometric tail left unused after a finite word pays for the
next ancestor. No independence of windows is assumed. -/
private theorem clean_estimate (m : WindowMoments μ g bad p C L)
    (hL : 0 < L) (hp : 1 ≤ p) (hC : 0 ≤ C) (x : ℝ) (w : List Bool) :
    μ.real {ω | ω ∉ bad ∧ ¬ Clean (g ω) L x w} + C/(span L w)^p ≤ 2*C/L^p := by
  induction w generalizing x with
  | nil =>
    simp only [span, Clean]
    have := window_probability m hL x L le_rfl
    rw [mul_div_assoc]
    grind
  | cons d w ih =>
    let y := if d then x + span L w else x
    have hsmall := span_large hL w
    have hlarge : L ≤ 2*span L w := by grind
    have hh := window_probability m hL x (2*span L w) hlarge
    have ht := ih y
    have hsub : {ω | ω ∉ bad ∧ ¬ Clean (g ω) L x (d::w)} ⊆
        {ω | ω ∉ bad ∧ ¬ Good (g ω) x (2*span L w)} ∪
        {ω | ω ∉ bad ∧ ¬ Clean (g ω) L y w} := by
      rintro ω ⟨hw,ha⟩
      by_cases hc : Good (g ω) x (2*span L w)
      · right
        refine ⟨hw, fun h => ha ?_⟩
        cases d <;> exact ⟨hc, h⟩
      · exact Or.inl ⟨hw,hc⟩
    have hb := ((measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add hh le_rfl)
    have hd := scale_decay (hL.trans_le hsmall) hp hC
    rw [span]
    grind

/-- Displacement tails from deterministic-window moments, allowing a single
exceptional event for a fitted slope. For outer measure, measurability of
the optimizer or tie convention need not be assumed. -/
theorem chain_probability (m : WindowMoments μ g bad p C L)
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hL : 512 ≤ L)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 1 ≤ L*r^4)
    (word : List Bool) (x : ℝ) (a b : Ω → Knot)
    (hroot : ∀ ω, ω ∉ bad → (g ω).valid (a ω) ∧ (g ω).valid (b ω) ∧
      (a ω).t = x ∧ (b ω).t - (a ω).t = 2^word.length * L) :
    μ.real {ω | ¬∃ c, run (g ω) (a ω) (b ω) word = some c ∧
      (g ω).valid c ∧ |c.t - target L x word| ≤ 64*r} ≤ μ.real bad + 2*C/L^p := by
  have hl : 0 < L := by grind
  have hb := clean_estimate m hl hp hC x word
  have hnn := div_nonneg hC (pow_nonneg (hl.trans_le (span_large hl word)).le p)
  have hc : μ.real {ω | ω ∉ bad ∧ ¬ Clean (g ω) L x word} ≤ 2*C/L^p :=
    (le_add_of_nonneg_right hnn).trans hb
  refine le_trans (measureReal_mono (s₂ := bad ∪ {ω | ω ∉ bad ∧ ¬ Clean (g ω) L x word}) ?_)
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hc))
  intro ω hmiss
  by_cases h : ω ∈ bad
  · exact Or.inl h
  · right
    refine ⟨h,fun hw => hmiss ?_⟩
    obtain ⟨ha,hb',hx,hlen⟩ := hroot ω h
    rw [← hx] at hw ⊢
    exact chain_displacement hL hr hr' hs word ha hb' hlen hw

/-- The inverse fourth-root specialization of chain_probability.
Choosing p = 1 gives a bound by 2C/L plus the exceptional event. -/
theorem chain_probability_fourth_root (m : WindowMoments μ g bad p C L)
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hL : 512 ≤ L)
    (word : List Bool) (x : ℝ) (a b : Ω → Knot)
    (hroot : ∀ ω, ω ∉ bad → (g ω).valid (a ω) ∧ (g ω).valid (b ω) ∧
      (a ω).t = x ∧ (b ω).t - (a ω).t = 2^word.length * L) :
    μ.real {ω | ¬∃ c, run (g ω) (a ω) (b ω) word = some c ∧
      (g ω).valid c ∧ |c.t - target L x word| ≤ 64 / √(√L)} ≤ μ.real bad + 2*C/L^p := by
  have hl : 0 < L := by grind
  have hh : 1 ≤ √(√L) := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by grind))
  have he : (√(√L))^4 = L := by
    rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hl.le]
  have hs : 1 ≤ L * (√(√L))⁻¹ ^ 4 := by
    rw [inv_pow, he, mul_inv_cancel₀ hl.ne']
  simp only [div_eq_mul_inv (64:ℝ) (√(√L))]
  exact chain_probability m hp hC hL (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (inv_le_one_of_one_le₀ hh) hs word x a b hroot

#print axioms split_gain
#print axioms greedy_displacement
#print axioms chain_displacement
#print axioms chain_probability_fourth_root

end GreedyDisplacement
