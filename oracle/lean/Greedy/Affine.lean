import Greedy.Displacement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Affine pilot loss on a sample bin

The endpoints store cumulative observation counts. At an observation the
choice of the cumulative count encodes the allocation. All identities
are pathwise, including for data-dependent endpoints and slopes.
-/

open MeasureTheory
noncomputable section
namespace GreedyAffine

def line (c x : ℝ) : ℝ := 1 + c * (x - 1/2)
def cdf (c x : ℝ) : ℝ := x + c * (x^2 - x) / 2

theorem integral_line (c l r : ℝ) :
    (∫ x in l..r, line c x) = cdf c r - cdf c l := by
  simp_rw [show ∀ x, line c x = (1-c/2) + c*x by intro x; unfold line; ring]
  have hi : IntervalIntegrable (fun x => c*x) volume l r :=
    (continuous_const.mul continuous_id).intervalIntegrable l r
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
  unfold cdf
  ring

theorem line_mass (c : ℝ) : (∫ x in (0:ℝ)..1, line c x) = 1 := by
  rw [integral_line, cdf, cdf]
  ring

/-- Exact affine approximation error, including the constant-line case. -/
theorem integrated_square (c l r h : ℝ) :
    (∫ x in l..r, (h - line c x)^2) =
      c^2 * (r-l)^3/12 + (r-l)*(h - line c ((l+r)/2))^2 := by
  let A := h-1+c/2
  have he (x : ℝ) : (h - line c x)^2 = A^2 + (-2*A*c)*x + c^2*x^2 := by
    unfold A line
    ring
  simp_rw [he]
  have hlin : IntervalIntegrable (fun x => (-2*A*c)*x) volume l r :=
    (continuous_const.mul continuous_id).intervalIntegrable l r
  have hquad : IntervalIntegrable (fun x => c^2*x^2) volume l r :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable l r
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hlin) hquad,
    intervalIntegral.integral_add intervalIntegrable_const hlin,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  unfold A
  norm_num
  ring

/-- One count can be either side of a jump. The graph of allowed counts
is external to the loss identity. -/
structure Endpoint where
  x : ℝ
  k : ℕ

def mass (n : ℕ) (l r : Endpoint) : ℝ := ((r.k:ℝ) - l.k)/n

theorem mass_eq {n : ℕ} {l r : Endpoint} (h : l.k ≤ r.k) :
    mass n l r = ((r.k - l.k : ℕ) : ℝ)/n := by
  rw [mass, Nat.cast_sub h]

/-- Empirical height uses the global sample size n. -/
def binLoss (c : ℝ) (n : ℕ) (l r : Endpoint) : ℝ :=
  ∫ x in l.x..r.x, (mass n l r / (r.x-l.x) - line c x)^2

theorem binLoss_eq (c : ℝ) (n : ℕ) {l r : Endpoint} (hlr : l.x < r.x) :
    binLoss c n l r = c^2 * (r.x-l.x)^3/12 +
      (mass n l r - (cdf c r.x - cdf c l.x))^2 / (r.x-l.x) := by
  rw [binLoss, integrated_square]
  have hw := sub_pos.mpr hlr
  unfold line cdf
  field_simp
  ring

/-- Count process in natural coordinates, evaluated at t = T * e.x. -/
def residual (b T : ℝ) (n : ℕ) (e : Endpoint) : ℝ :=
  ((e.k:ℝ) - n * cdf b e.x) / T

/-- Pilot process expressed using the true centered counts and the drift.
No independence of c and the sample enters this definition. -/
def pilotPath (b c T : ℝ) (n : ℕ) (e : Endpoint) : ℝ :=
  (residual b T n e + T^2 * (cdf b e.x - cdf c e.x))/c

def knot (b c T : ℝ) (n : ℕ) (e : Endpoint) : GreedyDisplacement.Knot :=
  ⟨T * e.x, pilotPath b c T n e⟩

theorem pilotPath_eq {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (b c : ℝ) (e : Endpoint) :
    pilotPath b c T n e = residual c T n e / c := by
  unfold pilotPath residual
  rw [hn]
  congr 1
  field_simp
  ring

theorem residual_increment {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (b : ℝ) (l r : Endpoint) :
    residual b T n r - residual b T n l =
      T^2 * (mass n l r - (cdf b r.x - cdf b l.x)) := by
  unfold residual mass
  rw [hn]
  field_simp
  ring

/-- The cost used by the global refit. No division by the slope is needed. -/
theorem scaled_binLoss {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (b : ℝ) {l r : Endpoint} (hlr : l.x < r.x) :
    (n:ℝ) * binLoss b n l r = b^2 * (T * (r.x-l.x))^3 / 12 +
      (residual b T n r - residual b T n l)^2 / (T * (r.x-l.x)) := by
  rw [binLoss_eq b n hlr, residual_increment hT hn, hn]
  have hw := sub_pos.mpr hlr
  field_simp

/-- Exact bridge to the normalized bin score used for greedy splitting. -/
theorem scaled_pilot_cost {T c : ℝ} {n : ℕ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (b : ℝ) (hc : c ≠ 0) {l r : Endpoint} (hlr : l.x < r.x) :
    ((n:ℝ)/c^2) * binLoss c n l r =
      GreedyDisplacement.cost (knot b c T n l) (knot b c T n r) := by
  rw [div_mul_eq_mul_div, scaled_binLoss hT hn c hlr]
  unfold GreedyDisplacement.cost knot GreedyDisplacement.loss
  dsimp only
  rw [pilotPath_eq hT hn, pilotPath_eq hT hn, ← sub_div, ← mul_sub]
  have hw := sub_pos.mpr hlr
  field_simp

def children (c : ℝ) (n : ℕ) (l r m : Endpoint) : ℝ :=
  binLoss c n l m + binLoss c n m r

theorem scaled_children {T c : ℝ} {n : ℕ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (b : ℝ) (hc : c ≠ 0) {l m r : Endpoint} (hlm : l.x < m.x) (hmr : m.x < r.x) :
    ((n:ℝ)/c^2) * children c n l r m =
      GreedyDisplacement.after (knot b c T n l) (knot b c T n r) (knot b c T n m) := by
  rw [children, mul_add, scaled_pilot_cost hT hn b hc hlm, scaled_pilot_cost hT hn b hc hmr]
  rfl

/-- Comparison of a cut to doing nothing, expressed directly in the
empirical squared errors of the original bins. -/
theorem improves_iff {T c : ℝ} {n : ℕ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (b : ℝ) (hc : c ≠ 0) {l m r : Endpoint} (hlm : l.x < m.x) (hmr : m.x < r.x) :
    GreedyDisplacement.after (knot b c T n l) (knot b c T n r) (knot b c T n m) <
      GreedyDisplacement.cost (knot b c T n l) (knot b c T n r) ↔
    children c n l r m < binLoss c n l r := by
  rw [← scaled_children hT hn b hc hlm hmr, ← scaled_pilot_cost hT hn b hc (hlm.trans hmr)]
  exact mul_lt_mul_iff_right₀ (div_pos (hn.symm ▸ pow_pos hT 3) (sq_pos_of_ne_zero hc))

/-- Ordering including ties, hence valid for any minimizing choice. -/
theorem comparison_iff {T c : ℝ} {n : ℕ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (b : ℝ) (hc : c ≠ 0) {l m k r : Endpoint}
    (hlm : l.x < m.x) (hmr : m.x < r.x) (hlk : l.x < k.x) (hkr : k.x < r.x) :
    GreedyDisplacement.after (knot b c T n l) (knot b c T n r) (knot b c T n m) ≤
      GreedyDisplacement.after (knot b c T n l) (knot b c T n r) (knot b c T n k) ↔
    children c n l r m ≤ children c n l r k := by
  rw [← scaled_children hT hn b hc hlm hmr, ← scaled_children hT hn b hc hlk hkr]
  exact mul_le_mul_iff_right₀ (div_pos (hn.symm ▸ pow_pos hT 3) (sq_pos_of_ne_zero hc))

/-- A selector is stated in original coordinates and minimizes integrated
squared error. Here valid encodes admissible cumulative counts. -/
structure Selector (c : ℝ) (n : ℕ) where
  valid : Endpoint → Prop
  choose : Endpoint → Endpoint → Endpoint
  midpoint : ∀ {a d}, valid a → valid d → a.x < d.x →
    ∃ m, valid m ∧ m.x = (a.x + d.x)/2
  optimal : ∀ {a d m}, valid a → valid d → valid m → a.x < m.x → m.x < d.x →
    children c n a d m < binLoss c n a d →
    valid (choose a d) ∧ a.x < (choose a d).x ∧ (choose a d).x < d.x ∧
    children c n a d (choose a d) ≤ children c n a d m

theorem knot_injective {T c : ℝ} {n : ℕ} (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (b : ℝ) (hc : c ≠ 0) : Function.Injective (knot b c T n) := by
  rintro ⟨x,k⟩ ⟨y,j⟩ h
  have hx : T*x = T*y := congrArg GreedyDisplacement.Knot.t h
  have hxy := mul_left_cancel₀ hT.ne' hx
  subst y
  have hz := congrArg GreedyDisplacement.Knot.z h
  change pilotPath b c T n ⟨x,k⟩ = pilotPath b c T n ⟨x,j⟩ at hz
  rw [pilotPath_eq hT hn, pilotPath_eq hT hn] at hz
  have hh := (div_left_inj₀ hc).mp hz
  unfold residual at hh
  have hk := (div_left_inj₀ hT.ne').mp hh
  have he : (k:ℝ) = j := sub_left_injective hk
  have he' := Nat.cast_injective (R := ℝ) he
  subst j
  rfl

private instance : Nonempty Endpoint := ⟨⟨0,0⟩⟩

/-- Transport a selector on the original count graph into the input of
the branch-displacement theorem. Only the values on valid pairs matter. -/
def Selector.toRule {T c : ℝ} {n : ℕ} (s : Selector c n)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (b : ℝ) (hc : c ≠ 0) :
    GreedyDisplacement.Rule where
  valid P := ∃ a, s.valid a ∧ knot b c T n a = P
  pick P Q := knot b c T n (s.choose (Function.invFun (knot b c T n) P)
    (Function.invFun (knot b c T n) Q))
  midpoint := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨d,hd,rfl⟩ h
    change T*a.x < T*d.x at h
    obtain ⟨m,hm,hx⟩ := s.midpoint ha hd ((mul_lt_mul_iff_right₀ hT).mp h)
    refine ⟨knot b c T n m, ⟨m,hm,rfl⟩, ?_⟩
    change T*m.x = (T*a.x + T*d.x)/2
    rw [hx]
    ring
  optimal := by
    rintro _ _ _ ⟨a,ha,rfl⟩ ⟨d,hd,rfl⟩ ⟨m,hm,rfl⟩ h₁ h₂ hgain
    change T*a.x < T*m.x at h₁
    change T*m.x < T*d.x at h₂
    have ham := (mul_lt_mul_iff_right₀ hT).mp h₁
    have hmd := (mul_lt_mul_iff_right₀ hT).mp h₂
    obtain ⟨hok,hleft,hright,hbest⟩ :=
      s.optimal ha hd hm ham hmd ((improves_iff hT hn b hc ham hmd).mp hgain)
    have he := Function.leftInverse_invFun (knot_injective hT hn b hc)
    rw [he a, he d]
    exact ⟨⟨s.choose a d,hok,rfl⟩, mul_lt_mul_of_pos_left hleft hT,
      mul_lt_mul_of_pos_left hright hT,
      (comparison_iff hT hn b hc hleft hright ham hmd).mpr hbest⟩

theorem Selector.toRule_pick {T c : ℝ} {n : ℕ} (s : Selector c n)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (b : ℝ) (hc : c ≠ 0) (l r : Endpoint) :
    (s.toRule hT hn b hc).pick (knot b c T n l) (knot b c T n r) =
      knot b c T n (s.choose l r) := by
  have he := Function.leftInverse_invFun (knot_injective hT hn b hc)
  dsimp only [Selector.toRule]
  rw [he l, he r]

/-- Variation of the deterministic pilot correction in t = T*x units. -/
theorem drift_bound {x y T : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hT : 0 < T) (b c : ℝ) :
    |T^2 * ((cdf b x - cdf c x) - (cdf b y - cdf c y))| ≤
      T * |b-c| / 2 * |T*x - T*y| := by
  have hh : |x+y-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
  rw [show T^2 * ((cdf b x - cdf c x) - (cdf b y - cdf c y)) =
      (T * (b-c) / 2 * (T*x-T*y)) * (x+y-1) by unfold cdf; ring]
  rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hT, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact mul_le_of_le_one_right (by positivity) hh

theorem pilot_increment_bound {T c : ℝ} {n : ℕ} (b : ℝ) (hc : 0 < c)
    (hT : 0 < T) {l r : Endpoint} (hl : l.x ∈ Set.Icc (0:ℝ) 1)
    (hr : r.x ∈ Set.Icc (0:ℝ) 1) :
    |pilotPath b c T n l - pilotPath b c T n r| ≤
      (|residual b T n l - residual b T n r| + T * |b-c| / 2 * |T*l.x-T*r.x|)/c := by
  unfold pilotPath
  rw [← sub_div, abs_div, abs_of_pos hc, add_sub_add_comm, ← mul_sub]
  exact div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add le_rfl (drift_bound hl hr hT b c))) hc.le

/-- A pathwise oscillation estimate for the transported rule. -/
theorem Selector.osc {T c : ℝ} {n : ℕ} (s : Selector c n)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (b : ℝ) (hc : 0 < c)
    (hs : ∀ e, s.valid e → e.x ∈ Set.Icc (0:ℝ) 1) {lo hi O : ℝ}
    (hO : ∀ l r, s.valid l → s.valid r → lo ≤ T*l.x → T*l.x ≤ hi →
      lo ≤ T*r.x → T*r.x ≤ hi → |residual b T n l - residual b T n r| ≤ O) :
    GreedyDisplacement.Osc (s.toRule hT hn b hc.ne') lo hi
      ((O + T * |b-c| / 2 * (hi-lo))/c) := by
  rintro _ _ ⟨l,hl,rfl⟩ ⟨r,hr,rfl⟩ h₁ h₂ h₃ h₄
  change lo ≤ T*l.x at h₁
  change T*l.x ≤ hi at h₂
  change lo ≤ T*r.x at h₃
  change T*r.x ≤ hi at h₄
  have hd : |T*l.x-T*r.x| ≤ hi-lo := abs_le.mpr (by constructor <;> linarith)
  exact (pilot_increment_bound (n := n) b hc hT (hs l hl) (hs r hr)).trans
    (div_le_div_of_nonneg_right
      (add_le_add (hO l r hl hr h₁ h₂ h₃ h₄)
        (mul_le_mul_of_nonneg_left hd (by positivity))) hc.le)

#print axioms binLoss_eq
#print axioms scaled_binLoss
#print axioms scaled_pilot_cost
#print axioms Selector.toRule
#print axioms Selector.toRule_pick
#print axioms Selector.osc

end GreedyAffine
