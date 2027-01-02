module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Deterministic spacing from the three local block comparisons.
All costs are expressed in units of the main penalty scale L. The price P
is λ/L and ε bounds the total comparison error for each replacement. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeCubic
open Real Finset

variable {ι : Type*} {S : Finset ι} {x : ι → ℝ} {i j : ι}
  {a P ε m s r R : ℝ}

/-- Equal spacings of total length d with j bins. -/
def equal (a P d j : ℝ) := j*P + a^2*d^3/(12*j^2)

/-- Current cost with one charge per collapsed interval. -/
def cost (S : Finset ι) (x : ι → ℝ) (a P : ℝ) :=
  S.card*P + a^2*(∑ i ∈ S, x i ^ 3)/12

structure Block (S : Finset ι) (x : ι → ℝ) (m s : ℝ) : Prop where
  card : (S.card:ℝ) = m
  large : 2 ≤ m
  nonneg : ∀ i ∈ S, 0 ≤ x i
  total : ∑ i ∈ S, x i = m*s

structure Comparisons (S : Finset ι) (x : ι → ℝ) (m s a P ε : ℝ) : Prop
    extends Block S x m s where
  same : cost S x a P ≤ equal a P (m*s) m + ε
  more : cost S x a P ≤ equal a P (m*s) (m+1) + ε
  less : cost S x a P ≤ equal a P (m*s) (m-1) + ε

theorem Block.pos (h : Block S x m s) : 0 < m := by linarith [h.large]

theorem Block.mean_nonneg (h : Block S x m s) : 0 ≤ s :=
  nonneg_of_mul_nonneg_right (h.total ▸ sum_nonneg h.nonneg) h.pos

/-- Exact remainder after subtracting the tangent to the cube at the mean. -/
theorem Block.gap (h : Block S x m s) :
    ∑ i ∈ S, (x i-s)^2*(x i+2*s) = ∑ i ∈ S, x i ^ 3 - m*s^3 := by
  calc
    _ = ∑ i ∈ S, (x i^3 - 3*s^2*x i + 2*s^3) := sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,h.total,sum_const,nsmul_eq_mul,h.card]
      ring

/-- Lower bound uniform even when one of the spacings is zero. -/
theorem Block.convexity (h : Block S x m s) :
    (2*s) * (∑ i ∈ S, (x i-s)^2) ≤ ∑ i ∈ S, x i ^ 3 - m*s^3 := by
  rw [← h.gap,mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_comm (2*s)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h.nonneg _ hi)) (sq_nonneg _)

theorem equal_self (hm : 0 < m) (s a P : ℝ) :
    equal a P (m*s) m = m*P + a^2*(m*s^3)/12 := by
  unfold equal
  field_simp

theorem Block.lower (h : Block S x m s) (a P : ℝ) :
    equal a P (m*s) m ≤ cost S x a P := by
  have hh := h.mean_nonneg
  have hl : 0 ≤ 2*s*(∑ i ∈ S, (x i-s)^2) := by positivity
  rw [equal_self h.pos,cost,h.card]
  have hc := sub_nonneg.mp (hl.trans h.convexity)
  gcongr

theorem Comparisons.error_nonneg (h : Comparisons S x m s a P ε) : 0 ≤ ε := by
  linarith only [h.toBlock.lower a P,h.same]

/-- The equal-cardinality comparison controls every spacing simultaneously. -/
theorem Block.dispersion (h : Block S x m s)
    (he : cost S x a P ≤ equal a P (m*s) m + ε) :
    a^2*s*(∑ i ∈ S, (x i-s)^2) ≤ 6*ε := by
  rw [cost,h.card,equal_self h.pos] at he
  linarith only [he,mul_le_mul_of_nonneg_left h.convexity (sq_nonneg a)]

theorem Comparisons.deviation_sq (h : Comparisons S x m s a P ε) (hi : i ∈ S) :
    a^2*s*(x i-s)^2 ≤ 6*ε := by
  refine le_trans ?_ (h.toBlock.dispersion h.same)
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => (x i-s)^2)
    (fun _ _ => sq_nonneg _) hi) (mul_nonneg (sq_nonneg _) h.mean_nonneg)

def lo (m : ℝ) := 12*(m-1)^2/(m*(2*m-1))
def hi (m : ℝ) := 12*(m+1)^2/(m*(2*m+1))

/-- Compare to m+1 equally spaced intervals of the same total length. -/
theorem mean_upper (hm : 2 ≤ m)
    (h : equal a P (m*s) m ≤ equal a P (m*s) (m+1) + ε) :
    a^2*s^3 ≤ hi m * (P+ε) := by
  have h0 : 0 < m := by linarith
  rw [equal_self h0,equal] at h
  rw [hi,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  field_simp at h
  linarith only [h]

/-- Compare to m-1 equally spaced intervals of the same total length. -/
theorem mean_lower (hm : 2 ≤ m)
    (h : equal a P (m*s) m ≤ equal a P (m*s) (m-1) + ε) :
    lo m * (P-ε) ≤ a^2*s^3 := by
  have h0 : 0 < m := by linarith
  have h1 : 0 < m-1 := by linarith
  have h2 : 0 < 2*m-1 := by linarith
  rw [equal_self h0,equal] at h
  rw [lo,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  field_simp at h
  linarith only [h]

theorem Comparisons.bracket (h : Comparisons S x m s a P ε) :
    lo m * (P-ε) ≤ a^2*s^3 ∧ a^2*s^3 ≤ hi m * (P+ε) :=
  ⟨mean_lower h.large ((h.toBlock.lower a P).trans h.less),
    mean_upper h.large ((h.toBlock.lower a P).trans h.more)⟩

theorem lo_bounds (hm : 2 ≤ m) : 6 - 12/m ≤ lo m ∧ 0 ≤ lo m ∧ lo m ≤ 12 := by
  have h0 : 0 < m := by linarith
  have h1 : 0 < 2*m-1 := by linarith
  have h2 : 0 < m*2-1 := by linarith
  unfold lo
  refine ⟨?_,by positivity,?_⟩ <;> field_simp <;> nlinarith

theorem hi_bounds (hm : 2 ≤ m) : hi m ≤ 6 + 12/m ∧ 0 ≤ hi m ∧ hi m ≤ 12 := by
  have h0 : 0 < m := by linarith
  unfold hi
  refine ⟨?_,by positivity,?_⟩ <;> field_simp <;> nlinarith

/-- Dimensionless relative error in the cubed spacing. -/
def radius (m P ε : ℝ) := 2/m + 2*(|P-1|+ε)

theorem cube_error (hm : 2 ≤ m) (hε : 0 ≤ ε)
    (h : lo m * (P-ε) ≤ a^2*s^3 ∧ a^2*s^3 ≤ hi m * (P+ε)) :
    |a^2*s^3 - 6| ≤ 6 * radius m P ε := by
  have hp := abs_nonneg (P-1)
  obtain ⟨hl,hl₀,hl'⟩ := lo_bounds hm
  obtain ⟨hu,hu₀,hu'⟩ := hi_bounds hm
  rw [show 12/m = 6*(2/m) by ring] at hl hu
  rw [abs_le,radius]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (neg_abs_le (P-1)) hl₀
    have h₂ := mul_le_mul_of_nonneg_right hl' (add_nonneg hp hε)
    linarith only [h.1,hl,h₁,h₂]
  · have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (P-1)) hu₀
    have h₂ := mul_le_mul_of_nonneg_right hu' (add_nonneg hp hε)
    linarith only [h.2,hu,h₁,h₂]

/-- No lower bound on the slope is needed for a relative error bound.
It suffices that r is the positive solution of a²r³ = 6. -/
theorem Comparisons.mean_close (h : Comparisons S x m s a P ε)
    (hr : 0 < r) (har : a^2*r^3 = 6) :
    |s-r| ≤ r * radius m P ε := by
  have hs := h.mean_nonneg
  have h₁ : |s-r| * 6 ≤ r * |a^2*s^3 - 6| := by
    calc
      _ = r*(a^2*(r^2 * |s-r|)) := by rw [← har]; ring
      _ ≤ r*(a^2*((s^2 + s*r + r^2) * |s-r|)) := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)
      _ = _ := by
        rw [← har,show a^2*s^3-a^2*r^3 = a^2*((s^2+s*r+r^2)*(s-r)) by ring,
          abs_mul,abs_mul,abs_of_nonneg (sq_nonneg a),
          abs_of_nonneg (by positivity : 0 ≤ s^2+s*r+r^2)]
  linarith only [h₁,mul_le_mul_of_nonneg_left (cube_error h.large h.error_nonneg h.bracket) hr.le]

/-- Even a two-long block has a uniformly positive mean relative to r. -/
theorem Comparisons.half (h : Comparisons S x m s a P ε)
    (har : a^2*r^3 = 6) (hp : 1/2 ≤ P-ε) : r/2 ≤ s := by
  have hm := h.large
  have hl : 2 ≤ lo m := by
    rw [lo,le_div_iff₀ (mul_pos h.pos (by linarith : 0 < 2*m-1))]
    nlinarith
  have hu := (mul_le_mul hl hp (by norm_num) (by linarith)).trans h.bracket.1
  by_contra! hlt
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.mean_nonneg hlt.le 3) (sq_nonneg a)
  linarith only [hu,he,har]

theorem Comparisons.deviation (h : Comparisons S x m s a P ε)
    (hr : 0 < r) (har : a^2*r^3 = 6) (hp : 1/2 ≤ P-ε) (hi : i ∈ S) :
    |x i - s| ≤ r * √(2*ε) := by
  have hε := h.error_nonneg
  have hs := h.half har hp
  have he := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (sq_nonneg a)) (sq_nonneg (x i-s))).trans (h.deviation_sq hi)
  have hh := mul_le_mul_of_nonneg_right he (sq_nonneg r)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)]
  linarith only [hh,congrArg (fun u : ℝ => u*(x i-s)^2) har]

/-- In particular this holds for adjacent spacings. -/
theorem Comparisons.pair (h : Comparisons S x m s a P ε)
    (hr : 0 < r) (har : a^2*r^3 = 6) (hp : 1/2 ≤ P-ε)
    (hi : i ∈ S) (hj : j ∈ S) : |x i - x j| ≤ 2*r*√(2*ε) := by
  have hh := abs_sub_le (x i) s (x j)
  rw [abs_sub_comm s] at hh
  linarith only [hh,h.deviation hr har hp hi,h.deviation hr har hp hj]

theorem Comparisons.close (h : Comparisons S x m s a P ε)
    (hr : 0 < r) (har : a^2*r^3 = 6) (hp : 1/2 ≤ P-ε) (hi : i ∈ S) :
    |x i - r| ≤ r * (√(2*ε) + radius m P ε) := by
  rw [mul_add]
  exact (abs_sub_le (x i) s r).trans
    (add_le_add (h.deviation hr har hp hi) (h.mean_close hr har))

/-- A block error of order √(log L/L) costs only a fourth root of
log L/L in individual or adjacent spacing comparisons. -/
theorem Comparisons.fourth_root {L K : ℝ} (h : Comparisons S x m s a P ε)
    (hr : 0 < r) (har : a^2*r^3 = 6) (hp : 1/2 ≤ P-ε)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (he : ε ≤ K*√(log L/L)) (hi : i ∈ S) (hj : j ∈ S) :
    |x i - x j| ≤ 2*r*√(2*K)*(log L/L)^(1/4:ℝ) := by
  refine (h.pair hr har hp hi hj).trans ?_
  calc
    _ ≤ 2*r*√(2*(K*√(log L/L))) := by gcongr
    _ = _ := by
      rw [← mul_assoc (2:ℝ) K,sqrt_mul (by positivity : 0 ≤ 2*K),← mul_assoc]
      congr 1
      have hn := div_nonneg (log_nonneg hL) (zero_le_one.trans hL)
      rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hn]
      norm_num

/-- For a fixed tolerance choose the number of longs first and subsequently
make the price and comparison errors small. Only an upper bound on the
target spacing is required, uniformly over all slopes and index sets. -/
theorem uniform {η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ δ > (0:ℝ), ∀ {ι : Type*} {S : Finset ι} {x : ι → ℝ} {m s a P ε r : ℝ},
      (M:ℝ) ≤ m → Comparisons S x m s a P ε → 0 < r → r ≤ R → a^2*r^3 = 6 →
      |P-1| ≤ δ → ε ≤ δ → ∀ i ∈ S, |x i-r| < η := by
  let u := min (1/4) (η/(4*R))
  have hu : 0 < u := by unfold u; positivity
  have hu₁ : u ≤ 1/4 := min_le_left ..
  have hu₂ : u ≤ η/(4*R) := min_le_right ..
  obtain ⟨M,hM⟩ := exists_nat_gt (max 2 (2/u))
  have hm : 2 ≤ (M:ℝ) := (le_max_left ..).trans hM.le
  refine ⟨M,by exact_mod_cast hm,u^2/2,by positivity,?_⟩
  intro ι S x m s a P ε r hMm h hr hrR har hp he i hi
  have hmu : 2/m ≤ u := by
    have h₁ : 2/u ≤ m := (le_max_right ..).trans (hM.le.trans hMm)
    rw [div_le_iff₀ hu] at h₁
    rw [div_le_iff₀ h.pos]
    rwa [mul_comm]
  have hρ : radius m P ε ≤ 2*u := by
    unfold radius
    nlinarith
  have hs : √(2*ε) ≤ u := sqrt_le_iff.mpr ⟨hu.le,by linarith⟩
  have hp' : 1/2 ≤ P-ε := by
    unfold radius at hρ
    linarith only [hu₁,hρ,neg_abs_le (P-1),
      show 0 ≤ 2/m from div_nonneg (by norm_num) h.pos.le]
  refine (h.close hr har hp' hi).trans_lt ?_
  have hz := (le_div_iff₀ (by positivity : 0 < 4*R)).mp hu₂
  calc
    _ ≤ R * (3*u) := mul_le_mul hrR (by linarith)
      (by unfold radius; have := h.pos; have := h.error_nonneg; positivity) hR.le
    _ < η := by linarith only [hz,hη]


end OracleCount.Penalised.Extreme.Fast.ShapeCubic
