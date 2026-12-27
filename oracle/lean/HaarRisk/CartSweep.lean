module
public import HaarRisk.CartBranch
public import HaarRisk.CartGrid
import Mathlib.Tactic

/-! One reference Brownian path for a continuum of root lengths.
The Brownian scaling law, adaptive sampling and rounding bounds are
paper inputs. The identities here hold for arbitrary reference data. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Sweep

/-- The physical score after dilating lengths by a and path heights by b.
In the application b = √a. -/
theorem scaled {a b : ℝ} (hb : b^2 = a) (l v B : ℝ) :
    (a*l)^2*v/8 + b*B/v = b*(a*b*l^2*v/8 + B/v) := by
  linear_combination -a*l^2*v/8 * hb

/-- Bias reduction is cubic. Squared split noise is invariant. -/
theorem prices {a b : ℝ} (ha : 0 < a) (hb : b^2 = a) (l x y B : ℝ) :
    (a*l)*(a*x)*(a*y)/4 = a^3*(l*x*y/4) ∧
    (b*B)^2*(a*l)/((a*x)*(a*y)) = B^2*l/(x*y) := by
  constructor
  · ring
  · rw [mul_pow, hb, mul_mul_mul_comm a x a y, mul_mul_mul_comm a (B^2)]
    exact mul_div_mul_left _ _ (by positivity)

/-- A single signed candidate that dominates at both ends of a
parameter interval dominates throughout, for each competitor. -/
theorem endpoints {p u v x y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : |x| ≤ u) (hr : |y| ≤ v) :
    |(1-p)*x+p*y| ≤ (1-p)*u+p*v := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp')]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (by linarith)) (mul_le_mul_of_nonneg_left hr hp)

/-- For fixed node endpoints write the score lines as intercept plus
t times signed geometry, with t = drift * length² / 8. The two
winners may be arbitrary among ties at their respective parameters. -/
theorem slope_order {a b v w t r : ℝ} (ht : t < r)
    (hl : b+t*w ≤ a+t*v) (hr : a+r*v ≤ b+r*w) : v ≤ w := by
  by_contra! h
  linarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)]

/-- As the drift increases a positive winner stays positive and
moves inward in absolute displacement. Before a negative winner the
winning displacement can only have been smaller in absolute value. -/
theorem direction {u x y v w : ℝ} (hu : 0 < u)
    (hx : u*v^2 = u-4*x^2) (hy : u*w^2 = u-4*y^2) (h : v ≤ w) :
    (0 < v → 0 < w ∧ |y| ≤ |x|) ∧ (w < 0 → v < 0 ∧ |x| ≤ |y|) := by
  constructor
  · intro hv
    refine ⟨hv.trans_le h, sq_le_sq.mp ?_⟩
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le h 2) hu.le]
  · intro hw
    refine ⟨h.trans_lt hw, sq_le_sq.mp ?_⟩
    have hs : w^2 ≤ v^2 := by
      simpa using pow_le_pow_left₀ (neg_nonneg.mpr hw.le) (neg_le_neg h) 2
    linarith [mul_le_mul_of_nonneg_left hs hu.le]

/-- Centered witness identity for any drift parameter r. The slope is
written with just one occurrence of r for interval evaluation. -/
theorem witness {u x z v g t w B S H r : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hg : 0 < g)
    (hx : u*v^2 = u-4*x^2) (hz : u*g^2 = u-4*z^2)
    (hs : v*S = r*u*v^2/8 + B + w - (x-z)*t)
    (hh : g*H = r*u*g^2/8 + B) :
    v*(S-H) = w + (x-z)*((x+z)*((4*(B/g)/u-r*v/2)/(v+g))-t) := by
  have he : (4*H/u)/(v+g)*((x-z)*(x+z)) = (g-v)*H := by
    field_simp
    linear_combination H*hx - H*hz
  have hf : (4*(B/g)/u-r*v/2)/(v+g) = (4*H/u)/(v+g)-r/2 := by
    field_simp
    linear_combination -8*hh
  rw [hf]
  linear_combination hs - hh - he + r*hx/8 - r*hz/8

def price (a N G J M K P : ℝ) :=
  min N (a^3*G + max 0 (a^3*J-M) + max 0 (a^3*K-P))

/-- Endpoint enclosures for a node and the two child savings.
The three gains are in reference units. -/
theorem price_le {b a n N g G j J m M k K p P : ℝ}
    (hb : 0 ≤ b) (ha : b ≤ a) (hn : n ≤ N)
    (hg : 0 ≤ g) (hg' : g ≤ G) (hj : 0 ≤ j) (hj' : j ≤ J)
    (hk : 0 ≤ k) (hk' : k ≤ K) (hm : M ≤ m) (hp : P ≤ p) :
    price b n g j m k p ≤ price a N G J M K P := by
  have gain {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : b^3*x ≤ a^3*y :=
    mul_le_mul (pow_le_pow_left₀ hb ha 3) hy hx (by have := hb.trans ha; positivity)
  exact min_le_min hn (add_le_add (add_le_add (gain hg hg')
    (max_le_max le_rfl (sub_le_sub (gain hj hj') hm)))
    (max_le_max le_rfl (sub_le_sub (gain hk hk') hp)))

/-- Count a node only when its whole physical length interval is in band.
Use the upper length in the denominator. -/
theorem contribution {L l h q Q : ℝ}
    (hL : 0 < L) (hl : L/16 ≤ l) (hh : h ≤ 16*L)
    (hle : l ≤ h) (hq : 0 ≤ q) (hq' : q ≤ Q) :
    l ∈ Set.Icc (L/16) (16*L) ∧ L/h*q ≤ L/l*Q := by
  have : 0 < l := by linarith
  exact ⟨⟨hl,hle.trans hh⟩, mul_le_mul (div_le_div_of_nonneg_left hL.le this hle)
    hq' hq (by positivity)⟩

/-- Slab i includes both endpoints. -/
def slab {m : ℕ} (i : Fin m) : Set ℝ :=
  Set.Icc (1 + (i.val:ℝ)/4096) (1 + ((i.val:ℝ)+1)/4096)

theorem cover {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 1 + (m:ℝ)/4096) :
    ∃ i : Fin m, a ∈ slab i := by
  let x := 4096*(a-1)
  have hx : 0 ≤ x := by unfold x; linarith
  by_cases h : ⌊x⌋₊ < m
  · refine ⟨⟨⌊x⌋₊,h⟩, ?_⟩
    change 1 + (⌊x⌋₊:ℝ)/4096 ≤ a ∧ a ≤ 1 + ((⌊x⌋₊:ℝ)+1)/4096
    constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one x, show x = 4096*(a-1) from rfl]
  · have h' : (m:ℝ) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast le_of_not_gt h
    refine ⟨⟨m-1,by omega⟩, ?_⟩
    change 1 + ((m-1:ℕ):ℝ)/4096 ≤ a ∧ a ≤ 1 + (((m-1:ℕ):ℝ)+1)/4096
    rw [Nat.cast_sub hm, Nat.cast_one]
    constructor <;> linarith [Nat.floor_le hx, show x = 4096*(a-1) from rfl]

open MeasureTheory ProbabilityTheory

/-- A single joint decision for an entire continuous length interval.
X i t is the observed lower score for slab i on trial t. Z a t is
its ideal comparator at scale a. Only independence across trials
within a fixed slab is required. -/
theorem joint {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {m : ℕ} (hm : 0 < m) (X : Fin m → ι → Ω → ℝ) (Z : ℝ → ι → Ω → ℝ)
    (bad : ι → Set Ω) (B : ℝ → ℝ)
    (hind : ∀ i, iIndepFun (X i) μ) (hmeas : ∀ i t, Measurable (X i t))
    (hb : ∀ i t ω, 0 ≤ X i t ω ∧ X i t ω ≤ 8)
    (hbad : ∀ t, MeasurableSet (bad t)) (hp : ∀ t, μ.real (bad t) ≤ 0.000006)
    (hz : ∀ a t, Integrable (Z a t) μ) (hz' : ∀ a t ω, 0 ≤ Z a t ω)
    (hmean : ∀ a t, ∫ ω, Z a t ω ∂μ = B a)
    (hle : ∀ i a, a ∈ slab i → ∀ t ω, ω ∉ bad t → X i t ω ≤ Z a t ω)
    (hnull : ∃ a, 1 ≤ a ∧ a ≤ 1+(m:ℝ)/4096 ∧ B a ≤ 3.08) :
    μ.real {ω | ∀ i, 10000 ≤ ∏ t, Anchor.factor (X i t ω)} ≤ 0.0001 := by
  obtain ⟨a,ha,hb',hsmall⟩ := hnull
  obtain ⟨i,hi⟩ := cover hm ha hb'
  have hsub : {ω | ∀ j, 10000 ≤ ∏ t, Anchor.factor (X j t ω)} ⊆
      {ω | 10000 ≤ ∏ t, Anchor.factor (X i t ω)} := fun _ h => h i
  refine (measureReal_mono hsub).trans (Anchor.false_positive (hind i) (hmeas i) (hb i) ?_)
  intro t
  have hx : Integrable (X i t) μ := by
    refine Integrable.of_bound (hmeas i t).aestronglyMeasurable 8 (ae_of_all μ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb i t ω).1]
    exact (hb i t ω).2
  apply Anchor.mean (hbad t) hx (hz a t) (hle i a hi t) _ (hp t)
  · rwa [hmean]
  · intro ω
    linarith [(hb i t ω).2, hz' a t ω]

open Long

/-- Direct coverage needs no grid interpolation loss. -/
theorem full_octave {B C : ℕ → Phase → ℝ} (scale : Phase → ℝ)
    (hs : ∀ s, scale s ∈ Set.Icc (1:ℝ) 2)
    (hslab : ∀ i : Fin 4096, ∀ s, scale s ∈ slab i → 3.08 ≤ B 0 s)
    (hdrop : ∀ n s, B n s - B (n+1) s ≤ Align.score 20 2.72*0.55^n)
    (hcost : ∀ n s, B n s ≤ C n s) :
    ∃ ε > 0, ∀ n s, 3.018 + ε ≤ C n s := by
  refine Align.branch_gap (fun s => ?_) hdrop hcost
  obtain ⟨i,hi⟩ := cover (m := 4096) (by decide) (hs s).1
    (by norm_num; linarith [(hs s).2])
  exact hslab i s hi

end OracleCount.Cart.Sweep
