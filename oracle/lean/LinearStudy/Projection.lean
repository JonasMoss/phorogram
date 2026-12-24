import LinearStudy.Half

/-! # What a histogram projection sees

Every grouping of the empirical heights lies on a common sphere. The
ordering of all partitions depends on the direction from its center.
All finite sums here omit the common width of a grid cell. -/
noncomputable section
namespace LinearStudy.Projection
open Finset Half

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {x h k : ι → ℝ}

def dist (s : Finset ι) (h q : ι → ℝ) := ∑ i ∈ s, (h i - q i)^2

def center (x : ι → ℝ) (i : ι) := 1 + (1/2:ℝ) * (x i - 1)

def ray (x q : ι → ℝ) (a : ℝ) (i : ι) := center x i + a * (q i - center x i)

theorem sphere (hh : Grouped s x h) : dist s h (center x) = energy s x / 4 := by
  change loss s (1/2) x h = _
  rw [identity hh]
  ring

/-- Every pairwise gap, including ties, scales by the same amount. -/
theorem gap (hh : Grouped s x h) (hk : Grouped s x k) (q : ι → ℝ) (a : ℝ) :
    dist s h (ray x q a) - dist s k (ray x q a) =
      a * (dist s h q - dist s k q) := by
  have e : dist s h (ray x q a) - dist s k (ray x q a) =
      a * (dist s h q - dist s k q) +
      (1-a) * (dist s h (center x) - dist s k (center x)) := by
    unfold dist
    simp only [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold ray
    ring
  rw [e,sphere hh,sphere hk,sub_self,mul_zero,add_zero]

theorem same_order (hh : Grouped s x h) (hk : Grouped s x k)
    (q : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    dist s h (ray x q a) ≤ dist s k (ray x q a) ↔ dist s h q ≤ dist s k q := by
  rw [← sub_nonpos, gap hh hk, ← mul_zero a, mul_le_mul_iff_right₀ ha, sub_nonpos]

/-- Adding raw empirical counts to a pilot is equivalent to expanding
its contrasts about the flat density, for t < 1/2. -/
theorem mixing (hh : Grouped s x h) (hk : Grouped s x k) (b : ι → ℝ)
    {t : ℝ} (ht : t < 1/2) :
    let q := fun i => (1-t)*b i + t*x i
    let r := fun i => 1 + (1-t)/(1-2*t) * (b i-1)
    dist s h q ≤ dist s k q ↔ dist s h r ≤ dist s k r := by
  intro q r
  have ha : 0 < 1-2*t := by linarith
  have e : q = ray x r (1-2*t) := by
    ext i
    unfold q ray center r
    have hc : (1-2*t) * ((1-t)/(1-2*t)) = 1-t := by field_simp
    rw [mul_sub (1-2*t), mul_add (1-2*t), ← mul_assoc (1-2*t), hc]
    ring
  rw [e, same_order hh hk r ha]

/-- Fitting can be assessed against any point on the ray, including
the center. The bound compares true loss to a competing grouping. -/
theorem directional_bound (hh : Grouped s x h) (hk : Grouped s x k)
    (q f : ι → ℝ) (hfit : dist s h q ≤ dist s k q) {a : ℝ} (ha : 0 ≤ a) :
    dist s h f - dist s k f ≤
      2 * Real.sqrt (dist s h k) * Real.sqrt (dist s (ray x q a) f) := by
  let g := ray x q a
  have h₁ : dist s h g - dist s k g ≤ 0 := by
    rw [show g = ray x q a from rfl, gap hh hk]
    exact mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hfit)
  have e : dist s h f - dist s k f = dist s h g - dist s k g +
      2 * ∑ i ∈ s, (h i - k i) * (g i - f i) := by
    unfold dist
    simp only [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have h₂ := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => h i-k i) (fun i => g i-f i)
  rw [e, mul_assoc]
  exact (add_le_of_nonpos_left h₁).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))

/-- Orthogonal decomposition for any data-dependent grouping. -/
theorem mass_error (x h k : ι → ℝ) (bins : Finset (Finset ι))
    (hd : (↑bins : Set (Finset ι)).PairwiseDisjoint id)
    (hb : ∀ b ∈ bins, ∃ c d : ℝ, (∀ i ∈ b, h i = c) ∧ (∀ i ∈ b, k i = d) ∧
      (∑ i ∈ b, x i) = b.card * c) :
    dist (bins.biUnion id) k x = dist (bins.biUnion id) h x + dist (bins.biUnion id) k h := by
  unfold dist
  rw [sum_biUnion hd, sum_biUnion hd, sum_biUnion hd, ← sum_add_distrib]
  refine sum_congr rfl fun b hbin => ?_
  obtain ⟨c,d,hc,hk,hm⟩ := hb b hbin
  dsimp only [id]
  have hz : (∑ i ∈ b, (x i-c)) = 0 := by
    rw [sum_sub_distrib, hm, sum_const, nsmul_eq_mul, sub_self]
  conv_rhs => rw [← add_zero (_ + _), ← mul_zero (2*(c-d)), ← hz]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [hk i hi, hc i hi]
  ring

def avg (a b y z : ℝ) := (a*y + b*z)/(a+b)

/-- Parent loss minus split loss, omitting the common integral of q².
u,v are empirical heights and y,z are the two pilot averages. -/
theorem split_gain (a b u v y z : ℝ) (hab : 0 < a+b) :
    (a+b)*avg a b u v*(avg a b u v - 2*avg a b y z) -
      (a*u*(u-2*y) + b*v*(v-2*z)) =
      a*b/(a+b) * (u-v) * (2*(y-z)-(u-v)) := by
  unfold avg
  field_simp
  ring

/-- Compress a possibly signed pilot to a density uniformly close to
the center. The scale depends only on the data and the pilot. -/
def compress (s : Finset ι) (x q : ι → ℝ) (ε : ℝ) :=
  ray x q (ε / (1 + ∑ i ∈ s, |q i - center x i|))

theorem compressed (q : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (mx : ∑ i ∈ s, x i = (s.card : ℝ)) (mq : ∑ i ∈ s, q i = (s.card : ℝ))
    {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) :
    (∑ i ∈ s, compress s x q ε i = (s.card : ℝ)) ∧
    (∀ i ∈ s, 0 ≤ compress s x q ε i ∧ |compress s x q ε i - center x i| ≤ ε) ∧
    ∀ h k, Grouped s x h → Grouped s x k →
      (dist s h (compress s x q ε) ≤ dist s k (compress s x q ε) ↔
        dist s h q ≤ dist s k q) := by
  let B := 1 + ∑ i ∈ s, |q i - center x i|
  have hb : 0 < B := by unfold B; positivity
  have ha : 0 < ε/B := div_pos he hb
  have hc : ∑ i ∈ s, center x i = (s.card : ℝ) := by
    unfold center
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, mx, sum_const, nsmul_eq_mul]
    ring
  refine ⟨?_, ?_, fun h k hh hk => same_order hh hk q ha⟩
  · change (∑ i ∈ s, (center x i + ε/B * (q i-center x i))) = _
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, mq, hc]
    ring
  · intro i hi
    have h₁ : |q i - center x i| ≤ B := by
      unfold B
      exact (single_le_sum (f := fun j => |q j - center x j|) (fun j _ => abs_nonneg _) hi).trans
        (le_add_of_nonneg_left zero_le_one)
    have h₂ : |compress s x q ε i - center x i| ≤ ε := by
      change |center x i + ε/B * (q i-center x i) - center x i| ≤ ε
      rw [add_sub_cancel_left,abs_mul,abs_of_pos ha]
      exact (mul_le_mul_of_nonneg_left h₁ ha.le).trans_eq (div_mul_cancel₀ _ hb.ne')
    have h₃ : 1/2 ≤ center x i := by unfold center; linarith [hx i hi]
    exact ⟨by linarith [(abs_le.mp h₂).1], h₂⟩

end LinearStudy.Projection
