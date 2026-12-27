module
public import HaarRisk.CartParent
import Mathlib.Tactic

/-! Signed noise ranges and the two child constraints. See cart-ranges.md. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Ranges

/-- A third of the parent length is enough to reach the first point
searched by the child, including when it is the shorter child. -/
theorem reach {p x : ℝ} (hp : p ∈ Set.Icc (1/3:ℝ) (3/4))
    (hx : x ∈ Set.Icc (0:ℝ) (1/4)) :
    p*(1-x) ∈ Set.Icc (1/4:ℝ) (3/4) := by
  constructor <;> nlinarith [hp.1,hp.2,hx.1,hx.2]

/-- For a negative upper endpoint on the noise range we need a
lower bound for its coefficient, in the opposite direction to Parent.radius. -/
theorem coefficient {p x r r₀ : ℝ} (hp : 1/3 ≤ p)
    (hx : x ∈ Set.Icc (0:ℝ) (1/4)) (hr : 0 < r) (hr₀ : 0 < r₀)
    (hs : r^2 = (1-x)*(1-p+p*x)) (hs₀ : r₀^2 = 1-p) :
    x ≤ 2*(r-(1-x)*r₀) := by
  have hx' : 0 < 1-x := by linarith [hx.2]
  have hd : 1-p+p*x ≤ 1-x := by nlinarith [hx.2]
  have hu : r ≤ 1-x := by
    nlinarith [mul_le_mul_of_nonneg_left hd hx'.le]
  have hv : r₀ ≤ 1 := by nlinarith
  have hsum : r+(1-x)*r₀ ≤ 2*(1-x) := by
    linarith [mul_le_mul_of_nonneg_left hv hx'.le]
  have hprod : (r-(1-x)*r₀)*(r+(1-x)*r₀) = x*(1-x) := by
    linarith [congrArg (fun t : ℝ => (1-x)^2*t) hs₀]
  apply le_of_mul_le_mul_right _ (show 0 < r+(1-x)*r₀ by positivity)
  linarith [mul_le_mul_of_nonneg_left hsum hx.1]

/-- The wall for the whole first quarter from the winning inequality.
The choice of slope depends only on the parent data. -/
theorem wall {p x r r₀ z t a y : ℝ} (hp : 1/3 ≤ p)
    (hx : x ∈ Set.Icc (0:ℝ) (1/4)) (hr : 0 < r) (hr₀ : 0 < r₀)
    (hs : r^2 = (1-x)*(1-p+p*x)) (hs₀ : r₀^2 = 1-p)
    (ha : 0 ≤ a) (hz : z ≤ t)
    (hy : (2*a/p)*r + ((1-x)*r₀*z+y/2)/r ≤ (2*a/p)*r₀+z) :
    y ≤ 4*x*((if t ≤ 0 then t/4 else t/(4*r₀))+a/2*(1/p-7/4)) := by
  have hp' : 0 < p := by linarith
  have hx' : x ∈ Set.Icc (0:ℝ) (1/2) := ⟨hx.1, by linarith [hx.2]⟩
  have h := Parent.transfer hr hy
  split
  next ht =>
    have hn : 2*(r-(1-x)*r₀)*z ≤ x*t := by
      linarith [mul_le_mul_of_nonpos_right (coefficient hp hx hr hr₀ hs hs₀)
        (hz.trans ht), mul_le_mul_of_nonneg_left hz hx.1]
    have hd : 2*r*(r₀-r) ≤ x*(1-2*p+p*x) := by
      linarith [sq_nonneg (r-r₀)]
    apply Parent.collar hx ha
    calc
      _ ≤ x*t + 2*a/p*(x*(1-2*p+p*x)) := by
        linarith [mul_le_mul_of_nonneg_left hd (div_nonneg (by positivity : 0 ≤ 2*a) hp'.le)]
      _ = _ := by field_simp; ring
  next ht =>
    exact Parent.collar hx ha (Parent.probe hp' hx' hr hr₀ hs hs₀ ha (by linarith) hz h)

/-- On agreement a range with lower magnitude l guarantees a common
floor, even if the child sum alone is below that floor. -/
theorem floor {k g b c l z : ℝ} (hc : 0 ≤ c) (hg : b+c ≤ k+g)
    (hl : 0 ≤ l) (hz : l ≤ |z|) (hb : b ≤ k+l^2) :
    b ≤ k+min g (z^2) := by
  have h : l^2 ≤ z^2 := by simpa using pow_le_pow_left₀ hl hz 2
  rw [← min_add_add_left]
  exact le_min (by linarith) (by linarith)

/-- A failure must clear the lower endpoint test. The surviving noise
is bounded by the range endpoint, the remaining layer, and the gain. -/
theorem failure {k g b c l u x z : ℝ} (hg : b+c ≤ k+g)
    (hl : 0 ≤ l) (hz : l ≤ |z|) (hu : |z| ≤ u) (hx : x ≤ c)
    (hf : k+min g (z^2) < b+x) :
    k+l^2 < b+x ∧ z^2 < x-(k-b) ∧ z^2 < g ∧ z^2 ≤ u^2 := by
  have h := Layers.child_failure hg hx hf
  have h₁ : l^2 ≤ z^2 := by simpa using pow_le_pow_left₀ hl hz 2
  have h₂ : z^2 ≤ u^2 := by simpa using pow_le_pow_left₀ (abs_nonneg z) hu 2
  exact ⟨by linarith,h,by linarith,h₂⟩

/-- In one sign and displacement group, select the last range passing
the layer test. It bounds every failure, including those in earlier bins.
The layer used for selection may be larger than the final fractional step,
and the group costs may be lower than the actual pair's child sum. -/
theorem outermost (bins : Finset ℕ) (lo hi cost : ℕ → ℝ)
    {a b c x X : ℝ}
    (ordered : ∀ i ∈ bins, ∀ j ∈ bins, i < j → hi i ≤ lo j)
    (interval : ∀ i ∈ bins, 0 ≤ lo i ∧ lo i ≤ hi i)
    (hx : x ≤ c) (hX : x ≤ X)
    (exists_bin : ∃ i ∈ bins, cost i + (lo i)^2 < b+X) :
    ∃ j ∈ bins, cost j + (lo j)^2 < b+X ∧
      (∀ i ∈ bins, cost i + (lo i)^2 < b+X → i ≤ j) ∧
      ∀ i ∈ bins, ∀ k g z : ℝ, cost i ≤ k → b+c ≤ k+g → g ≤ a^2 →
        lo i ≤ |z| → |z| ≤ hi i → k + min g (z^2) < b+x →
        z^2 < a^2 ∧ z^2 < X-(cost j-b) ∧ z^2 ≤ (hi j)^2 := by
  let passing := bins.filter fun i => cost i + (lo i)^2 < b+X
  have hn : passing.Nonempty := by
    obtain ⟨i,hi,h⟩ := exists_bin
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
  let j := passing.max' hn
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp (passing.max'_mem hn)
  have last : ∀ i ∈ bins, cost i + (lo i)^2 < b+X → i ≤ j :=
    fun i hi h => Finset.le_max' passing i (Finset.mem_filter.mpr ⟨hi,h⟩)
  refine ⟨j,hj,hj',last,?_⟩
  intro i hi k g z hk hg ha hl hu hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := failure hg (interval i hi).1 hl hu hx hf
  refine ⟨h₃.trans_le ha,?_⟩
  rcases (last i hi (by linarith)).eq_or_lt with he|hlt
  · subst i
    exact ⟨by linarith,h₄⟩
  · have h := hu.trans (ordered i hi j hj hlt)
    have hz : z^2 ≤ (lo j)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg z) h 2
    exact ⟨by linarith [show cost j + (lo j)^2 < b+X from hj'],
      hz.trans (pow_le_pow_left₀ (interval j hj).1 (interval j hj).2 2)⟩

/-- A small negative switch is in a nonpositive noise range. Here the
child sum alone covers the floor, and the old small-switch test applies. -/
theorem small {a h z k g b : ℝ} (ha : 0 ≤ a) (hh : 0.866 ≤ h)
    (hm : a*h+z ≤ 0.289*a) (hk : z ≤ 0 → b ≤ k) (hg : 3*a^2/4 ≤ g) :
    z ≤ 0 ∧ b+a^2/6 ≤ k+(g-7*a^2/12) := by
  have hz : z ≤ 0 := by nlinarith
  exact ⟨hz, by linarith [hk hz]⟩

/-- On the negative side the open outer endpoint gives a strict
witness. The contrast cap needs only the nonnegative radius. -/
theorem witness {h d y z v : ℝ} (hh : 0 < h) (he : h^2 = 1-y^2)
    (hd : 0 ≤ d) (hy : d ≤ y) (hz : -v < z) (hv : 0 ≤ v) :
    -(1-d^2/2)*v < h*z := by
  have hu : h ≤ 1-d^2/2 := by
    nlinarith [sq_nonneg (h-1),pow_le_pow_left₀ hd hy 2]
  linarith [mul_lt_mul_of_pos_left hz hh,mul_le_mul_of_nonneg_right hu hv]

theorem contrast {A a h d y z w : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A)
    (he : h^2 = 1-y^2) (hd : 0 ≤ d) (hy : d ≤ y) (hz : z ≤ w) :
    A*h+z ≤ A+(w-a*d^2/2) := by
  have hu : h ≤ 1-d^2/2 := by
    nlinarith [sq_nonneg (h-1),pow_le_pow_left₀ hd hy 2]
  linarith [mul_le_mul_of_nonneg_left hu (ha.trans ha'),
    mul_le_mul_of_nonneg_right ha' (sq_nonneg d)]

/-- Consequence of the unshifted and shifted bounds. The unnormalised
expectation excludes the common root noise. -/
theorem restore {R L cost : ℝ} (hl : 3.63 ≤ L) (hc : 0 ≤ cost)
    (hs : 3 ≤ R → R ≤ 24 → 0.9560*R ≤ L*cost)
    (hb : 24 ≤ R → 1.0420*R-L*0.259 ≤ L*cost) :
    1.0420*R < L*(cost+1) := by
  rcases le_total 24 R with h|h
  · linarith [hb h]
  rcases le_total 3 R with k|k
  · linarith [hs k h]
  · linarith [mul_nonneg (show 0 ≤ L by linarith) hc]

/-- With the alternative two-extrema payment below length 4.25.
The two table bounds and their large-root extension are hypotheses. -/
theorem restore_peaks {R L cost : ℝ} (hl : 3.63 ≤ L) (hc : 0 ≤ cost)
    (hs : 3 ≤ R → R ≤ 24 → 0.9738*R ≤ L*cost)
    (hb : 24 ≤ R → 1.0590*R-L*0.259 ≤ L*cost) :
    1.0590*R < L*(cost+1) := by
  rcases le_total 24 R with h|h
  · linarith [hb h]
  rcases le_total 3 R with k|k
  · linarith [hs k h]
  · linarith [mul_nonneg (show 0 ≤ L by linarith) hc]

end OracleCount.Cart.Ranges
