module
public import HaarRisk.CartMidpoint
import Mathlib.Tactic

/-! Coupled layer bounds for the signed CART score. See cart-layers.md.
The variables p are probabilities of nested upper tests. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Layers

/-- On agreement with low noise, cap all the raw ordinates using
the maximum of a quadratic on [0.866,1]. -/
theorem envelope {A r h : ℝ} (ha : 0 < A) (hh : 0.866 ≤ h) :
    h*(r+A*(1-h)) ≤
      if r ≤ 0.732*A then 0.866*(r+0.134*A) else (A+r)^2/(4*A) := by
  split
  next hr =>
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hr),
      mul_nonneg ha.le (sq_nonneg (h-0.866))]
  next =>
    rw [le_div_iff₀ (by positivity : 0 < 4*A)]
    nlinarith [sq_nonneg (A+r-2*A*h)]

/-- A decreasing witness inside an earlier cap, by positive association
there. No division by the selected mass of that cap is required. -/
theorem inside {f d u a p v : ℝ} (hf : 0 < f) (hu : 0 < u) (hp : 0 ≤ p)
    (hv : v*f ≤ d) (hassoc : d*p ≤ a*f) : v*(p/u) ≤ a/u := by
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hu]
  apply le_of_mul_le_mul_right _ hf
  linarith [mul_le_mul_of_nonneg_right hv hp]

/-- Allocate part of layer j to cap i. The assignment consumes u units
of the row, and the resulting credit consumes v units of the column. -/
theorem entry {u v a p q b : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) (hv : v ≤ u*a)
    (h : a*p ≤ q-b) : v*p ≤ u*(q-b) := by
  linarith [mul_le_mul_of_nonneg_right hv hp,mul_le_mul_of_nonneg_left h hu]

/-- A feasible assignment certifies a weighted lower sum for any cap
probabilities p. Use this theorem separately on each prefix. -/
theorem assign {ι : Type*} (s : Finset ι) (w p q : ι → ℝ) (u v : ι → ι → ℝ)
    (hp : ∀ i ∈ s, p i ≤ 1) (hq : ∀ j ∈ s, 1-p j ≤ q j)
    (hr : ∀ j ∈ s, ∑ i ∈ s, u j i ≤ w j)
    (hc : ∀ i ∈ s, ∑ j ∈ s, v j i ≤ w i)
    (he : ∀ j ∈ s, ∀ i ∈ s, v j i*p i ≤ u j i*(q j-(1-p j))) :
    ∑ j ∈ s, ∑ i ∈ s, v j i ≤ ∑ j ∈ s, w j*q j := by
  have row : ∑ j ∈ s, ∑ i ∈ s, v j i*p i ≤ ∑ j ∈ s, w j*(q j-(1-p j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    apply (Finset.sum_le_sum (he j hj)).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr j hj) (sub_nonneg.mpr (hq j hj))
  have col : ∑ j ∈ s, ∑ i ∈ s, v j i*(1-p i) ≤ ∑ i ∈ s, w i*(1-p i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc i hi) (sub_nonneg.mpr (hp i hi))
  have total := add_le_add row col
  simp only [← Finset.sum_add_distrib] at total
  convert total using 1
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Interpolate two certified prefixes. A final layer need only be
paid up to its actual width, even when its full width was used to
compute the assignment. -/
theorem interpolate {x y a b t : ℝ} (hx : x ≤ a) (hy : x+y ≤ a+b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : x+t*y ≤ a+t*b := by
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hy ht.1]

/-- If the midpoint is low, a low-noise winner on the near part of
either side has to hit the horizontal part of the boundary. -/
theorem near {a r d H Hd z m : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ H) (hd : H ≤ Hd)
    (hm : r+a*d^2/2 ≤ m) (hz : z^2 ≤ r^2) :
    a*d^2/2-r*(Hd-1) ≤ H*z+m := by
  have h : -r ≤ z := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hh,mul_le_mul_of_nonneg_left hd hr]

/-- The horizontal boundary meets the ray of Midpoint.far_witness. -/
theorem join {a r d t H : ℝ} (ht : t*(1-d) = 2*d)
    (hh : 1 ≤ H) (he : H^2 = 1+t) :
    (a*d*(1-d)/4-r/(H+1))*t = a*d^2/2-r*(H-1) := by
  have h : t/(H+1) = H-1 := by
    rw [div_eq_iff (by linarith : H+1 ≠ 0)]
    nlinarith
  rw [sub_mul,div_mul_eq_mul_div r (H+1),mul_div_assoc r t,h]
  linarith [congrArg (fun x : ℝ => a*d*x) ht]

/-- Reflection on the near bridge and on the time-inverted far
motion gives equal factors when conditioned at the junction. -/
theorem reflect {t b w : ℝ} :
    2*b*(b-w)/t = 2*(b/t)*(b-w) := by ring

/-- Truncated normal integration of the squared survival factor.
The third term uses the lower Mills ratio at three times the radius. -/
theorem mills {x p q g tail : ℝ}
    (hm : p*3*x/(1+9*x^2) ≤ g*tail) :
    1-3*q + p*3*x/(1+9*x^2) ≤ (1-q)-2*q+g*tail := by
  linarith

/-- Restore both child table values before asking if a charge fails.
The cap c is the minimum sum including gain minus the child floor b. -/
theorem child_failure {b c k g z x : ℝ} (hc : b+c ≤ k+g) (hx : x ≤ c)
    (hf : k+min g (z^2) < b+x) : z^2 < x-(k-b) := by
  rcases le_total g (z^2) with h|h
  · rw [min_eq_left h] at hf
    linarith
  · rw [min_eq_right h] at hf
    linarith

theorem switch_floor {b c k g A x : ℝ} (hc : b+c ≤ k+g) (hx : x ≤ c-7*A^2/12) :
    b+x ≤ k+(g-7*A^2/12) := by linarith

/-- A low-noise winner in a group of displacements gives two distinct
radii, one for the witness and one for the maximum contrast. -/
theorem displaced {A a h d y z r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A)
    (hd : 0 ≤ d) (hy : d ≤ y) (hh : h^2 = 1-y^2) (hh' : 0 < h)
    (hr : 0 ≤ r) (hz : z^2 < r^2) :
    -(1-d^2/2)*r < h*z ∧ A*h+z < A+(r-a*d^2/2) := by
  have h₀ : h ≤ 1-d^2/2 := by
    nlinarith [sq_nonneg (h-1),pow_le_pow_left₀ hd hy 2]
  have hz' : -r < z := by nlinarith
  constructor
  · linarith [mul_lt_mul_of_pos_left hz' hh',mul_le_mul_of_nonneg_right h₀ hr]
  · have hz'' : z < r := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₀ (ha.trans ha'),
      mul_le_mul_of_nonneg_right ha' (sq_nonneg d)]

/-- Numerical implication of the table bounds with the root noise
restored. Here cost is the unnormalised expectation excluding that noise. -/
theorem restore {R L cost : ℝ} (hl : 3.63 ≤ L) (hc : 0 ≤ cost)
    (hs : 3 ≤ R → R ≤ 24 → 0.9408*R ≤ L*cost)
    (hb : 24 ≤ R → 1.0016*R-L*0.259 ≤ L*cost) :
    1.0016*R < L*(cost+1) := by
  rcases le_total 24 R with h|h
  · linarith [hb h]
  rcases le_total 3 R with k|k
  · linarith [hs k h]
  · linarith [mul_nonneg (show 0 ≤ L by linarith) hc]

/-! See oracle/notes/cart-barrier.md, "A common cap at the actual midpoint". -/

/-- If a cheap winner beats a midpoint with noise -z, the corresponding
Brownian ordinate must reach both barriers. -/
theorem tangent_hit {H h Z A a z r : ℝ} (hh : h ≤ 1) (hp : 0 ≤ H)
    (ha : a ≤ A) (hz : -r ≤ Z) (hw : A-z ≤ A*h+Z) :
    max (z-r*H) (a*H*(1-h)-z*(H-1)) ≤ H*Z+z := by
  refine max_le ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left hz hp]
  · linarith [mul_le_mul_of_nonneg_left hw hp,
      mul_le_mul_of_nonneg_right ha (mul_nonneg hp (sub_nonneg.mpr hh))]

/-- The near tangent to z - r sqrt(1+u), with H = sqrt(1+u) and
K = sqrt(1+t) at the junction. -/
theorem tangent_near {H K z r : ℝ} (hk : 0 < K) (hr : 0 ≤ r) :
    z - r*K - r/(2*K)*(H^2-K^2) ≤ z - r*H := by
  field_simp
  linarith [mul_nonneg hr (sq_nonneg (H-K))]

/-- The far barrier lies above every tangent on the search domain. -/
theorem tangent_far {H K a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z)
    (h₁ : 1 ≤ H) (h₂ : H ≤ 2) (k₁ : 1 ≤ K) (k₂ : K ≤ 2) :
    let f := fun x : ℝ => a*(x - 2*x^2/(1+x^2)) - z*(x-1)
    f K + ((a-z)/(2*K) - 2*a/(1+K^2)^2)*(H^2-K^2) ≤ f H := by
  dsimp
  have hp : 0 < H := by linarith
  have kp : 0 < K := by linarith
  have bound (x : ℝ) (hx : 1 ≤ x) (hy : x ≤ 2) : 1+x^2 ≤ 5/2*x := by
    linarith [mul_nonneg (show 0 ≤ 2*x-1 by linarith) (sub_nonneg.mpr hy)]
  have hd : (1+H^2)*(1+K^2)^2 ≤ 4*K*(H+K)^2 := by
    have t := mul_le_mul (bound H h₁ h₂)
      (pow_le_pow_left₀ (by positivity) (bound K k₁ k₂) 2) (by positivity) (by positivity)
    linarith [mul_nonneg kp.le (sq_nonneg (H-K)), mul_nonneg hp.le (sq_nonneg K)]
  have hm : 0 ≤ (z-a)/(2*K)+2*a*(H+K)^2/((1+H^2)*(1+K^2)^2) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left hd ha,
      mul_nonneg hz (show 0 ≤ (1+H^2)*(1+K^2)^2 by positivity)]
  apply sub_nonneg.mp
  convert mul_nonneg (sq_nonneg (H-K)) hm using 1
  field_simp
  ring

/-- At the first admissible junction, the bin correction leaves a
common height below both barriers. -/
theorem tangent_height {D a lo hi r : ℝ} (hd : 1 ≤ D) (hz : lo ≤ hi)
    (he : lo-r ≤ a*(1-2*D/(1+D^2))) :
    lo-r*D-(hi-lo)*(D-1) ≤ min (lo-r*D) (a*D*(1-2*D/(1+D^2))-hi*(D-1)) := by
  apply le_min
  · linarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hd)]
  · linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ D by linarith)]

/-- The linear upper barrier for the common cap on [0,D²-1], after
multiplying by the duration. The two supporting lines are taken at H. -/
theorem tangent_secant {H D A c : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ c)
    (hh : 1 ≤ H) (hd : H ≤ D) (ht : D ≤ 2) :
    let f := fun x : ℝ => A*(x - 2*x^2/(1+x^2))
    (D^2-1)*(c*H+f H) ≤ (D^2-1)*c*(1+(H^2-1)/2)+(H^2-1)*f D := by
  have htop := hd.trans ht
  have hbase := hh.trans hd
  have left := tangent_far (H := 1) ha (le_refl 0) le_rfl (by norm_num) hh htop
  have right := tangent_far ha (le_refl 0) hbase ht hh htop
  norm_num at left right
  have hd2 : 0 ≤ D^2-H^2 := by nlinarith
  have hh2 : 0 ≤ H^2-1 := by nlinarith
  have hd1 : 0 ≤ D^2-1 := by linarith
  dsimp
  linarith [mul_le_mul_of_nonneg_left left hd2, mul_le_mul_of_nonneg_left right hh2,
    mul_nonneg (mul_nonneg hd1 hc) (sq_nonneg (H-1))]

/-- Mixtures of suffixes preserve a nonnegative surplus. Here w records
increments of the conditional acceptance probability in increasing z. -/
theorem tangent_suffix {ι : Type*} [LinearOrder ι] (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ ∑ j ∈ s, if i ≤ j then f j else 0) :
    0 ≤ ∑ j ∈ s, (∑ i ∈ s, if i ≤ j then w i else 0)*f j := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg (fun i hi => ?_)
  simpa only [Finset.mul_sum, mul_ite, mul_zero] using mul_nonneg (hw i hi) (hf i hi)

/-- Table implication for perfect pruning, with the large-root bound
already extended by the 0.325 payment. -/
theorem restore_tangents {R L cost : ℝ} (hl : 3.6342 ≤ L) (hc : 0 ≤ cost)
    (hs : 3 ≤ R → R ≤ 24 → 0.973821*R ≤ 3.63*cost)
    (hb : 24 ≤ R → 1.092922*R ≤ 3.63*(cost+0.325)) :
    1.09418*R < L*(cost+1) := by
  have hscale := mul_le_mul_of_nonneg_right hl (show 0 ≤ cost+1 by linarith)
  rcases le_total 24 R with h|h
  · linarith [hb h]
  rcases le_total 3 R with k|k
  · linarith [hs k h]
  · linarith

/-- Table implication in cart-propagation.md §8 with continuous winner heights. -/
theorem restore_heights {R L cost : ℝ} (hl : 3.6342 ≤ L) (hc : 0 ≤ cost)
    (hs : 3 ≤ R → R ≤ 24 → 1.057200*R ≤ 3.63*cost)
    (hb : 24 ≤ R → 1.162776*R ≤ 3.63*(cost+0.325)) :
    1.16412*R < L*(cost+1) := by
  have hscale := mul_le_mul_of_nonneg_right hl (show 0 ≤ cost+1 by linarith)
  rcases le_total 24 R with h|h
  · linarith [hb h]
  rcases le_total 3 R with k|k
  · linarith [hs k h]
  · linarith

/-- Table implication in cart-propagation.md §8 after averaging over
locations. The hypothesis includes the extension beyond length 96. -/
theorem restore_locations {R L cost : ℝ} (hl : 3.6342 ≤ L) (hc : 0 ≤ cost)
    (hb : 2 ≤ R → 1.520148*R ≤ 3.63*(cost+0.325)) :
    1.5219*R < L*(cost+1) := by
  have hscale := mul_le_mul_of_nonneg_right hl (show 0 ≤ cost+1 by linarith)
  rcases le_total 2 R with h|h
  · linarith [hb h]
  · linarith

/-- In the continuation above the location table in cart-propagation.md
§8, q is the local payment, d a floor from the signed noise band, and
k the level already priced by the midpoint test. -/
theorem line_reserve {q d k u v : ℝ} (hq : d ≤ q)
    (hu : u ≤ v + max 0 (d-k)) :
    min q k + u ≤ q + v := by
  rcases le_total d k with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)] at hu
    linarith [min_le_left q k]
  · rw [max_eq_right (sub_nonneg.mpr h)] at hu
    linarith [min_le_right q k]

/-- Tangent conservation in cart-propagation.md §8. j is the noise
term at a new endpoint and d is the displacement term. Before
upper rounding, and using both exact tangents, the sum is unchanged. -/
theorem slope_balance {p q : ℝ} (h : p+q = 1) (l r j d : ℝ) :
    (l-2*q*j) + (d+j) + (r-2*p*j) + (-d+j) = l+r := by
  linarith [congrArg (· * j) h]

/-- Transfer to the arm keeping an endpoint, in cart-propagation.md §8.
Here v is the square root of p, L the square root of the parent length,
A the parent's signal parameter and w the noise term subtracted from
the old slope. The input h is the ratio on the parent. -/
theorem slope_remote {b v L A p u w h t : ℝ}
    (hv : 0 ≤ v) (hc : h ≤ b*L+A*p*u/8)
    (ht : -w ≤ t*(v*L)) :
    v*h-w ≤ (b+t)*(v*L)+(v*p*A)*u/8 := by
  linarith [mul_le_mul_of_nonneg_left hc hv]

/-- Translating a quadratic bound to (32) at the small table.
The two possible values of k are zero and one eighth. -/
theorem slope_table {s a u k h y : ℝ}
    (ha : 0 ≤ a) (hu : u ≤ 1) (hk : k ≤ 1/8)
    (hh : s+a/8 ≤ h) (hy : y ≤ s+a*u/8) :
    y ≤ h-k*a*(1-u) := by
  linarith [mul_le_mul_of_nonneg_right hk (mul_nonneg ha (sub_nonneg.mpr hu))]

/-- In the extension from 768 in cart-propagation.md §8, one
average local payment suffices for the two child offsets. -/
theorem paid_offset {x y z p q s : ℝ} (hx : s*p ≤ 3.63*(x+0.494384))
    (hy : s*q ≤ 3.63*(y+0.494384)) (hz : x+y+0.494384 ≤ z) :
    s*(p+q) ≤ 3.63*(z+0.494384) := by
  linarith

/-- The repeated halves test of cart-propagation.md §8. Each
sibling price is bounded by the common preceding supremum.
The extra payment t is allowed at every nonterminal node. -/
theorem balanced_repeat {t v : ℝ} (f : ℕ → ℝ) (h0 : f 0 ≤ v)
    (h : ∀ n, f (n+1) ≤ 2*f n + t) (n : ℕ) :
    f n + t ≤ 2^n * (v+t) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ]
    linarith [h n]

/-- Strict gap at the limiting right edge of cell 2300 even if
the full truncation cap is paid at every upper split. -/
theorem balanced_limit {L t v : ℝ} (hl : L ≤ 3.634242)
    (hp : 0 ≤ L) (hv : v ≤ 6.740023) (ht : t ≤ 49/16) :
    L * (v+t) < 2.972599 * (2301/192) := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hv ht) hp
  linarith

/-- Necessary payment at the same cell with fixed terminal price. -/
theorem balanced_requirement {L t : ℝ} (hl : L ≤ 3.634242)
    (hp : 0 ≤ L) (h : 3 * (2301/192) ≤ L * (6.740023+t)) :
    3.152858 < t := by
  by_contra! ht
  linarith [mul_le_mul_of_nonneg_left ht hp]

/-- Above length 384 in the scalar continuation of cart-propagation.md
§8, halving gives this upper bound along the sequence 2^n times a
length in cell 2333. The inputs concern the continuation, not CART. -/
theorem scalar_repeat (f : ℕ → ℝ) (h0 : f 0 ≤ 110.301040)
    (h : ∀ n, f (n+1) ≤ 2*f n + 0.494384) (n : ℕ) :
    f n + 0.494384 ≤ 2^n * 110.795424 := by
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    rw [pow_succ]
    linarith [h n]

/-- Two table ranges for the large-node extension. The long-range
input assumes the 0.494384 offset has been propagated through the entire upper range. -/
theorem restore_lines {R L cost s t cutoff : ℝ} (hr : 0 < R)
    (hl : 3.634241 ≤ L) (hc : 0 ≤ cost) (ht : 3.63*t < 3.634241*s)
    (hs : R < cutoff → s*R ≤ 3.63*(cost+1))
    (hb : cutoff ≤ R → s*R ≤ 3.63*(cost+0.494384)) :
    t*R < L*(cost+1) := by
  have h : s*R ≤ 3.63*(cost+1) := by
    rcases lt_or_ge R cutoff with h|h
    · exact hs h
    · linarith [hb h]
  have hscale := mul_le_mul_of_nonneg_right hl (show 0 ≤ cost+1 by linarith)
  linarith [mul_lt_mul_of_pos_right ht hr]

/-- The two numerical inequalities of cart-propagation.md §8 are
inputs. This proof also covers the scale conversion to 2.070217. -/
theorem restore_paired {R L cost : ℝ} (hr : 0 < R) (hl : 3.634241 ≤ L) (hc : 0 ≤ cost)
    (hs : R < 192 → (40218738912/19450000000)*R ≤ 3.63*(cost+1))
    (hb : 192 ≤ R → (40218738912/19450000000)*R ≤ 3.63*(cost+0.494384)) :
    2.070217*R < L*(cost+1) :=
  restore_lines hr hl hc (by norm_num) hs hb

/-- Compare a weighted sum of projection losses to the atom with no
interior knots. See cart-barrier.md, "A bridge under arbitrary upper tests".
The nonzero cells use upper bounds g i on the integrated excesses. -/
theorem past_knots {ι : Type*} [Fintype ι] (pm loss g : ι → ℝ)
    {mass base d : ℝ} (hb : 0 ≤ base)
    (hm : mass = base + ∑ i, pm i)
    (h : ∀ i, loss i - d*pm i ≤ base*g i)
    (hg : ∑ i, g i ≤ d) :
    ∑ i, loss i ≤ d*mass := by
  have h' := (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h'
  rw [hm]
  linarith [mul_le_mul_of_nonneg_left hg hb]

/-- The inequality inside each projection cell before integration. -/
theorem knot_cell {m k x d h a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
    (hr : (m-k)*a ≤ h) :
    (m-d)*a-(h+x*a) ≤ b * max 0 (k-x-d) := by
  have hh := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (k-x-d)) ha
  linarith [mul_le_mul_of_nonneg_right hb (le_max_left (0:ℝ) (k-x-d))]

/-- Energy price from the Gaussian dilation derivative. The aperture
quantile is a, the observation quantile x, the log derivative r. -/
theorem cone_energy {p m cost r x a D : ℝ} (hp : 0 < p)
    (h : p*m - cost ≤ p*r*(x-a)) (hopt : r*(x-a) ≤ D) :
    p*(m-D) ≤ cost := by
  linarith [mul_le_mul_of_nonneg_left hopt hp.le]

/-- The tangent estimate giving the coefficient one half in the
growth of the cone loss. Inputs are the Mills ratio at the optimum
and at the aperture, and the first order condition. -/
theorem cone_half {x a r u : ℝ} (hu : 0 < u)
    (htan : r-r*(x+r)*(a-x) ≤ u)
    (hstat : (x-a)*(x+r) = 1) :
    r/u ≤ 1/2 := by
  rw [div_le_iff₀ hu]
  linarith [congrArg (fun z : ℝ => z*r) hstat]

/-- The inverse Mills ratio and t plus that ratio are monotone in
opposite directions. This is the final numerical check in (33). -/
theorem cone_bound {r r₀ v v₀ D : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ r₀) (hv : 0 < v₀) (hv' : v₀ ≤ v)
    (hb : r₀ < D*v₀) : r/v < D := by
  rw [div_lt_iff₀ (by linarith : 0 < v)]
  have hd : 0 < D := pos_of_mul_pos_left (by linarith : 0 < D*v₀) hv.le
  linarith [mul_le_mul_of_nonneg_left hv' hd.le]

/-- Pathwise fourth-power displacement bound in the lower-tail
argument of cart-barrier.md. Here a is length to the power three
halves times squared displacement fraction, z is absolute noise,
u the positive residual supremum. -/
theorem rate_move {a z u q : ℝ} (ha : 0 ≤ a)
    (h : a^2 ≤ q ∨ (z^2 = q ∧ a/4 ≤ u+z)) :
    a^2 ≤ 32*(q+u^2) := by
  rcases h with h|⟨h,r⟩
  · nlinarith [sq_nonneg u]
  · nlinarith [sq_nonneg (u-z),
      mul_self_le_mul_self (show 0 ≤ a/4 by positivity) r]

/-- A rounded increment cost and its two endpoint errors. The rounded
length u need only be bounded above in terms of the true length v. -/
theorem rate_round {x y a b u v e : ℝ}
    (h : x = y+a-b) (hu : 0 < u) (hv : 0 < v) (he : 0 < e)
    (hw : u ≤ (1+e)*v) :
    x^2/v ≤ (1+e)^2*y^2/u + (2+2/e)*(a^2+b^2)/v := by
  have h1 : x^2 ≤ (1+e)*y^2 + (2+2/e)*(a^2+b^2) := by
    rw [h]
    field_simp
    nlinarith [sq_nonneg (e*y-a+b), mul_nonneg he.le (sq_nonneg (a+b)),
      sq_nonneg (a+b)]
  have h2 : (1+e)*y^2/v ≤ (1+e)^2*y^2/u := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ (1+e)*y^2 by positivity)]
  have hh := div_le_div_of_nonneg_right h1 hv.le
  rw [add_div] at hh
  linarith

/-- Conditional Jensen step for the lower moment bound. Negative
parameters require the mean estimate on the other payments. -/
theorem rate_log {t total earlier good rest logGood logRest logTotal bound v : ℝ}
    (ht : t ≤ 0) (he : total = earlier+good+rest)
    (hm : total ≤ good+bound)
    (hg : v ≤ logGood) (hr : t*rest ≤ logRest)
    (hc : t*earlier+logGood+logRest ≤ logTotal) :
    v+t*bound ≤ logTotal := by
  linarith [mul_le_mul_of_nonpos_left (show earlier+rest ≤ bound by linarith) ht]

/-- A deterministic interval in the reflected path comparison.
u and v are the increments of the upper and lower regulators. -/
theorem reflected_interval {dx x y u v b : ℝ}
    (hx : 0 ≤ x) (hy : y ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : dx = y-x + u-v) :
    max 0 (dx-b) ≤ u := by
  exact max_le hu (by linarith)

/-- Charge a positive part to one of the two drifted paths plus
the part of the threshold not paid by the minimum length. -/
theorem reflected_charge {w t l b : ℝ} (ht : 0 ≤ t) (hl : 1 ≤ l) :
    max 0 (|w|-t*l) ≤
      max 0 (w-t*l/2-b) + max 0 (-w-t*l/2-b) + max 0 (b-t/2) := by
  have a := le_max_left (0:ℝ) (w-t*l/2-b)
  have c := le_max_left (0:ℝ) (-w-t*l/2-b)
  have d := le_max_left (0:ℝ) (b-t/2)
  refine max_le (by linarith) ?_
  have q := le_max_right (0:ℝ) (b-t/2)
  have h := mul_le_mul_of_nonneg_left hl ht
  rcases le_total 0 w with hw|hw
  · rw [abs_of_nonneg hw]
    linarith [le_max_right (0:ℝ) (w-t*l/2-b)]
  · rw [abs_of_nonpos hw]
    linarith [le_max_right (0:ℝ) (-w-t*l/2-b)]

/-- At a node with one terminal child, a sibling with m leaves
costs at least four thirds of the threshold for m=2 after including
the terminal child. Lengths are in units of the stopping threshold. -/
theorem frontier_sibling {m u v : ℝ}
    (hm : m = 2 ∨ 3 ≤ m)
    (hu : 1 ≤ u) (hb : 4*m ≤ 9*u) (hv : u ≤ 3*v) :
    4*(m+1) ≤ 9*(u+v) := by
  rcases hm with hm|hm <;> linarith

/-- Expected frontier price and fully observed increment energy.
Lengths have been rescaled to minimum width one. -/
theorem frontier_upper {g n l score r : ℝ}
    (hl : 0 < l) (hg : g ≤ 2.05*l + 3*n)
    (hn : 16*n ≤ 9*l) (hs : score ≤ g + r*l) :
    score < (r+3.74)*l := by
  linarith

/-- Keep the actual length in the positive-part rebate of
cart-propagation.md §8, before integrating over t. -/
theorem reflected_rebate (w t l b : ℝ) :
    max 0 (|w|-t*l) ≤
      max 0 (w-t*l/2-b) + max 0 (-w-t*l/2-b) + max 0 (b-t*l/2) := by
  have a := le_max_left (0:ℝ) (w-t*l/2-b)
  have c := le_max_left (0:ℝ) (-w-t*l/2-b)
  have d := le_max_left (0:ℝ) (b-t*l/2)
  refine max_le (by linarith) ?_
  have q := le_max_right (0:ℝ) (b-t*l/2)
  rcases le_total 0 w with hw|hw
  · rw [abs_of_nonneg hw]
    linarith [le_max_right (0:ℝ) (w-t*l/2-b)]
  · rw [abs_of_nonpos hw]
    linarith [le_max_right (0:ℝ) (-w-t*l/2-b)]

/-- Adaptive terminal lengths from 26 up, in physical units.
The reflected energy estimate and the terminal price cap are inputs. -/
theorem adaptive_cap {g n R score L : ℝ}
    (hr : 0 < R) (hl : L ≤ 3.634242) (hp : 0 ≤ L)
    (hg : g ≤ 2.74*R/26 + 2*n)
    (hs : score ≤ g + 0.719396*R - 2*n) :
    L*score < 2.997453*R := by
  have hb : score ≤ (2.74/26+0.719396)*R := by linarith
  have h := mul_le_mul_of_nonneg_left hb hp
  linarith [mul_le_mul_of_nonneg_right hl hr.le]

/-- Stop when length first falls below 76. Here w is the expected
sum of 3.8 times the ratios of minimum length to terminal length. -/
theorem cutoff_cap {g w n R score L : ℝ}
    (hr : 0 < R) (hl : L ≤ 3.634242) (hp : 0 ≤ L)
    (hg : g ≤ 6.58*R/(3.8*19) + w)
    (hn : 16*19*n ≤ 9*R)
    (hs : score ≤ g + 0.520*R + 7.230332*n - w) :
    L*score < 2.998947*R := by
  have hb : score ≤ (6.58/(3.8*19)+0.520+7.230332*9/(16*19))*R := by
    norm_num at hg hn hs ⊢
    linarith
  have h := mul_le_mul_of_nonneg_left hb hp
  linarith [mul_le_mul_of_nonneg_right hl hr.le]

/-- At one signed split the excess displacement beyond six and
four times the large midpoint slope forces a bridge crossing.
Here y = x/(1+sqrt(1-x²)) with x twice the fractional displacement. -/
theorem signed_displacement {y d t w v : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.27)
    (hw : 0 ≤ w) (ht : 6 ≤ t) (hd : t + 4*w ≤ d)
    (hv : (1-y^2)*d/4 - (1-y)*(0.625+w) ≤ v) :
    0.875 + 0.23*(t-6) ≤ v := by
  have hk : 0.23 ≤ (1-y^2)/4 := by nlinarith
  have hc : 0 ≤ 0.625*y - 1.5*y^2 := by nlinarith
  have hw' : 0 ≤ (y-y^2)*w := mul_nonneg (by nlinarith) hw
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (1-y^2)/4 by linarith),
    mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr ht)]

/-- Two child lengths compared with half the nominal parent length. -/
theorem displacement_children (e d : ℝ) (hd : 0 ≤ d) :
    max 0 (e/2+d-12) + max 0 (e/2-d-12) ≤ max 0 (e-12) + max 0 (d-6) := by
  have h₁ := le_max_left (0:ℝ) (e-12)
  have h₂ := le_max_right (0:ℝ) (e-12)
  have h₃ := le_max_left (0:ℝ) (d-6)
  have h₄ := le_max_right (0:ℝ) (d-6)
  rw [max_def, max_def]
  split_ifs <;> linarith

/-- Extra leaves in a subtree still active at nominal length 35.
If there are three or more leaves, the sibling inequality gives l ≥ 64. -/
theorem extra_leaves {l n : ℝ} (hl : 48 ≤ l) (hn : 4*48*n ≤ 9*l)
    (hi : n ≤ 2 ∨ 3 ≤ n) : n - 1 ≤ l - 47 := by
  rcases hi with h|h <;> linarith

/-- Price ceiling along 35 times a power of two. The inputs include the
integrated displacement and midpoint-slope tails, the count comparison,
the reflected energy bound and the maximum over all table labels. -/
theorem signed_cutoff_cap {g w n R score L m D Ω : ℝ}
    (hr : 0 < R) (hl : L ≤ 3.634242) (hp : 0 ≤ L)
    (hm : R = 35*m) (hd : D ≤ 0.04*m + 4*Ω) (ho : 4*Ω ≤ 0.02*m)
    (hn : n ≤ m + D) (hg : g ≤ 6.58*R/72 + w)
    (hs : score ≤ g + 0.445*R + 9.303*n - w) :
    L*score < 2.973308*R := by
  have hb : score ≤ (6.58/72+0.445+9.303*1.06/35)*R := by linarith
  have h := mul_le_mul_of_nonneg_left hb hp
  linarith [mul_le_mul_of_nonneg_right hl hr.le]

/-- Energy of the two linear ramps plus an upper bound for the central
arc. The reciprocal of this energy is the shared variance. -/
theorem window_energy {δ η : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 0.16)
    (he : 0 ≤ η) (hf : η < 1) :
    (1-δ^2)/(1-η) + δ^3/(1-δ^2) ≤ 1/(1-η) := by
  have h : 0 < 1-δ^2 := by nlinarith
  have a : δ^3/(1-δ^2) ≤ δ^2 := by
    rw [div_le_iff₀ h]
    nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ 1-δ^2 by nlinarith) (sq_nonneg δ)]
  refine le_trans (add_le_add le_rfl a) ?_
  rw [← le_sub_iff_add_le, div_sub' (by linarith : 1-η ≠ 0),
    div_le_div_iff_of_pos_right (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg δ) he]

/-- A displacement beyond the central window forces a crossing on one
half bridge if the midpoint slope is bounded below. -/
theorem window_crossing {y d : ℝ} (hy : 0 ≤ y) (hu : y ≤ 0.27)
    (hd : 9.5 ≤ d) : 1.675 ≤ (1-y^2)*d/4 - (1-y)*0.7 := by
  nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ 1-y^2 by nlinarith)]

/-- Amortize the variance lost on the ramps down to the frontier. -/
theorem window_reciprocals {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    75/(x+y) ≤ 25/x + 25/y - 25/(x+y) := by
  field_simp
  nlinarith [sq_nonneg (x-y)]

/-- Sum of prices plus the common unit, after charging exceptions.
The count and reciprocal sums can be expectations. -/
theorem window_lower {d n i j R score L : ℝ}
    (hr : 0 < R) (hl : L ≤ 3.634242) (hp : 0 ≤ L)
    (ha : 75*i ≤ 25*j)
    (hb : 2.077220*R ≤ L*(d + 0.998*n - 25*j))
    (hs : d + 0.998*(n-1) - 75*i - 0.0001*R/360 + 1 ≤ score) :
    2.077218*R < L*score := by
  have hx : d+0.998*n-25*j-0.0001*R/360 ≤ score := by linarith
  linarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_right hl hr.le]

/-- A winning site u beyond the threshold beats all earlier sites v
after replacing the comparison curve by a straight line of slope m. -/
theorem record_drift {bᵤ bᵥ gᵤ gᵥ u v m : ℝ}
    (hw : gᵤ-gᵥ ≤ bᵤ-bᵥ) (hr : m*u ≤ gᵤ) (hl : gᵥ ≤ m*v) :
    bᵥ-m*v ≤ bᵤ-m*u := by linarith

/-- Standardize the drift at distance t. Here y=x/(1+sqrt(1-x²))
and r=sqrt(1-x)=(1-y)/sqrt(1+y²). -/
theorem record_scale {a t y r : ℝ} (ht : 0 ≤ t) (hd : a ≤ t/4)
    (hy : 0 ≤ y) (hs : (1+y^2)*r^2 = (1-y)^2)
    (hb : y ≤ 1) :
    r*(t/4-a) ≤ (1-y^2)*t/4-(1-y)*a := by
  have h : r ≤ 1-y := by
    nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg r)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hd),
    mul_nonneg (show 0 ≤ y-y^2 by nlinarith) ht]

/-- Odd clipped tangent supplements at a shared cut. -/
theorem paired_supplements {p q s t : ℝ} (h : (s-t)/2 ≤ p+q) :
    -(max 0 (-s)+max 0 t)/2 ≤
      min 0.8 (max (-0.8) p) + min 0.8 (max (-0.8) q) := by
  have h₁ := le_max_left (0:ℝ) (-s)
  have h₂ := le_max_right (0:ℝ) (-s)
  have h₃ := le_max_left (0:ℝ) t
  have h₄ := le_max_right (0:ℝ) t
  have h₅ := le_max_left (-0.8:ℝ) p
  have h₆ := le_max_right (-0.8:ℝ) p
  have h₇ := le_max_left (-0.8:ℝ) q
  have h₈ := le_max_right (-0.8:ℝ) q
  rw [min_def, min_def]
  split_ifs <;> linarith

/-- Send either positive part of the length error down one level. -/
theorem record_children (e d D : ℝ) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    max 0 (e/2+d-2*D) + max 0 (e/2-d-2*D) ≤
      max 0 (e-2*D) + max 0 (d-D) := by
  have h₁ := le_max_left (0:ℝ) (e-2*D)
  have h₂ := le_max_right (0:ℝ) (e-2*D)
  have h₃ := le_max_left (0:ℝ) (d-D)
  have h₄ := le_max_right (0:ℝ) (d-D)
  rw [max_def, max_def]
  split_ifs <;> linarith

/-- Aggregate the cell bound for an internal node still active
at nominal length T-12. Its actual length is at least T. -/
theorem record_extra {T l g w v : ℝ} (ht : 0 < T) (hl : T ≤ l)
    (hw : g+w ≤ w*T) (hv : v*T ≤ (g+w)*l) :
    v ≤ g + w*(l-T+1) := by
  apply le_of_mul_le_mul_right _ ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hl)]

/-- Endpoint credits, with s and t the two chord slopes clipped at one.
The error r includes the clipping excess and the curvature allowance. -/
theorem paired_lower {p q s t r : ℝ} (hs : -1 ≤ s) (ht : t ≤ 1)
    (hr : 0 ≤ r) (hp : 0.61*(p+q) ≤ 0.305*(s-t)+r) :
    -0.305*(s-t)-r ≤ min 0.86 (max (-0.205) (-0.61*p)) +
       min 0.86 (max (-0.205) (-0.61*q)) := by
  have h₁ := le_max_left (-0.205:ℝ) (-0.61*p)
  have h₂ := le_max_right (-0.205:ℝ) (-0.61*p)
  have h₃ := le_max_left (-0.205:ℝ) (-0.61*q)
  have h₄ := le_max_right (-0.205:ℝ) (-0.61*q)
  rw [min_def, min_def]
  split_ifs <;> linarith

/-- The signed payment pays the endpoint correction even on a very
large winning noise. z is its absolute value, u the capped magnitude. -/
theorem shared_noise {z u q fee : ℝ} (hz : 0 ≤ z)
    (hu : u ≤ min 34 (z^2)) (hq : min 36 (z^2) ≤ q)
    (hf : fee ≤ 0.0085*z ∨ 6 ≤ z ∧ fee ≤ 1.02)
    (hb : fee ≤ 1.02) :
    0.99575*u - 0.00425 ≤ q-fee := by
  rcases le_total z 6 with h|h
  · rw [min_eq_right (by nlinarith : z^2 ≤ 36)] at hq
    rcases hf with hf|hf
    · nlinarith [sq_nonneg (z-1), (le_min_iff.mp hu).2]
    · nlinarith [hf.1, (le_min_iff.mp hu).1]
  · rw [min_eq_left (by nlinarith : 36 ≤ z^2)] at hq
    linarith [(le_min_iff.mp hu).1]

/-- Width needed to remove the interior part of an incident test.
The signed displacement d is positive when moving towards the midpoint. -/
theorem shared_interior {d v r c : ℝ} (hr : 0 ≤ r)
    (hv : 17+6*r+2.25*max 0 (d-4.5) ≤ v)
    (hc : 0.199 ≤ c) (ha : 8 < d ∨ 0.219 ≤ c ∨ d ≤ 0) :
    0.99 ≤ (v-2*d)*c-0.75-r := by
  have hl := le_max_left (0:ℝ) (d-4.5)
  have hu := le_max_right (0:ℝ) (d-4.5)
  have ht : 8+6*r ≤ v-2*d := by linarith
  have hp : 0 ≤ v-2*d := by linarith
  have hk := mul_le_mul_of_nonneg_left hc hp
  rcases ha with h|h|h
  · linarith
  · linarith [mul_le_mul_of_nonneg_left h hp]
  · linarith

/-- Normalized lower bound from first length below 84. B is the
expected sum of cell bases and e includes the short-leaf adjustment. -/
theorem shared_lower {B n e u v p t R score L : ℝ}
    (hr : 0 < R) (hl : L ≤ 3.634242) (hp : 0 ≤ L)
    (hi : 3*u+1/R ≤ v)
    (hb : 2.1019*R ≤ L*(B + 0.987*n - 47/3*v + 0.2*t))
    (hw : 0.987*(n-1) - 47*u + 47/R ≤ p + e)
    (hs : 1+B+p-0.52 ≤ score)
    (he : e+0.2*t ≤ 0.02*R/84) :
    2.101*R < L*(score+0.52-188/(3*R)) := by
  have hx : B+0.987*n-47/3*v+0.2*t-0.02*R/84 ≤ score+0.52-188/(3*R) := by
    rw [show 188/(3*R) = 188/3*(1/R) by field_simp]
    rw [show 47/R = 47*(1/R) by ring] at hw
    linarith
  linarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_right hl hr.le]

theorem shared_uniform {score R L : ℝ} (hr : 0 < R) (hl : L ≤ 3.634242)
    (hp : 0 ≤ L) (hs : 2.101*R < L*(score+0.52-188/(3*R))) :
    2.097*R < L*score := by
  have hx : 0.52-188/(3*R) ≤ 0.00108*R := by
    field_simp
    nlinarith [sq_nonneg (27*R-6500)]
  linarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_right hl hr.le]

end OracleCount.Cart.Layers
