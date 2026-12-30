module
public import HaarRisk.CartShort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Short terminal trees for one long root. The exterior conditioning,
Brownian estimates and the open uniform bridge test are in cart-gate.md. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Gate

open MeasureTheory

/-- Tree stopped at the short cutoff. Each split has a noise charge and a
fraction of the remaining budget passed to the left child. -/
inductive Tree where
  | tip (b : ℝ) (hb : 0 ≤ b)
  | split (b n p : ℝ) (hb : 0 ≤ b) (hn : 0 ≤ n) (hp : p ∈ Set.Icc (0:ℝ) 1)
      (l r : Tree)

/-- Optimal cost excluding the common noise, with forced stops at tips. -/
def best : Tree → ℝ
  | .tip b _ => b
  | .split b n _ _ _ _ l r => min b (n + best l + best r)

/-- The payment at a node uses only the budget received along its path. -/
def price : Tree → ℝ → ℝ
  | .tip b _, t => min t b
  | .split b n p _ _ _ l r, t =>
    let a := min (min t b) n
    let u := min t b - a
    a + price l (p*u) + price r ((1-p)*u)

theorem price_bounds (T : Tree) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ price T t ∧ price T t ≤ t ∧ price T t ≤ best T := by
  induction T generalizing t with
  | tip b hb => exact ⟨le_min ht hb, min_le_left _ _, min_le_right _ _⟩
  | split b n p hb hn hp l r il ir =>
    let a := min (min t b) n
    let u := min t b - a
    have ha : 0 ≤ a := le_min (le_min ht hb) hn
    have hu : 0 ≤ u := sub_nonneg.mpr (min_le_left _ _)
    obtain ⟨hl,hl',hl''⟩ := il (p*u) (mul_nonneg hp.1 hu)
    obtain ⟨hr,hr',hr''⟩ := ir ((1-p)*u) (mul_nonneg (sub_nonneg.mpr hp.2) hu)
    have h : a + price l (p*u) + price r ((1-p)*u) ≤ min t b := by
      linarith [show u = min t b - a from rfl]
    exact ⟨add_nonneg (add_nonneg ha hl) hr, h.trans (min_le_left _ _),
      le_min (h.trans (min_le_right _ _))
        (add_le_add (add_le_add (min_le_right _ _) hl'') hr'')⟩

/-- Keep payments for at most d cuts. A tip reached at depth d still
pays its bias up to the incoming budget. Unfinished subtrees pay zero. -/
def early : ℕ → Tree → ℝ → ℝ
  | _, .tip b _, t => min t b
  | 0, .split .., _ => 0
  | d+1, .split b n p _ _ _ l r, t =>
    let a := min (min t b) n
    let u := min t b - a
    a + early d l (p*u) + early d r ((1-p)*u)

theorem early_bounds (d : ℕ) (T : Tree) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ early d T t ∧ early d T t ≤ price T t := by
  induction T generalizing d t with
  | tip b hb => cases d <;> exact ⟨le_min ht hb, le_rfl⟩
  | split b n p hb hn hp l r il ir =>
    cases d with
    | zero => exact ⟨le_rfl, (price_bounds (.split b n p hb hn hp l r) t ht).1⟩
    | succ d =>
      let a := min (min t b) n
      let u := min t b - a
      have ha : 0 ≤ a := le_min (le_min ht hb) hn
      have hu : 0 ≤ u := sub_nonneg.mpr (min_le_left _ _)
      obtain ⟨hl,hl'⟩ := il d (p*u) (mul_nonneg hp.1 hu)
      obtain ⟨hr,hr'⟩ := ir d ((1-p)*u) (mul_nonneg (sub_nonneg.mpr hp.2) hu)
      exact ⟨add_nonneg (add_nonneg ha hl) hr, add_le_add (add_le_add le_rfl hl') hr'⟩

/-- At a short split with charge at least its bias gain, all savings are
covered by the children's allowances. At the first cheaper split the whole
bias bounds any saving, since pruning costs are nonnegative. -/
theorem short_step {b n bl br kl kr dl dr : ℝ} (h : b ≤ n + bl + br)
    (hl : bl ≤ kl + dl) (hr : br ≤ kr + dr) (hd : 0 ≤ dl + dr) :
    b ≤ min b (n + kl + kr) + (dl + dr) := by
  rw [← min_add_add_right]
  exact le_min (by linarith) (by linarith)

theorem short_loss (m : ℕ) :
    ∑ k ∈ Finset.range m, (0.001 * 3.64 * (0.67 * (1/2)^k)^2 / 12 : ℝ) <
      0.000184 := by
  let c : ℝ := 0.001 * 3.64 * 0.67^2 / 12 * (4/3)
  have h : ∑ k ∈ Finset.range m, (0.001 * 3.64 * (0.67 * (1/2)^k)^2 / 12 : ℝ) =
      c - c * ((1/2)^m)^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      unfold c
      ring
  rw [h]
  exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg (by unfold c; norm_num) (sq_nonneg _)))
    (by unfold c; norm_num)

/-- Passing a deterministic stopping frontier costs nothing for a lower
bound. Even a pruning stopped above it pays at least both child bounds. -/
theorem pass_frontier {b n bl br kl kr al ar : ℝ} (h : bl + br ≤ b) (hn : 0 ≤ n)
    (hl : al ≤ bl) (hr : ar ≤ br) (hl' : al ≤ kl) (hr' : ar ≤ kr) :
    al + ar ≤ min b (n + kl + kr) :=
  le_min ((add_le_add hl hr).trans h) (by linarith)

/-- The deterministic loss to the midpoint absorbs the perturbation
bound outside the restricted search. Scores here are scaled by √l/2. -/
theorem midpoint {l x v B B₀ : ℝ} (hv : 0.866 ≤ v)
    (he : l^2 * (1 - v^2) = 4 * x^2)
    (h : B - v*B₀ < 0.232 * x^2) :
    l^2*v/8 + B/v < l^2/8 + B₀ := by
  have hv' : 0 < v := by linarith
  have hu : 0.232 * x^2 ≤ l^2*v*(1-v)/8 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+v by linarith)
    have hc : 0.232 * (1+v) ≤ v/2 := by linarith
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg x),
      congrArg (fun w : ℝ => w * v) he]
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hv']
  linarith

/-- The maximum inward reach of an ordinary search is 32. -/
theorem screened {centre cut near x : ℝ} (h : centre - 16 ≤ cut)
    (hnear : cut + 32 ≤ near) (hx : near < x) : centre + 16 < x := by
  linarith


theorem horizon {l : ℕ → ℝ} (h0 : l 0 ≤ 96)
    (hs : ∀ i, l (i+1) ≤ 3/4 * l i) : l 18 ≤ 0.67 := by
  have hl (i : ℕ) : l i ≤ (3/4)^i * 96 := by
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ]; linarith [hs i]
  exact (hl 18).trans (by norm_num)

/-- In inward coordinates, the last parent's discrepancy from the
terminal slope is determined by its winning noise. -/
theorem last_slope {s m y₀ y₁ r z : ℝ} (hs : 0 < s)
    (h : y₀ = y₁ - m*s + r*z) : m - (y₁-y₀)/s = r*z/s := by
  field_simp
  linarith

/-- The latest wall has reach less than s-32. The opposite wall has
reach at most 32, so a positive length of free bridge separates them. -/
theorem free_middle {s l d d' : ℝ} (hl : 96 < l) (hs : l = 2*(s+d))
    (hd : -16 ≤ d') : (16-d) + (16-d') < s := by
  linarith

/-- At an ancestor endpoint, convert the signed contrast comparison
to a bound on the terminal chord residual y, in inward coordinates. -/
theorem wall {l r r₀ d t β y z : ℝ} (hl : 0 < l) (hr : 0 < r) (hr₀ : 0 < r₀)
    (he : l * (r₀^2 - r^2) = t^2 + 2*d*t) :
    l*r/2 + (y - β*t + r₀*z)/r ≤ l*r₀/2 + z ↔
      y ≤ β*t + (t^2 + 2*d*t)*(r/2 - z/l)/(r+r₀) := by
  have ha : (t^2 + 2*d*t)*(r/2 - z/l)/(r+r₀) = (r₀-r)*(l*r/2-z) := by
    rw [← he]
    field_simp
    ring
  rw [ha, ← le_sub_iff_add_le', div_le_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- Discard all terminal intervals meeting the very large windows.
The potential difference pays for one dyadic scale at a time. -/
theorem giant_loss (m : ℕ) :
    ∑ j ∈ Finset.range m, (3 * (64 * ((j:ℝ)+2) + 192) / (96 * 2^(24+j)) : ℝ) <
      0.0000015 := by
  let f (j : ℕ) : ℝ := (4 * (j:ℝ) + 24) / 2^(24+j)
  have h : ∑ j ∈ Finset.range m, (3 * (64 * ((j:ℝ)+2) + 192) / (96 * 2^(24+j)) : ℝ) =
      f 0 - f m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      unfold f
      push_cast
      rw [← Nat.add_assoc, pow_succ]
      ring
  rw [h]
  exact lt_of_le_of_lt (sub_le_self _ (by unfold f; positivity)) (by unfold f; norm_num)

section Conditioning

variable {Ω ι : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A different exterior σ-field can be used for each deterministic core.
The weight is zero unless the candidate exists and passes its walls. -/
theorem weighted_test (s : Finset ι) (g w : ι → Ω → ℝ)
    (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ m₀)
    (hg : ∀ i ∈ s, Integrable (g i) μ) (hw : ∀ i ∈ s, Integrable (w i) μ)
    (ht : ∀ i ∈ s, 0 ≤ᵐ[μ] μ[(fun x => g i x - 3.001 * w i x) | m i]) :
    3.001 * (∫ x, ∑ i ∈ s, w i x ∂μ) ≤ ∫ x, ∑ i ∈ s, g i x ∂μ := by
  rw [integral_finsetSum s hw, integral_finsetSum s hg, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := integral_nonneg_of_ae (ht i hi)
  rw [integral_condExp (hm i), integral_sub (hg i hi) ((hw i hi).const_mul _),
    integral_const_mul] at h
  exact sub_nonneg.mp h

/-- Replace the score inside each accepted core by its conditional mean
given that it passed. Both weighted contributions vanish on rejection. -/
theorem replace_score (s : Finset ι) (g j : ι → Ω → ℝ)
    (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ m₀)
    (hg : ∀ i ∈ s, Integrable (g i) μ) (hj : ∀ i ∈ s, Integrable (j i) μ)
    (he : ∀ i ∈ s, μ[g i | m i] =ᵐ[μ] μ[j i | m i]) :
    (∫ x, ∑ i ∈ s, g i x ∂μ) = ∫ x, ∑ i ∈ s, j i x ∂μ := by
  rw [integral_finsetSum s hg, integral_finsetSum s hj]
  apply Finset.sum_congr rfl
  intro i hi
  have h := integral_congr_ae (he i hi)
  rwa [integral_condExp (hm i), integral_condExp (hm i)] at h

open Filter Topology

/-- Pass to the contact limit on the actual realized terminals. No
uniform lower bound on the individual passage probabilities is needed. -/
theorem contact_test {mass J : Ω → ℝ} {F : ℕ → Ω → ℝ} {score : ℝ}
    (hm : Integrable mass μ) (hj : Integrable J μ)
    (hf : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ 2800)
    (he : ∀ n, (∫ x, F n x ∂μ) = score)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (J x)))
    (ht : ∀ᵐ x ∂μ, 3.001 * mass x ≤ J x) :
    3.001 * (∫ x, mass x ∂μ) ≤ score := by
  have h := tendsto_integral_of_dominated_convergence (fun _ => 2800) hf
    (integrable_const _) hb hl
  simp only [he] at h
  have h' := integral_mono_ae (hm.const_mul 3.001) hj ht
  rw [integral_const_mul, tendsto_nhds_unique h tendsto_const_nhds] at h'
  exact h'

end Conditioning

/-- In units of one equal-bin block. The inputs are expected retained
length fraction, retained score, true frontier score and expected root cost. -/
theorem gap {mass retained actual cost : ℝ} (hm : 1 - 0.000002 ≤ mass)
    (ht : 3.001 * mass ≤ retained) (ha : retained ≤ actual + 2800 * 0.0000001)
    (hs : actual ≤ cost + 0.000184) : 3.0005 < cost := by
  linarith

/-- Change of chord in the credit for a single endpoint. The two
cutoffs differ by 0.4, so the change costs at most 5/8 of its square. -/
theorem contact_change (r x : ℝ) :
    min 13 (max 0 (-r-0.7)) ≤ min 13 (max 0 (-(r+x)-0.3)) + (5/8)*x^2 := by
  have h := sq_nonneg (x-0.8)
  have k := sq_nonneg x
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Each child below the frontier receives a length-dependent allowance.
A node with two terminal children can pay more to the shorter one. -/
def allowance (x : ℝ) := max 0 (1.68-0.05*x)

def provision (x : ℝ) := 0.996 - 34/(3*x)

theorem last_pair {x y : ℝ} (hx : 16 ≤ x) (hy : 16 ≤ y) (hl : 48 ≤ x+y) :
    1.087*(allowance x+allowance y) ≤ provision (x+y) + (0.996-34/(x+y)) := by
  have h : allowance x + allowance y ≤ 0.96 := by
    simp only [allowance, max_def]
    split_ifs <;> linarith
  unfold provision
  have hp : 0 < x+y := by linarith
  have hk := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 34)
    (by norm_num : (0:ℝ) < 48) hl)
  have hg := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 34)
    (by norm_num : (0:ℝ) < 144) (show 144 ≤ 3*(x+y) by linarith))
  linarith

theorem last_single {x y : ℝ} (hy : 48 ≤ y) (hx : y-x ≤ 16) :
    1.087*allowance x+provision y ≤ provision (x+y)+(0.996-34/(x+y)) := by
  have ha : allowance x ≤ 0.08 := max_le (by norm_num) (by linarith)
  have h : 48 ≤ x+y := by linarith
  unfold provision
  have hk := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 34)
    (by norm_num : (0:ℝ) < 48) h
  have hg := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 34)
    (by linarith : 0 < 3*y) (show 3*y ≤ 3*(x+y) by linarith)
  linarith

theorem interior_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    provision x+provision y ≤ provision (x+y)+(0.996-34/(x+y)) := by
  unfold provision
  have hp := add_pos hx hy
  field_simp
  nlinarith [sq_nonneg (x-y)]

/-- The tree sum, with F the total allowance, P the sum of the
endpoint credits, Z the energy, B the pre-debit window payment and
K the terminal cost. Errors include all changes of law and truncation. -/
theorem shorter_gate {R L F P Z B K e u v w J : ℝ}
    (hr : 0 < R) (hl : L ≤ 3.635) (hp : 0 < L) (hc : 0 ≤ P)
    (hF : 1.087*F ≤ B + 0.996 + e)
    (hZ : B ≤ 1.087*Z + (25/48)*P + u)
    (hK : 3.001*R/L - F + 0.48*P ≤ K + v)
    (hJ : 1 + Z + K ≤ J + w)
    (he : e+u+1.087*(v+w) ≤ 1.087*0.0091*R/48) :
    3.0003*R < L*J := by
  have ht : 3.001*R/L < J + 0.0091*R/48 := by linarith
  rw [div_lt_iff₀ hp] at ht
  nlinarith [mul_le_mul_of_nonneg_right hl hr.le]

/-- Summation by parts with a nonpositive gap at the observed knots.
The last test slope can be padded by zero. -/
theorem steep_knots (g b : ℕ → ℝ) (n : ℕ) (hz : b 0 = 0)
    (hc : ∀ i < n, b (i+1) ≤ 0) (hg : ∀ i < n, g i ≤ g (i+1)) :
    g n * b n ≤ ∑ i ∈ Finset.range n, g i * (b (i+1)-b i) := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ht := ih (fun i hi => hc i (by omega)) (fun i hi => hg i (by omega))
    have hp := mul_le_mul_of_nonpos_right (hg n (by omega)) (hc n (by omega))
    linarith

/-- Subtract a linear path with slope t before comparing with the
quadratic. The observed chord has zero total increment. -/
theorem steep_energy {ι : Type} [Fintype ι] (h x g : ι → ℝ) (t : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hx : ∑ i, h i * x i = 0)
    (hp : ∑ i, h i * g i^2 ≤ ∑ i, h i * g i * (x i-t)) :
    (∑ i, h i * g i^2) - (∑ i, h i)*t^2 ≤ ∑ i, h i * x i^2 := by
  have hz : 0 ≤ ∑ i, h i * (x i-t-g i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hh i) (sq_nonneg _)
  have hi : (∑ i, h i * (x i-t-g i)^2) =
      (∑ i, h i*x i^2) + (∑ i, h i*g i^2) + (∑ i, h i)*t^2 -
      (∑ i, h i*g i*(x i-t))*2 - (∑ i, h i*x i)*(2*t) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hi, hx] at hz
  linarith

/-- If the segment crossing the vertex goes beyond the known wall
or has positive secant, its stopping bias covers the missing integral. -/
theorem steep_crossing {x y d v : ℝ} (hx : 0 ≤ x)
    (hv : v = 12/7 * (1.052*d)) (ht : x ≤ v)
    (hc : 2*d ≤ y ∨ 2*v ≤ x+y) :
    (7/12:ℝ)^2*(v-x)^3/3 ≤ (y-x)^3/12 := by
  have hd : 0 ≤ d := by linarith
  have hh : 1.1085*(v-x) ≤ y-x := by rcases hc with h|h <;> linarith
  have hp := pow_nonneg (sub_nonneg.mpr ht) 3
  linarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr ht)) hh 3]

/-- The reserve for a stopping or negative split covers the
deterministic wall credit in addition to all strict descendant biases. -/
theorem steep_release {d b D C : ℝ} (hd : 0 ≤ d) (hb : 4*d ≤ b)
    (hD : D ≤ 2*d^3/3) (hC : C ≤ 7*b^3/192) :
    D+C ≤ 3*b^3/64 := by
  linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 4*d) hb 3]

theorem steep_target {l D cost P Q : ℝ} (hl : l ≤ 48) (hd : 34.54 ≤ D)
    (hcost : D + 0.57*(l-22.8) - 4 ≤ cost)
    (hp : P ≤ 5.2) (hq : Q ≤ 5.2) :
    0.826*l + 0.48*(P+Q) < cost := by
  linarith

/-- In the two-tip case the displacements at the two ends of the
same cut have opposite signs. X is the surplus over the cap. -/
theorem parent_pair {a X d : ℝ} :
    let g := 1.992 - 136/(3*a) + X
    1.087*((g/(2*1.087)+d/40)+(g/(2*1.087)-d/40)) =
      provision a + (0.996-34/a) + X := by
  dsimp [provision]
  rw [show 136/(3*a) = (136/3)*(1/a) by ring,
      show 34/(3*a) = (34/3)*(1/a) by ring, show 34/a = 34*(1/a) by ring]
  ring

theorem parent_single {a y X : ℝ} :
    1.087*((0.996-136/(3*a)+34/(3*y)+X)/1.087) + provision y =
      provision a + (0.996-34/a) + X := by
  unfold provision
  rw [show 136/(3*a) = (136/3)*(1/a) by ring,
      show 34/(3*a) = (34/3)*(1/a) by ring, show 34/a = 34*(1/a) by ring]
  ring

/-- Endpoint pressure is paid only at inherited ends. P is the sum
of the terminal charges each multiplied by its own coefficient. -/
theorem parent_gate {R L F P Z B X K e u v w J : ℝ}
    (hr : 0 < R) (hl : L ≤ 3.635) (hp : 0 < L)
    (hF : 1.087*F ≤ B + X + 0.996 + e)
    (hZ : B + X ≤ 1.087*Z + 1.087*P + u)
    (hK : 3.001*R/L - F + P ≤ K + v)
    (hJ : 1 + Z + K ≤ J + w)
    (he : e+u+1.087*(v+w) ≤ 1.087*0.0091*R/48) :
    3.0003*R < L*J := by
  have ht : 3.001*R/L < J + 0.0091*R/48 := by linarith
  rw [div_lt_iff₀ hp] at ht
  nlinarith [mul_le_mul_of_nonneg_right hl hr.le]

/-- Lower the search contrast by the proposed nonnegative payment at
each location. Only the original winner has to be tested here. -/
theorem lower_contrast {score reduced payment step : ℝ} (hs : 0 < step)
    (h : score - step * payment ≤ reduced) :
    (score - reduced) / step ≤ payment := by
  rw [div_le_iff₀ hs]
  linarith

/-- F and G are the two cumulative masses, f and g their values
under the tighter incoming tests. The ratio h is supplied by FKG. -/
theorem contrast_ratio {F G f g r : ℝ} (hf : 0 < f) (hle : f ≤ g)
    (h : F*g ≤ G*f) (hr : r*f ≤ F) : r*(g-f) ≤ G-F := by
  apply le_of_mul_le_mul_right _ hf
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hle)]

/-- Quadratic minorant for the harmonic interpolation used to
lower-bound the geometric interpolation between two cap masses. -/
theorem harmonic_floor {s t u m : ℝ} (hm : 0 < m)
    (hs : m ≤ s) (ht : m ≤ t) (hu : 0 ≤ u) (hv : u ≤ 1) :
    (1-u)*s + u*t - (t-s)^2*u*(1-u)/m ≤ s*t/((1-u)*t+u*s) := by
  have hb : m ≤ (1-u)*t+u*s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ht),
      mul_nonneg hu (sub_nonneg.mpr hs)]
  have hb' := hm.trans_le hb
  have h0 := mul_nonneg (mul_nonneg (sq_nonneg (t-s)) hu) (sub_nonneg.mpr hv)
  calc
    _ ≤ (1-u)*s + u*t - (t-s)^2*u*(1-u)/((1-u)*t+u*s) :=
      sub_le_sub_left (div_le_div_of_nonneg_left h0 hm hb) _
    _ = _ := by field_simp; ring

/-- A local payment and a bound on the sum of the two child
deficits suffice for the terminal test at this pin history. -/
theorem tilt_children {cost q child target F Q : ℝ} (hc : q+child ≤ cost)
    (hp : 0.8108 - 9*0.000025 ≤ q) (hr : target + Q - F - 0.8105 ≤ child) :
    target - F + Q ≤ cost := by
  linarith

/-- Transfer an allowance depending on displacement at the pin.
D is the sum of both child deficits. -/
theorem displacement_payment {D p z d : ℝ}
    (hp : min 36 z ≤ p)
    (hd : D ≤ 1.49 - d^2/5 + max 0 (min 36 z - 4)) :
    min 4 z + d^2/5 - 1.49 ≤ p - D := by
  rcases le_total z 4 with h | h
  · rw [min_eq_right (by linarith : z ≤ 36)] at hp hd
    rw [max_eq_left (by linarith : z - 4 ≤ 0)] at hd
    rw [min_eq_right h]
    linarith
  · have hm : 4 ≤ min 36 z := le_min (by norm_num) h
    rw [max_eq_right (by linarith : 0 ≤ min 36 z - 4)] at hd
    rw [min_eq_left h]
    linarith

theorem displacement_tail {D z d : ℝ} (hd : d^2 ≤ 36)
    (hz : 4.23^2 ≤ z) (hD : D ≤ 8.15) :
    D ≤ 1.49 - d^2/5 + max 0 (min 36 z - 4) := by
  have hm : 4.23^2 ≤ min 36 z := le_min (by norm_num) hz
  linarith [le_max_right (0:ℝ) (min 36 z - 4)]

theorem displacement_transfer {target ext K F : ℝ}
    (h : target + 1.0374 - 1.49 ≤ ext)
    (hv : ext ≤ K + 1153 * 0.000025) (hf : 0.4817 ≤ F) :
    target - F < K := by
  linarith

/-- Same deterministic implication for either centered charge. -/
theorem centered_step {localCost children D q pay allowance target : ℝ}
    (hp : pay + children ≤ localCost)
    (hd : target - children ≤ D)
    (hc : D + q - pay ≤ allowance) :
    target + q - allowance ≤ localCost := by
  linarith

theorem centered_exceptions {D q z : ℝ} (hD : D ≤ 8.15)
    (hq : q ≤ 18.60) (hz : 5^2 ≤ z) : D + q - min 36 z ≤ 1.81 := by
  linarith [show (5:ℝ)^2 ≤ min 36 z from le_min (by norm_num) hz]

theorem junction_exceptions {D q z : ℝ} (hD : D ≤ 5.08)
    (hq : q ≤ 9.375) (hz : 3.56^2 ≤ z) : D + q - min 16 z ≤ 1.85 := by
  linarith [show (3.56:ℝ)^2 ≤ min 16 z from le_min (by norm_num) hz]

theorem junction_pair {D₁ D₂ p q : ℝ}
    (h₁ : D₁ + 0.959 ≤ 1.85) (h₂ : D₂ + 0.959 ≤ 1.85)
    (hp : 0 ≤ p) (hq : q ≤ 0.026) : D₁+D₂+q-p ≤ 1.81 := by
  linarith

theorem centered_transfer {target ext K F : ℝ}
    (h : target + 1.35714 - 1.81 ≤ ext)
    (hv : ext ≤ K + 1153 * 0.000025) (hf : 0.4817 ≤ F) :
    target - F < K := by
  linarith

/-- If the absolute winner has positive height m and signal s, this
is the exact saving of keeping the split and pruning both children. -/
theorem positive_saving (s m : ℝ) :
    max 0 (s^2 - (m-s)^2) = max 0 (2*s*m-m^2) := by
  congr 1
  ring

/-- Two-sided tube kernel. The error bound uses the distance of
each ordinate from the lower line clipped to the common width. -/
theorem strip_separation {w e t d : ℝ} (ht : t ≤ w) (he : 0 ≤ e)
    (hw : e ≤ w) (hd : 0 ≤ d) (hl : t - e ≤ d) (hp : 0 ≤ t) :
    (w-e)^2 ≤ d^2 + 2*(w^2-t^2) := by
  rcases le_total t e with h | h
  · nlinarith [sq_nonneg (w-e), sq_nonneg d, mul_nonneg
      (sub_nonneg.mpr h) (show 0 ≤ e+t by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht) he,
      mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ d + (t-e) by linarith)]

theorem six_obstruction {V S a b : ℝ} (hV : 9.909 ≤ V)
    (hS : 2*0.5568 + 0.5573 + 0.6303 ≤ S)
    (ha : V - 9 + S ≤ a+b) :
    3.210 < a+b ∧ 1.85 + 0.6647 + 0.6755 < a+b := by
  constructor <;> linarith

end OracleCount.Cart.Gate
