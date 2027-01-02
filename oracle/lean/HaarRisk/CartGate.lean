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

end OracleCount.Cart.Gate
