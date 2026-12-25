module

public import TameBins.MomentMain
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Tools for named densities

* `HasCountLaw f D`: the conclusion of `CountLaw`, with the constant `countC`.
* `rate_integrable_of_sqrt`: it is enough that `√|f'|` is integrable at the ends of the line and at
  the poles.
* `goodEnd_of_power`: a side of a point where `f` behaves like a power of the distance.
* `bent_of_log`: pieces of a density whose logarithmic derivative is a rational function.
-/

open MeasureTheory Set Filter Polynomial
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins

variable {f t : ℝ → ℝ} {D : Set ℝ} {l : Filter ℝ} {p C K z x : ℝ}

/-- **The count law for one density.** The integral of `(f |f'|)^(1/3)` is finite and positive. With
a probability that tends to one, there is a best histogram with bins in `D`, and in all of them the
number of bins is about `κ n^(2/3)` times this integral, and the shares of the bins with
`k = 1, 2, …` observations are close to the Borel law. The constant `κ = countC` is the same for all
densities. -/
def HasCountLaw (f : ℝ → ℝ) (D : Set ℝ) : Prop := Integrable (rate f) ∧ 0 < ∫ x, rate f x ∧
  ∀ ε : ℝ, 0 < ε → Likely f D fun n c =>
    |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - OracleCount.SharpCount.countC * ∫ x, rate f x| ≤ ε ∧
    ∑' k, |share c (k + 1) - OracleCount.borelMass (k + 1)| ≤ ε

theorem hasCountLaw (hf : Shape f) (hD : IsDomain f D) (hs : ∃ x, deriv f x ≠ 0)
    (hi : Integrable (rate f)) : HasCountLaw f D :=
  have hI := Finite.rate_pos hf hi hs
  ⟨hi, hI, fun _ hε => Finite.likely hf hD hi hI window_goal few_goal flat_goal exhaust_goal hε⟩

/-- The law for one domain gives the law for each other domain. -/
theorem HasCountLaw.domain {D' : Set ℝ} (h : HasCountLaw f D) (hf : Shape f)
    (hD : IsDomain f D') : HasCountLaw f D' := by
  refine hasCountLaw hf hD ?_ h.1
  by_contra! h0
  have h1 : rate f = 0 := by ext x; simp [rate, h0 x]
  exact h.2.1.ne' (by rw [h1]; simp)

/-! ## The rate from `√|f'|` -/

/-- `(f |f'|)^(1/3)` is at most `f + 2 √|f'|`. -/
theorem rate_of_sqrt (hf : Density f) (hl : Side l)
    (h : IntegrableAtFilter (fun x => √|deriv f x|) l) : IntegrableAtFilter (rate f) l := by
  refine hl.integrable_of_le ((hf.meas.mul (measurable_deriv f).abs).pow_const _) ?_
    (((hf.integrable.integrableAtFilter l).add h).add h)
  refine Eventually.of_forall fun x => ?_
  have h0 := Real.sqrt_nonneg |deriv f x|
  have h1 := geom_le_add (hf.nonneg x) h0 h0
  rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg _)] at h1
  rwa [rate, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (hf.nonneg x) (abs_nonneg _)) _)]

theorem rate_integrable_of_sqrt (hf : Shape f)
    (top : IntegrableAtFilter (fun x => √|deriv f x|) atTop)
    (bot : IntegrableAtFilter (fun x => √|deriv f x|) atBot)
    (h : ∀ z ∈ poles f, IntegrableAtFilter (fun x => √|deriv f x|) (𝓝[>] z) ∧
      IntegrableAtFilter (fun x => √|deriv f x|) (𝓝[<] z)) : Integrable (rate f) :=
  rate_integrable_of_ends hf (rate_of_sqrt hf.density (Or.inl (Or.inl rfl)) top)
    (rate_of_sqrt hf.density (Or.inl (Or.inr rfl)) bot) fun z hz =>
      ⟨rate_of_sqrt hf.density (Or.inr ⟨z, Or.inl rfl⟩) (h z hz).1,
        rate_of_sqrt hf.density (Or.inr ⟨z, Or.inr rfl⟩) (h z hz).2⟩

/-- `√|f'|` is integrable next to an interval on which `f` is constant. -/
theorem sqrt_of_const {c : ℝ} (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z) (h : ∀ᶠ x in l, f x = c) :
    IntegrableAtFilter (fun x => √|deriv f x|) l :=
  integrableAt_of_bounded (C := 0) hl
    ((deriv_eq_zero_of_const hl h).mono fun x hx => by simp [hx])

/-- `√|f'|` is integrable at an end of the line near which `f` vanishes. -/
theorem sqrt_of_zero (hl : l = atTop ∨ l = atBot) (h : ∀ᶠ x in l, f x = 0) :
    IntegrableAtFilter (fun x => √|deriv f x|) l := by
  refine integrableAt_of_decay (C := 0) hl ?_
  filter_upwards [spread_line hl h] with x hx
  have h1 : f =ᶠ[𝓝 x] fun _ => 0 := hx
  rw [h1.deriv_eq, deriv_const]
  simp

theorem notMem_poles_of_continuousAt (h : ContinuousAt f z) : z ∉ poles f := fun hz =>
  hz ⟨f z + 1, (h.eventually_lt_const (lt_add_one _)).mono fun _ hx => hx.le⟩

theorem notMem_poles_of_const {c : ℝ} (h : ∀ᶠ x in 𝓝 z, f x = c) : z ∉ poles f := fun hz =>
  hz ⟨c, h.mono fun _ hx => hx.le⟩

/-! ## Powers of the distance -/

/-- Let `t` be the distance to `z`. If `f ≤ C t^p` and `t |f'| / f = |p + t k|` with a bounded `k`
on one side of `z`, and `p > -1`, then this side of `z` is good. -/
theorem goodEnd_of_power (hl : l = 𝓝[>] z ∨ l = 𝓝[<] z) (hp : -1 < p) (k : ℝ → ℝ)
    (h : ∀ᶠ x in l, 0 < f x ∧ f x ≤ C * |x - z| ^ p ∧
      |x - z| * |deriv f x| = |p + |x - z| * k x| * f x ∧ |k x| ≤ K) :
    GoodEnd f l (fun x => |x - z|) ∧ IntegrableAtFilter (fun x => √|deriv f x|) l := by
  have hE : IsEnd l fun x => |x - z| := Or.inr ⟨z, hl, rfl⟩
  have hK : 0 ≤ K := by
    have := hE.side.neBot
    obtain ⟨x, hx⟩ := h.exists
    exact (abs_nonneg _).trans hx.2.2.2
  obtain ⟨_, _, -, -, -, ht⟩ := hE.dir
  have ht : ∀ᶠ x in l, 0 < |x - z| := ht.mono fun x hx => hx.1
  have t0 : Tendsto (fun x => |x - z|) l (𝓝 0) := by
    have h1 : ContinuousAt (fun x => |x - z|) z := by fun_prop
    have h2 := h1.tendsto
    rw [sub_self, abs_zero] at h2
    exact h2.mono_left (by rcases hl with rfl | rfl <;> exact nhdsWithin_le_nhds)
  have k0 : Tendsto (fun x => |x - z| * k x) l (𝓝 0) := by
    have h3 : Tendsto (fun x => |x - z| * K) l (𝓝 0) := by simpa using t0.mul_const K
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_left hx.2.2.2 (abs_nonneg _)
  have ord : ∀ᶠ x in l, order f (fun x => |x - z|) x = |p + |x - z| * k x| := by
    filter_upwards [h] with x hx
    rw [order, hx.2.2.1, mul_div_assoc, div_self hx.1.ne', mul_one]
  have lim : Tendsto (order f fun x => |x - z|) l (𝓝 |p|) := by
    have h3 := (k0.const_add p).abs
    rw [add_zero] at h3
    exact h3.congr' (ord.mono fun x hx => hx.symm)
  have hg : IntegrableAtFilter (fun x => √|deriv f x|) l := by
    have h1 := hE.integrable_rpow (γ := (1 - p) / 2) (Or.inr ⟨⟨z, hl⟩, by linarith⟩)
    obtain ⟨S, hS, h2⟩ := h1
    refine hE.side.integrable_of_le (measurable_deriv f).abs.sqrt ?_
      ⟨S, hS, h2.const_mul √((|p| + K) * C)⟩
    filter_upwards [h, ht, t0.eventually_le_const one_pos] with x ⟨a, b, c, d⟩ e g
    have h3 : |deriv f x| ≤ (|p| + K) * C * (|x - z| ^ (-((1 - p) / 2))) ^ 2 := by
      have h4 : (|x - z| ^ (-((1 - p) / 2))) ^ 2 * |x - z| = |x - z| ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul e.le, ← Real.rpow_add_one e.ne']
        congr 1
        push_cast
        ring
      refine le_of_mul_le_mul_left ?_ e
      rw [c]
      have h5 : |p + |x - z| * k x| ≤ |p| + K := by
        refine (abs_add_le _ _).trans (by
          rw [abs_mul, abs_abs]
          nlinarith [abs_nonneg (k x)])
      calc |p + |x - z| * k x| * f x ≤ (|p| + K) * (C * |x - z| ^ p) := by gcongr
        _ = _ := by rw [← h4]; ring
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq
      (Real.rpow_nonneg (abs_nonneg (x - z)) (-((1 - p) / 2))), ← Real.sqrt_mul' _ (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h3
  refine ⟨?_, hg⟩
  by_cases hp1 : |p| = 1
  · obtain rfl : p = 1 := by
      rcases (abs_eq zero_le_one).1 hp1 with h1 | h1
      exacts [h1, by linarith]
    refine ⟨⟨_, (continuous_coe_real_ereal.tendsto _).comp lim⟩, ⟨(0 : ℝ),
      (continuous_coe_real_ereal.tendsto _).comp ?_⟩, Or.inl hg⟩
    have h3 : Tendsto (fun x => K * |(|x - z|) * Real.log (|x - z|)|) l (𝓝 0) := by
      have h4 := ((Real.continuous_mul_log.tendsto 0).comp t0).abs.const_mul K
      simpa [Function.comp_def] using h4
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [h, ord, k0.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)]
      with x ⟨a, b, c, d⟩ e g
    rw [e, abs_of_pos (by linarith : 0 < 1 + |x - z| * k x), Real.norm_eq_abs,
      show (1 + |x - z| * k x - 1) = |x - z| * k x by ring, abs_mul, abs_mul, abs_mul, abs_abs,
      abs_abs]
    calc |x - z| * |k x| * |Real.log (|x - z|)| ≤ |x - z| * K * |Real.log (|x - z|)| := by gcongr
      _ = _ := by ring
  · exact .of_order hE hp1 lim hg

/-! ## Rational logarithmic derivatives -/

/-- Let `f' = f h` on an open set, with `h = N / d` and `h² + h' = Q / d²` for polynomials `N` and
`Q`. Then `f` is bent at each point that is not a root of `N` or `Q`. -/
theorem bent_of_log {g h h₁ d : ℝ → ℝ} {N Q : ℝ[X]} {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hf : EqOn f g U) (h0 : ∀ y ∈ U, 0 < g y) (hg : ∀ y ∈ U, HasDerivAt g (g y * h y) y)
    (hh : ∀ y ∈ U, HasDerivAt h (h₁ y) y) (hs : ContDiffAt ℝ 2 g x) (hd : ∀ y ∈ U, d y ≠ 0)
    (hN : ∀ y ∈ U, h y * d y = N.eval y) (hQ : ∀ y ∈ U, (h y ^ 2 + h₁ y) * d y ^ 2 = Q.eval y)
    (hN0 : N ≠ 0) (hN1 : x ∉ N.roots.toFinset) (hQ1 : x ∉ Q.roots.toFinset) : Bent f x := by
  have h1 := deriv_eq_of_eqOn hU hf hg
  have h2 := deriv_eq_of_eqOn hU h1 (g₁ := fun y => g y * (h y ^ 2 + h₁ y)) fun y hy =>
    ((hg y hy).mul (hh y hy)).congr_deriv (by ring)
  have near : f =ᶠ[𝓝 x] g := hf.eventuallyEq_of_mem (hU.mem_nhds hx)
  refine ⟨by rw [hf hx]; exact h0 x hx, hs.congr_of_eventuallyEq near, ?_, ?_⟩
  · rw [h1 hx]
    refine mul_ne_zero (h0 x hx).ne' fun h3 => hN1 ?_
    rw [Multiset.mem_toFinset, mem_roots hN0, IsRoot, ← hN x hx, h3, zero_mul]
  · by_cases hQ0 : Q = 0
    · refine Or.inr ?_
      filter_upwards [hU.mem_nhds hx] with y hy
      have h3 := hQ y hy
      rw [hQ0, eval_zero] at h3
      rw [h2 hy]
      simp only
      rw [(mul_eq_zero.1 h3).resolve_right (pow_ne_zero 2 (hd y hy)), mul_zero]
    · refine Or.inl ?_
      rw [h2 hx]
      refine mul_ne_zero (h0 x hx).ne' fun h3 => hQ1 ?_
      rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot, ← hQ x hx, h3, zero_mul]

end TameBins
