import Greedy.Charges

/-!
# Sufficient conditions for recovery of oracle risk by recombination

The random sites, the optimal grid chain and the pool may be dependent.
The inputs are in scaled units. See Greedy.Charges for the exact moment
bounds and the path condition. The hypotheses still have to be verified
for the statistical model of the greedy trees.
-/

open MeasureTheory Filter GreedyRounding GreedyLimits
open scoped Topology
noncomputable section
namespace GreedyRisk

private theorem choose_small {δ : ℝ} (hd : 0 < δ) (K : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ K*t < δ := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h' : Tendsto (fun t : ℝ => K*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.const_mul K
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,h1,h2,h3⟩ :=
    (h0.and ((h.eventually_lt_const zero_lt_one).and
      (h'.eventually_lt_const hd))).exists
  exact ⟨t,h1,h2,h3⟩

/-- First choose the relative error, then the separation of the net. -/
theorem choose_params {c Δ ε : ℝ} (hc : 0 ≤ c) (hd : 0 < Δ) (he : 0 < ε)
    (A : ℝ) :
    ∃ p : Params, p.c = c ∧ p.Δ = Δ ∧ p.r < 1 ∧ factor p < 1 + ε ∧
      coeff p * (A * p.r) < ε/8 := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hf : Tendsto (fun x : ℝ => (1+x)^3/(1-x)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Pi.div_def] using (((hi.const_add 1).pow 3).div (hi.const_sub 1) (by norm_num))
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨η,hη,h1,h2⟩ := (h0.and
    ((hi.eventually_lt_const zero_lt_one).and
      (hf.eventually_lt_const (show (1:ℝ) < 1+ε by linarith)))).exists
  have hη' : 0 < η := hη
  let K := 2 * (1+η) / (η*((1-η)*Δ))
  obtain ⟨r,hr,hr1,hr2⟩ := choose_small
    (show 0 < min (η*Δ) (ε/8) by positivity) (max 4 (K*A))
  have h4 : 4*r < η*Δ :=
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans_lt hr2).trans_le (min_le_left _ _)
  refine ⟨⟨c,Δ,η,r,hc,hd,hη',h1,hr,h4⟩,rfl,rfl,hr1,h2,?_⟩
  change K * (A*r) < ε/8
  rw [← mul_assoc]
  exact ((mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le).trans_lt hr2).trans_le
    (min_le_right _ _)

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)}
    {result : ∀ n, Ω n → ℝ} {bench : ∀ n, ℕ → Ω n → ℝ}

/-- Inputs to the comparison. For each fixed grid density, the
small-window bound A is independent of the rounding parameters. The
second moment bound M may depend on both parameters. -/
def SiteConditions (μ : ∀ n, Measure (Ω n))
    (result : ∀ n, Ω n → ℝ) (bench : ∀ n, ℕ → Ω n → ℝ) : Prop :=
  ∀ k : ℕ, ∃ c Δ A : ℝ, 0 ≤ c ∧ 0 < Δ ∧
    ∀ p : Params, p.c = c → p.Δ = Δ → p.r < 1 →
    ∃ (M : ℝ) (xs : ∀ n, Ω n → List Site),
      (∀ᶠ n in atTop, Moments (μ n) n p (xs n) A M ∧
        ∀ᵐ x ∂μ n, result n x ≤ factor p * bench n (cells n k) x +
          2 * total n (xs n x) (charge p)) ∧
      Tendsto (fun n => ∫ x, total n (xs n x) (far p) ∂μ n) atTop (𝓝 0)

/-- The loss of the best subsequence in the pool can be compared with
every fixed-density grid in expectation, with arbitrarily small slack. -/
theorem comparison
    (hr : ∀ᶠ n in atTop, Integrable (result n) (μ n))
    (hb : ∀ᶠ n in atTop, ∀ G : ℕ, 0 < G → Integrable (bench n G) (μ n) ∧
      0 ≤ ∫ x, bench n G x ∂μ n)
    (h : SiteConditions μ result bench) :
    Compares (fun n => ∫ x, result n x ∂μ n) (fun n G => ∫ x, bench n G x ∂μ n) := by
  intro k ε he
  obtain ⟨c,Δ,A,hc,hd,hw⟩ := h k
  obtain ⟨p,hpc,hpd,hpr,hfac,herr⟩ := choose_params hc hd he A
  obtain ⟨M,xs,hx,hfar⟩ := hw p hpc hpd hpr
  have he8 : 0 < ε/8 := by positivity
  obtain ⟨u,hu,_,huM⟩ := choose_small he8 M
  have hu' := hfar.const_mul u⁻¹
  rw [mul_zero] at hu'
  filter_upwards [hr,hb,hx,hu'.eventually_lt_const he8,eventually_gt_atTop 0]
    with n h1 h2 h3 h4 hn
  obtain ⟨hi,hp⟩ := h2 (cells n k) (cells_pos hn k)
  refine (compare_mean hn hu h3.1 h1 hi h3.2).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right hfac.le hp) (by linarith only [herr, huM, h4, he])
