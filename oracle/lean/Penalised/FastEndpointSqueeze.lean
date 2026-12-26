module
public import Penalised.FastRawLaw
import Mathlib.Tactic

/-! The spacing cancels from the short-start intensity. We keep a
separate additive error of order o(1/L) for arbitrarily large offsets. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.EndpointSqueeze
open Real Set Filter Topology MeasureTheory EventCoeff ScanBlocks

def intensity (v : ℝ → ℝ) (p q : ℝ) := ∫ t in p..q, v t / (3*√(2*π))

def minor (v r : ℝ → ℝ) (ε t : ℝ) := max 0 (v t * kappa (r t) - ε)
def major (v r : ℝ → ℝ) (ε t : ℝ) := v t * kappa (r t) + ε

variable {p q ε δ a D : ℝ} {r v : ℝ → ℝ}

theorem continuous (hv : ContinuousOn v (Icc p q)) (hr : ContinuousOn r (Icc p q))
    (ε : ℝ) :
    ContinuousOn (minor v r ε) (Icc p q) ∧ ContinuousOn (major v r ε) (Icc p q) := by
  have hc : ContinuousOn (fun t => v t * kappa (r t)) (Icc p q) := hv.mul (hr.div_const _)
  exact ⟨continuousOn_const.sup (hc.sub continuousOn_const),hc.add continuousOn_const⟩

theorem cancel (hpq : p ≤ q) (hv : ContinuousOn v (Icc p q))
    (hr : ContinuousOn r (Icc p q)) (hp : ∀ t ∈ Icc p q, 0 < r t) (ε : ℝ) :
    let A := intensity v p q
    let J := ∫ t in p..q, 1 / r t
    A - ε*J ≤ (∫ t in p..q, minor v r ε t / r t) ∧
    (∫ t in p..q, major v r ε t / r t) = A + ε*J := by
  let f := fun t => v t / (3*√(2*π))
  let g := fun t => ε * (1 / r t)
  have hf : ContinuousOn f (Icc p q) := hv.div_const _
  have hg : ContinuousOn g (Icc p q) :=
    continuousOn_const.mul (continuousOn_const.div hr (fun t ht => (hp t ht).ne'))
  have hl : ContinuousOn (fun t => minor v r ε t / r t) (Icc p q) :=
    (continuous hv hr ε).1.div hr (fun t ht => (hp t ht).ne')
  have hi {u : ℝ → ℝ} (h : ContinuousOn u (Icc p q)) : IntervalIntegrable u volume p q :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hpq])
  have he : (∫ t in p..q, g t) = ε * ∫ t in p..q, 1 / r t :=
    intervalIntegral.integral_const_mul ε _
  have hk (t : ℝ) (ht : t ∈ Icc p q) : v t * kappa (r t) / r t = f t := by
    have := hp t ht
    unfold kappa f
    field_simp
  change (∫ t in p..q, f t) - ε*(∫ t in p..q, 1 / r t) ≤ _ ∧
    _ = (∫ t in p..q, f t) + ε*(∫ t in p..q, 1 / r t)
  rw [← he,← intervalIntegral.integral_sub (hi hf) (hi hg),
    ← intervalIntegral.integral_add (hi hf) (hi hg)]
  constructor
  · refine intervalIntegral.integral_mono_on hpq (hi (hf.sub hg)) (hi hl) ?_
    intro t ht
    dsimp only [minor]
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (hp t ht).le)
    rw [sub_div,hk t ht]
    unfold g
    simp only [div_eq_mul_inv,one_mul,le_refl]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hpq]
  intro t ht
  dsimp only [major]
  rw [add_div,hk t ht]
  unfold g
  simp only [div_eq_mul_inv,one_mul]

theorem pad (hδ : 0 < δ) (a D : ℝ) :
    ∃ ε ∈ Ioc (0:ℝ) 1, a-δ < exp (-ε/2)*(a-ε*D) ∧ exp (ε/2)*(a+ε*D) < a+δ := by
  have hl : Tendsto (fun t : ℝ => exp (-t/2)*(a-t*D)) (𝓝[>] 0) (𝓝 a) := by
    have h : ContinuousWithinAt (fun t : ℝ => exp (-t/2)*(a-t*D)) (Ioi 0) 0 := by fun_prop
    simpa using h.tendsto
  have hu : Tendsto (fun t : ℝ => exp (t/2)*(a+t*D)) (𝓝[>] 0) (𝓝 a) := by
    have h : ContinuousWithinAt (fun t : ℝ => exp (t/2)*(a+t*D)) (Ioi 0) 0 := by fun_prop
    simpa using h.tendsto
  exact ((Ioc_mem_nhdsGT zero_lt_one : Ioc (0:ℝ) 1 ∈ 𝓝[>] 0) |> fun h =>
    (Filter.eventually_mem_set.mpr h).and ((hl.eventually (lt_mem_nhds
      (sub_lt_self a hδ))).and (hu.eventually (gt_mem_nhds (lt_add_of_pos_right a hδ))))).exists

theorem bound {L h ρ a X l u m n e f : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hp : 0 < ρ)
    (hl : a-δ < l*(h*m)) (hu : u*(h*n) < a+δ)
    (he : h*L*e < δ) (hf : h*L*f < δ)
    (hi : ρ*l*m ≤ X + e) (hj : X ≤ ρ*u*n + f) :
    |h*X-ρ*a| < δ*(ρ+1/L) := by
  have he' : h*e < δ/L := (lt_div_iff₀ hL).mpr (by linarith only [he])
  have hf' : h*f < δ/L := (lt_div_iff₀ hL).mpr (by linarith only [hf])
  rw [abs_lt,mul_add δ,← mul_div_assoc,mul_one]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hi hh.le,mul_lt_mul_of_pos_left hl hp,he']
  linarith only [mul_le_mul_of_nonneg_left hj hh.le,mul_lt_mul_of_pos_left hu hp,hf']

/-- The right normalization includes both the rare count scale and
the pricing precision, so no lower bound on the rare count is needed. -/
theorem squeeze {h L ρ X : ℕ → ℝ}
    (hh : ∀ᶠ i in atTop, 0 < h i) (hL : Tendsto L atTop atTop) (hp : ∀ i, 0 < ρ i)
    (hs : ∀ ε ∈ Ioc (0:ℝ) 1, ∃ l u m n e f : ℕ → ℝ, ∃ A B : ℝ,
      a-ε*D ≤ A ∧ B ≤ a+ε*D ∧
      Tendsto l atTop (𝓝 (exp (-ε/2))) ∧ Tendsto u atTop (𝓝 (exp (ε/2))) ∧
      Tendsto (fun i => h i*m i) atTop (𝓝 A) ∧ Tendsto (fun i => h i*n i) atTop (𝓝 B) ∧
      Tendsto (fun i => h i*L i*e i) atTop (𝓝 0) ∧
      Tendsto (fun i => h i*L i*f i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ρ i*l i*m i ≤ X i+e i ∧ X i ≤ ρ i*u i*n i+f i) :
    Tendsto (fun i => (h i*X i-ρ i*a)/(ρ i+1/L i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨ε,hε,hl,hu⟩ := pad hδ a D
  obtain ⟨l,u,m,n,e,f,A,B,hA,hB,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hs ε hε
  have hl' := hl.trans_le (mul_le_mul_of_nonneg_left hA (exp_pos _).le)
  have hu' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hB (exp_pos (ε/2)).le) hu
  filter_upwards [hh,hL.eventually (eventually_gt_atTop 0),
    (h₁.mul h₃).eventually (lt_mem_nhds hl'),(h₂.mul h₄).eventually (gt_mem_nhds hu'),
    h₅.eventually (gt_mem_nhds hδ),h₆.eventually (gt_mem_nhds hδ),h₇]
      with i hi hi' hl₁ hu₁ he hf h₈
  have hpos := hp i
  have hd : 0 < ρ i + 1/L i := by positivity
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hd,div_lt_iff₀ hd]
  exact bound hi' hi hpos hl₁ hu₁ he hf h₈.1 h₈.2

end OracleCount.Penalised.Extreme.Fast.EndpointSqueeze
