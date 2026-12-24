module

public import PhiFinite.ConstLaw
public import PhiFinite.LawFinal
import Mathlib.Tactic

/-! # The constant of the limit law

`kinkLim` is the mean sum of the kinks |κ| of the optimal chain per unit length, on a long interval
with a fine mesh and a small penalty e. The limits are taken in the order length, mesh, penalty.
`lawC_eq`: the constant of the limit law is 2γ₂/(√2-1) times `kinkLim`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- b is the limit of the mean sum of the kinks per unit length: first the length δM is large, then
the mesh δ is small, then the penalty e is small. All mesh points are allowed as knots. It is not
said that the inner limits exist for a fixed e. -/
def KinkDensity (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ M : ℕ in atTop, Even M →
    |beta δ e ∅ M - b| ≤ ε

/-- **β**, the limit of the mean sum of the kinks per unit length. See `kinkLim_spec`. -/
def kinkLim : ℝ := Classical.epsilon KinkDensity

theorem small_ev {a : ℝ} (ha : 0 < a) : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ a :=
  Ioc_mem_nhdsGT ha

theorem KinkDensity.unique {b b' : ℝ} (h : KinkDensity b) (h' : KinkDensity b') : b = b' := by
  have key : ∀ ε : ℝ, 0 < ε → |b - b'| ≤ ε := fun ε hε => by
    obtain ⟨e, h1, h2⟩ := ((h (ε/2) (half_pos hε)).and (h' (ε/2) (half_pos hε))).exists
    obtain ⟨δ, h1, h2⟩ := (h1.and h2).exists
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h1.and h2)
    obtain ⟨h1, h2⟩ := hm (2*m) (by omega)
    have h1 := abs_le.1 (h1 (even_two_mul m))
    have h2 := abs_le.1 (h2 (even_two_mul m))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  by_contra hne
  have h1 : 0 < |b - b'| := abs_pos.2 (sub_ne_zero.2 hne)
  linarith [key (|b - b'|/2) (half_pos h1)]

/-- The kinks of every chain with forbidden odd points, for small e, then small δ, then large
length. b is the limit of `dgap`. -/
theorem kinks_near_gap {b : ℝ} (hb : Tendsto dgap atTop (𝓝 b)) : ∀ ε : ℝ, 0 < ε → ∃ e₀ : ℝ,
    0 < e₀ ∧ e₀ ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ L : ℝ, ∀ (M : ℕ) (S : Set ℕ), Even M → L ≤ δ*M → (∀ k ∈ S, Odd k) →
        |beta δ e S M - b / (√2 * gammaTwo)| ≤ ε := by
  intro ε hε
  have hg := gammaTwo_pos
  obtain ⟨C, hC⟩ : ∃ C, C = √2 * gammaTwo := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hC' : 2 * √(1/2) * gammaTwo = C := by
    rw [hC, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have : √(2:ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp; linarith
  obtain ⟨e₀, he₀, he₀1, H⟩ := local_law_small window_sums ends_small_all (C*ε/4) (by positivity)
  refine ⟨e₀, he₀, he₀1, fun e he hee => ?_⟩
  obtain ⟨δ₁, N, hδ₁, hN, hN2, H⟩ := H e he hee
  obtain ⟨δ₂, hδ₂, K⟩ := kinks_agree e (ε/2) he (hee.trans he₀1) (by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hb) (C*ε/4) (by positivity))
  refine ⟨min (min δ₁ δ₂) (1/(2*(|R|+1))), by positivity, fun δ hδ hδ' => ?_⟩
  have d1 := (hδ'.trans (min_le_left _ _)).trans (min_le_left _ _)
  have d2 := (hδ'.trans (min_le_left _ _)).trans (min_le_right _ _)
  have d3 := hδ'.trans (min_le_right _ _)
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  -- the mesh δ/N with N M cells
  obtain ⟨d, hd⟩ : ∃ d, d = δ/N := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ by positivity
  have hdδ : d ≤ δ := hd ▸ div_le_self hδ.le hNr
  have hdN : δ = N*d := by rw [hd]; field_simp
  have hdR : R ≤ 1/(2*d) := by
    have h1 : d ≤ 1/(2*(|R|+1)) := hdδ.trans d3
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    nlinarith [le_abs_self R]
  have hg := hR _ hdR
  rw [Real.dist_eq] at hg
  obtain ⟨m₀, hm⟩ := eventually_atTop.1 (H d hd0 (hdδ.trans d1))
  obtain ⟨L, K⟩ := K δ d 1 N hδ d2 hd0 (hdδ.trans d2) one_pos hN (by
    rw [Nat.cast_one, mul_one, hdN, mul_comm])
  refine ⟨max L (δ*m₀), fun M S hM hL hS => ?_⟩
  have hMm : m₀ ≤ M := by
    have h1 := le_of_mul_le_mul_left ((le_max_right _ _).trans hL) hδ
    exact_mod_cast h1
  have key (T : Finset ℕ) : |beta δ e S M - beta d e (odds N T) (N*M)| ≤ ε/2 :=
    K M (N*M) S (odds N T) hM (hN2.mul_right _) (by push_cast; rw [hdN]; ring)
      ((le_max_left _ _).trans hL) hS fun k hk => hk.1
  have h1 := hm M hMm
  rw [hC'] at h1
  set I := ∫ θ in (0:ℝ)..1, winMean M θ fun T => beta d e (odds N T) (N*M)
  -- the mean over θ
  have h2 : |beta δ e S M - I| ≤ ε/2 := by
    have := winMean_integral (m := M) (m' := M) (F := fun _ => beta δ e S M)
      (F' := fun T => beta d e (odds N T) (N*M)) fun _ T' => key T'
    simpa only [winMean_const, intervalIntegral.integral_const, sub_zero, one_smul] using this
  have h3 : |C*I - b| ≤ C*ε/2 := by
    rw [abs_le] at h1 ⊢
    have := abs_lt.1 hg
    constructor <;> linarith [h1.1, h1.2, this.1, this.2]
  have h4 : |I - b/C| ≤ ε/2 := by
    have : I - b/C = (C*I - b)/C := by field_simp
    rw [this, abs_div, abs_of_pos hC0, div_le_iff₀ hC0]
    linarith
  rw [← hC]
  rw [abs_le] at h2 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]

/-- The limit of `dgap` gives the density of the kinks. -/
theorem density_of_gap {b : ℝ} (hb : Tendsto dgap atTop (𝓝 b)) :
    KinkDensity (b / (√2 * gammaTwo)) := by
  intro ε hε
  obtain ⟨e₀, he₀, -, H⟩ := kinks_near_gap hb ε hε
  filter_upwards [small_ev he₀] with e he
  obtain ⟨δ₀, hδ₀, H⟩ := H e he.1 he.2
  filter_upwards [small_ev hδ₀] with δ hδ
  obtain ⟨L, H⟩ := H δ hδ.1 hδ.2
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hδ.1).eventually_ge_atTop L]
    with M hM hM2
  exact H M ∅ hM2 hM fun k hk => absurd hk (Set.notMem_empty k)

/-- **The limit exists.** -/
theorem kinkLim_spec : KinkDensity kinkLim := by
  obtain ⟨b, hb⟩ := dgap_limit local_law kinks_agree
  exact Classical.epsilon_spec ⟨_, density_of_gap hb⟩

theorem kinkLim_unique {b : ℝ} (h : KinkDensity b) : b = kinkLim := h.unique kinkLim_spec

/-- **The constant of the limit law** is 2γβ with γ = γ₂/(√2-1) and β = `kinkLim`. -/
theorem lawC_eq : lawC = 2 / (√2 - 1) * gammaTwo * kinkLim := by
  obtain ⟨b, hb⟩ := dgap_limit local_law kinks_agree
  have h1 : lawC = b / (1 - 1/√2) := Tendsto.limUnder_eq (law_of_gap hb)
  rw [h1, ← kinkLim_unique (density_of_gap hb)]
  have hg := gammaTwo_pos.ne'
  have h2 : (1:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : √(2:ℝ) - 1 ≠ 0 := by linarith
  have h4 : √(2:ℝ) ≠ 0 := by linarith
  have h5 : √(2:ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h6 : 1 - 1/√(2:ℝ) = (√2 - 1)/√2 := by field_simp
  rw [h6]
  field_simp
  linear_combination b * h5

/-- **The limit is positive**, since the constant is. -/
theorem kinkLim_pos : 0 < kinkLim := by
  have h := lawC_pos
  have h2 : (1:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : 0 < 2 / (√(2:ℝ) - 1) * gammaTwo :=
    mul_pos (div_pos two_pos (by linarith)) gammaTwo_pos
  rw [lawC_eq] at h
  exact pos_of_mul_pos_right h h3.le

/-- The limit for all sets S of forbidden odd points at once, with the constants in their order. -/
theorem kinkLim_near : ∀ ε : ℝ, 0 < ε → ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ L : ℝ, ∀ (M : ℕ) (S : Set ℕ), Even M →
      L ≤ δ*M → (∀ k ∈ S, Odd k) → |beta δ e S M - kinkLim| ≤ ε := by
  obtain ⟨b, hb⟩ := dgap_limit local_law kinks_agree
  rw [← kinkLim_unique (density_of_gap hb)]
  exact kinks_near_gap hb

end OracleCount.PhiFinite
