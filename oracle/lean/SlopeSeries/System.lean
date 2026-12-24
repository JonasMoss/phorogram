module

public import SlopeBudget.Strings

/-! # Orthonormal series that contain the cosines

`System ψ d C`: ψ₀ = 1, ψ₁, ψ₂, ... are orthonormal on [0,1] and continuously differentiable, the
first m + d + 1 of them span the cosines of frequency at most m, and ∫ g'² ≤ C m² ∫ g² for every
combination g of the first m. `tail_small`, `slope_lim`: the series of a density in H¹[0,1]
has a squared error o(m⁻²), and its slope tends to f'. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeSeries
open GeneralPilot SharpRisk FrequencyRule SlopeRule
variable {f : ℝ → ℝ} {ψ : ℕ → ℝ → ℝ} {d n m L a : ℕ} {C : ℝ}

/-- The slope of Σ_{1 ≤ k ≤ m} b_k ψ_k. -/
def slopeOf (ψ : ℕ → ℝ → ℝ) (m : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 m, b k * deriv (ψ k) x

/-- An orthonormal system on [0,1] that contains the cosines and satisfies a Bernstein inequality. -/
structure System (ψ : ℕ → ℝ → ℝ) (d : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  zero : ψ 0 = fun _ => 1
  smooth : ∀ k, ContDiff ℝ 1 (ψ k)
  ortho : ∀ j k, ∫ x in (0:ℝ)..1, ψ j x * ψ k x = if j = k then 1 else 0
  bernstein : ∀ᶠ m : ℕ in atTop, ∀ b : ℕ → ℝ,
    ∫ x in (0:ℝ)..1, slopeOf ψ m b x ^ 2 ≤ C * m ^ 2 * ∑ k ∈ Finset.Icc 1 m, b k ^ 2
  cosines : ∀ m k, k ≤ m → ∃ t : ℕ → ℝ, ∀ x, cosB k x = ∑ j ∈ Finset.range (m+d+1), t j * ψ j x

/-- The coefficient of f. -/
def sc (ψ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ := ∫ x in (0:ℝ)..1, f x * ψ k x

namespace System
variable (hψ : System ψ d C)
include hψ

theorem cont (k : ℕ) : Continuous (ψ k) := (hψ.smooth k).continuous

theorem dcont (k : ℕ) : Continuous (deriv (ψ k)) := (hψ.smooth k).continuous_deriv le_rfl

theorem slope_cont (m : ℕ) (b : ℕ → ℝ) : Continuous (slopeOf ψ m b) := by
  unfold slopeOf
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (hψ.dcont k)

theorem slope_memLp (m : ℕ) (b : ℕ → ℝ) : MemLp (slopeOf ψ m b) 2 unitVol :=
  FrequencyRule.cont_memLp (hψ.slope_cont m b)

theorem deriv_zero (x : ℝ) : deriv (ψ 0) x = 0 := by rw [hψ.zero]; simp

/-- The energy that a combination t of the first a + 1 functions misses. -/
theorem best (hf : MemLp f 2 unitVol) (haL : a ≤ L) (t : ℕ → ℝ) :
    ∑ k ∈ Finset.range (a+1), (sc ψ f k - t k) ^ 2 + ∑ k ∈ Finset.Ioc a L, sc ψ f k ^ 2 ≤
      sqDist f (fun x => ∑ k ∈ Finset.range (a+1), t k * ψ k x) := by
  have h1 := ortho_energy (fun k (_ : k ∈ Finset.range (a+1)) => hψ.cont k)
    (fun j _ k _ => hψ.ortho j k) hf t
  have h2 := ortho_bessel (fun k (_ : k ∈ Finset.range (L+1)) => hψ.cont k)
    (fun j _ k _ => hψ.ortho j k) hf
  have hu : Finset.range (L+1) = Finset.range (a+1) ∪ Finset.Ioc a L := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
  have hd : Disjoint (Finset.range (a+1)) (Finset.Ioc a L) := Finset.disjoint_left.mpr fun k h1 h2 => by
    simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
  rw [hu, Finset.sum_union hd] at h2
  change ∑ k ∈ _, sc ψ f k ^ 2 + ∑ k ∈ _, sc ψ f k ^ 2 ≤ _ at h2
  rw [h1]
  change _ ≤ _ - 2 * ∑ k ∈ _, t k * sc ψ f k + _
  have h3 : ∑ k ∈ Finset.range (a+1), (sc ψ f k - t k) ^ 2 = ∑ k ∈ Finset.range (a+1), sc ψ f k ^ 2 -
      2 * ∑ k ∈ Finset.range (a+1), t k * sc ψ f k + ∑ k ∈ Finset.range (a+1), t k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- The partial sums of the cosine series are combinations of the system. -/
theorem low (hf : MemLp f 2 unitVol) (m : ℕ) : ∃ t : ℕ → ℝ,
    lowPart m f = (fun x => ∑ k ∈ Finset.range (m+d+1), t k * ψ k x) ∧
    lowSlope m f = slopeOf ψ (m+d) t := by
  choose! T hT using fun k (hk : k ≤ m) => hψ.cosines m k hk
  let t (j : ℕ) := ∑ k ∈ Finset.range (m+1), coef f k * T k j
  have e : lowPart m f = fun x => ∑ k ∈ Finset.range (m+d+1), t k * ψ k x := by
    rw [lowPart_eq hf]
    funext x
    simp only [t, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hT k (by have := Finset.mem_range.mp hk; omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨t, e, funext fun x => ?_⟩
  have h1 := lowPart_deriv hf m x
  rw [e] at h1
  have h2 := HasDerivAt.fun_sum (u := Finset.range (m+d+1)) (A := fun k x => t k * ψ k x)
    (A' := fun k => t k * deriv (ψ k) x) (x := x)
    fun k _ => (((hψ.smooth k).differentiable one_ne_zero x).hasDerivAt).const_mul _
  rw [h1.unique h2, Finset.sum_range_succ', hψ.deriv_zero, mul_zero, add_zero, slopeOf,
    Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => t k * deriv (ψ k) x) 0 (m+d) 1]
  rfl

omit hψ in
/-- (m+d)² times the squared error of the cosine series. -/
theorem cos_small (h : H1Density f) :
    Tendsto (fun m : ℕ => ((m+d : ℕ):ℝ)^2 * sqDist f (lowPart m f)) atTop (𝓝 0) := by
  have h1 := (bias_small h).const_mul (((d:ℝ)+1)^2)
  rw [mul_zero] at h1
  refine squeeze_zero' (.of_forall fun m => mul_nonneg (sq_nonneg _) (sqDist_nonneg _ _)) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h2 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h3 : ((m+d : ℕ):ℝ) ≤ (d+1) * m := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  calc _ ≤ ((d+1) * (m:ℝ)) ^ 2 * sqDist f (lowPart m f) := by
        gcongr; exact sqDist_nonneg _ _
    _ = _ := by rw [sqDist_comm]; ring

/-- The squared error of the series is o(m⁻²). -/
theorem tail_small (h : H1Density f) : ∃ r : ℕ → ℝ, (∀ a, 0 ≤ r a) ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ᶠ a : ℕ in atTop, ∀ L, a ≤ L → ∑ k ∈ Finset.Ioc a L, sc ψ f k ^ 2 ≤ r a / (a:ℝ)^2 := by
  have hf := h1_memLp h
  refine ⟨fun a => (a:ℝ)^2 * sqDist f (lowPart (a-d) f),
    fun a => mul_nonneg (sq_nonneg _) (sqDist_nonneg _ _), ?_, ?_⟩
  · refine (tendsto_add_atTop_iff_nat d).mp ((cos_small (d := d) h).congr fun m => ?_)
    rw [Nat.add_sub_cancel]
  · filter_upwards [eventually_ge_atTop (d+1)] with a ha L hL
    obtain ⟨t, h1, -⟩ := hψ.low hf (a-d)
    rw [Nat.sub_add_cancel (by omega)] at h1
    have h2 := hψ.best hf hL t
    rw [← h1] at h2
    have h3 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    rw [mul_div_cancel_left₀ _ (by positivity)]
    exact le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h2

omit hψ in
theorem slope_dist (m : ℕ) (b c : ℕ → ℝ) : sqDist (slopeOf ψ m b) (slopeOf ψ m c) =
    ∫ x in (0:ℝ)..1, slopeOf ψ m (fun k => b k - c k) x ^ 2 := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [slopeOf, ← Finset.sum_sub_distrib, sub_mul]

/-- **The slope of the series tends to f'.** -/
theorem slope_lim (h : H1Density f) :
    Tendsto (fun b => sqDist (slopeOf ψ b (sc ψ f)) (deriv f)) atTop (𝓝 0) := by
  have hf := h1_memLp h
  refine (tendsto_add_atTop_iff_nat d).mp ?_
  have h1 := ((cos_small (d := d) h).const_mul (2 * C)).add ((lowSlope_tendsto h).const_mul 2)
  simp only [mul_zero, add_zero] at h1
  refine squeeze_zero' (.of_forall fun m => sqDist_nonneg _ _) ?_ h1
  filter_upwards [(tendsto_add_atTop_nat d).eventually hψ.bernstein] with m hm
  obtain ⟨t, e1, e2⟩ := hψ.low hf m
  have k1 := sqDist_tri (hψ.slope_memLp (m+d) (sc ψ f)) (hψ.slope_memLp (m+d) t) (deriv_memLp h)
  have k2 := hm fun k => sc ψ f k - t k
  have k3 := hψ.best hf (le_refl (m+d)) t
  rw [← e1, Finset.Ioc_self, Finset.sum_empty, add_zero] at k3
  have k4 : ∑ k ∈ Finset.Icc 1 (m+d), (sc ψ f k - t k) ^ 2 ≤
      ∑ k ∈ Finset.range (m+d+1), (sc ψ f k - t k) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
    have := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  have hC := hψ.nonneg
  rw [slope_dist, ← e2] at k1
  have k5 : C * ((m+d : ℕ):ℝ)^2 * ∑ k ∈ Finset.Icc 1 (m+d), (sc ψ f k - t k) ^ 2 ≤
      C * ((m+d : ℕ):ℝ)^2 * sqDist f (lowPart m f) := by gcongr; exact k4.trans k3
  linarith

end System
end OracleCount.SlopeSeries
