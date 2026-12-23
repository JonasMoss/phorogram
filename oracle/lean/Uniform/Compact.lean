module

public import Uniform.Sharp

/-! # Compact sets of densities

A set of densities that is compact in H¹[0,1] and does not contain the uniform density satisfies the
conditions of `uniform_sharp`. So one rule is uniformly as good as the oracle on every such set, and
along every sequence of densities that converges in H¹[0,1] to a density that is not uniform. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Uniform
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {S : Set (ℝ → ℝ)} {s : ∀ n : ℕ, (Fin n → ℝ) → Fin (top n + 1)}
  {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}

/-- The squared distance in H¹[0,1]: ∫(f-g)² + ∫(f'-g')². Meant for f and g in H¹[0,1]. For other
functions an integral can be a junk 0. -/
def h1Dist (f g : ℝ → ℝ) : ℝ := sqDist f g + sqDist (deriv f) (deriv g)

/-- S is compact in H¹[0,1]: every sequence in S has a subsequence that converges in H¹[0,1] to a
member of S. -/
def CompactH1 (S : Set (ℝ → ℝ)) : Prop :=
  ∀ u : ℕ → ℝ → ℝ, (∀ k, u k ∈ S) → ∃ g ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun k => h1Dist (u (φ k)) g) atTop (𝓝 0)

/-! ### Three continuous quantities -/

theorem slope_diff_int (hf : H1Density f) (hg : H1Density g) :
    IntervalIntegrable (fun x => (deriv f x - deriv g x)^2) volume 0 1 :=
  sub_sq_integrable hf.ac.intervalIntegrable_deriv hf.sq hg.ac.intervalIntegrable_deriv hg.sq

theorem slope_dist_le (f g : ℝ → ℝ) : sqDist (deriv f) (deriv g) ≤ h1Dist f g :=
  le_add_of_nonneg_left (sqDist_nonneg _ _)

/-- The energy is bounded near a density. -/
theorem energy_le (hf : H1Density f) (hg : H1Density g) : (∫ x in (0:ℝ)..1, deriv f x^2) ≤
    2 * (∫ x in (0:ℝ)..1, deriv g x^2) + 2 * h1Dist f g := by
  have hi := slope_diff_int hf hg
  have h1 := intervalIntegral.integral_mono_on zero_le_one hf.sq
    ((hg.sq.const_mul 2).add (hi.const_mul 2)) fun x _ => by
      nlinarith [sq_nonneg (deriv f x - 2 * deriv g x)]
  rw [intervalIntegral.integral_add (hg.sq.const_mul 2) (hi.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  have := slope_dist_le f g
  unfold sqDist at this
  linarith

/-- The values are continuous. -/
theorem value_le (hf : H1Density f) (hg : H1Density g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (f x - g x)^2 ≤ 2 * h1Dist f g := by
  have hi := slope_diff_int hf hg
  have hcf : ContinuousOn f (Icc 0 1) := by
    have := hf.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  have hcg : ContinuousOn g (Icc 0 1) := by
    have := hg.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  have hd : IntervalIntegrable (fun y => (f y - g y)^2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]; exact (hcf.sub hcg).pow 2
  have key {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      ((f b - g b) - (f a - g a))^2 ≤ sqDist (deriv f) (deriv g) := by
    rcases hab.eq_or_lt with rfl | h
    · simpa using sqDist_nonneg _ _
    have hsub : uIcc a b ⊆ uIcc (0:ℝ) 1 := by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb
    have h1 := integral_cauchy h ((hf.ac.mono hsub).intervalIntegrable_deriv.sub
      (hg.ac.mono hsub).intervalIntegrable_deriv) (hi.mono_set hsub)
    rw [intervalIntegral.integral_sub (hf.ac.mono hsub).intervalIntegrable_deriv
      (hg.ac.mono hsub).intervalIntegrable_deriv, (hf.ac.mono hsub).integral_deriv_eq_sub,
      (hg.ac.mono hsub).integral_deriv_eq_sub] at h1
    have h2 := intervalIntegral.integral_mono_interval ha hab hb
      (Eventually.of_forall fun x => sq_nonneg (deriv f x - deriv g x)) hi
    have h3 : 0 ≤ ∫ x in a..b, (deriv f x - deriv g x)^2 :=
      intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _
    calc _ = (f b - f a - (g b - g a))^2 := by ring
      _ ≤ (b-a) * ∫ x in a..b, (deriv f x - deriv g x)^2 := h1
      _ ≤ 1 * ∫ x in a..b, (deriv f x - deriv g x)^2 :=
          mul_le_mul_of_nonneg_right (by linarith) h3
      _ ≤ _ := by rw [one_mul]; exact h2
  have h1 := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := (f x - g x)^2))
    ((hd.const_mul 2).add (intervalIntegrable_const (c := 2 * sqDist (deriv f) (deriv g))))
    fun y hy => by
      have h2 : ((f x - g x) - (f y - g y))^2 ≤ sqDist (deriv f) (deriv g) := by
        rcases le_total x y with h | h
        · rw [← neg_sq, neg_sub]; exact key hx.1 h hy.2
        · exact key hy.1 h hx.2
      nlinarith [sq_nonneg ((f x - g x) - 2 * (f y - g y))]
  rw [intervalIntegral.integral_add (hd.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul] at h1
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h1
  unfold h1Dist sqDist at *
  linarith

/-- The error of the cell means of the slope is stable, uniformly in the number of cells. -/
theorem slopeErr_le (hf : H1Density f) (hg : H1Density g) {J : ℕ} (hJ : 0 < J) :
    slopeErr J f ≤ 2 * slopeErr J g + 2 * h1Dist f g := by
  have hi := slope_diff_int hf hg
  have h1 : slopeErr J f ≤ 2 * slopeErr J g + 2 * sqDist (deriv f) (deriv g) := by
    rw [sqDist, ← sum_cells hJ hi, slopeErr, slopeErr, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi' => ?_
    have hiJ := Finset.mem_range.mp hi'
    set m := J * (∫ t in ((i:ℝ)/J)..(((i:ℝ)+1)/J), deriv g t)
    refine (cell_mean_best hiJ hf.ac.intervalIntegrable_deriv hf.sq m).trans ?_
    have hc {u : ℝ → ℝ} (hu : H1Density u) : IntervalIntegrable (fun x => (m - deriv u x)^2)
        volume ((i:ℝ)/J) (((i:ℝ)+1)/J) :=
      cell_integrable (sub_sq_integrable intervalIntegrable_const intervalIntegrable_const
        hu.ac.intervalIntegrable_deriv hu.sq) hiJ
    have h2 := intervalIntegral.integral_mono_on (cell_le J i) (hc hf)
      (((hc hg).const_mul 2).add ((cell_integrable hi hiJ).const_mul 2)) fun x _ => by
        nlinarith [sq_nonneg ((m - deriv g x) + (deriv f x - deriv g x))]
    rwa [intervalIntegral.integral_add ((hc hg).const_mul 2)
      ((cell_integrable hi hiJ).const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h2
  linarith [slope_dist_le f g]

/-- For one density the error of the cell means tends to zero. -/
theorem slopeErr_lim (h : H1Density f) :
    Tendsto (fun i : ℕ => slopeErr (2^i) f) atTop (𝓝 0) := by
  refine ((slope_tendsto h.ac h.sq).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))).congr fun i => ?_
  exact (slopeErr_eq h (by positivity)).symm

/-- A density that is not uniform has a value above one. -/
theorem exists_gt_one (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ x ∈ Icc (0:ℝ) 1, 1 < f x := by
  by_contra! h1
  obtain ⟨x, hx, hfx⟩ := hne
  have hc : ContinuousOn f (Icc 0 1) := by
    have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  have hp : 0 < ∫ y in (0:ℝ)..1, (1 - f y) :=
    intervalIntegral.integral_pos zero_lt_one (continuousOn_const.sub hc)
    (fun y hy => sub_nonneg.mpr (h1 y (Ioc_subset_Icc_self hy)))
    ⟨x, hx, sub_pos.mpr ((h1 x hx).lt_of_ne hfx)⟩
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le zero_le_one]), h.mass] at hp
  simp at hp

/-! ### Compact sets satisfy the conditions -/

theorem CompactH1.energy (hS : ∀ f ∈ S, H1Density f) (hK : CompactH1 S) :
    ∃ Γ : ℝ, ∀ f ∈ S, (∫ x in (0:ℝ)..1, deriv f x^2) ≤ Γ := by
  by_contra! h
  choose u hu hlt using fun k : ℕ => h k
  obtain ⟨g, hg, φ, hφ, hl⟩ := hK u hu
  have h1 := hl.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * (∫ x in (0:ℝ)..1, deriv g x^2) + 2)
  obtain ⟨k, hk1, hk2⟩ := (h1.and (eventually_ge_atTop m)).exists
  have h2 := energy_le (hS _ (hu (φ k))) (hS g hg)
  have h3 := hlt (φ k)
  have h4 : (m:ℝ) ≤ φ k := by exact_mod_cast hk2.trans (hφ.id_le k)
  linarith

theorem CompactH1.above (hS : ∀ f ∈ S, H1Density f) (hK : CompactH1 S)
    (hne : ∀ f ∈ S, ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ f ∈ S, ∃ x ∈ Icc (0:ℝ) 1, 1 + η ≤ f x := by
  by_contra! h
  choose u hu hlt using fun k : ℕ => h (1/((k:ℝ)+1)) (by positivity)
  obtain ⟨g, hg, φ, hφ, hl⟩ := hK u hu
  obtain ⟨x, hx, hgx⟩ := exists_gt_one (hS g hg) (hne g hg)
  have hd : 0 < (g x - 1)/2 := by linarith
  have h1 := hl.eventually (gt_mem_nhds (show 0 < ((g x - 1)/2)^2/2 by positivity))
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨k, hk1, hk2⟩ := (h1.and (h2.eventually (gt_mem_nhds hd))).exists
  have h3 := (value_le (hS _ (hu (φ k))) (hS g hg) hx).trans
    (show _ ≤ ((g x - 1)/2)^2 by linarith)
  have h4 := (abs_le.mp (abs_le_of_sq_le_sq h3 hd.le)).1
  have h5 := hlt (φ k) x hx
  simp only [Function.comp_apply] at hk2
  linarith

theorem CompactH1.slopes (hS : ∀ f ∈ S, H1Density f) (hK : CompactH1 S) : SlopesClose S := by
  by_contra h
  unfold SlopesClose at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  choose i hi u hu hlt using h
  obtain ⟨g, hg, φ, hφ, hl⟩ := hK u hu
  have h1 := hl.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))
  have h2 : Tendsto (fun k => i (φ k)) atTop atTop :=
    tendsto_atTop_mono (fun k => hi (φ k)) hφ.tendsto_atTop
  have h3 := ((slopeErr_lim (hS g hg)).comp h2).eventually (gt_mem_nhds
    (show 0 < ε/4 by positivity))
  obtain ⟨k, hk1, hk2⟩ := (h1.and h3).exists
  have h4 := slopeErr_le (hS _ (hu (φ k))) (hS g hg) (J := 2^(i (φ k))) (by positivity)
  have h5 := hlt (φ k)
  simp only [Function.comp_apply] at hk2
  linarith

/-- **One rule is uniformly as good as the oracle on compact sets.** Let S be a set of densities
that is compact in H¹[0,1] and does not contain the uniform density. For every ε > 0 there is one
sample size N such that for all n ≥ N and all f in S the ratio of the risk of the rule to the oracle
risk is between 1 and 1+ε. -/
theorem uniform_compact (hR : FittedRule s B) (hS : ∀ f ∈ S, H1Density f) (hK : CompactH1 S)
    (hne : ∀ f ∈ S, ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f ∈ S, SharpWithin ε f n (B n) := by
  obtain ⟨Γ, hΓ⟩ := hK.energy hS
  obtain ⟨η, hη, hsup⟩ := hK.above hS hne
  exact uniform_sharp hR hS hΓ hη hsup (hK.slopes hS) hε

/-- **Densities that change with the sample size.** If f_k tends in H¹[0,1] to a density that is not
uniform and the sample sizes n_k tend to infinity, then the ratio of the risk of the rule to the
oracle risk at (f_k, n_k) tends to one. -/
theorem uniform_along (hR : FittedRule s B) {u : ℕ → ℝ → ℝ} (hu : ∀ k, H1Density (u k))
    (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hl : Tendsto (fun k => h1Dist (u k) f) atTop (𝓝 0)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => (∫ X, histLoss (u k) X (B (n k) X) ∂sampleLaw (u k) (n k)) /
      ∫ X, oracleLoss (u k) X ∂sampleLaw (u k) (n k)) atTop (𝓝 1) := by
  obtain ⟨x, hx, hfx⟩ := exists_gt_one h hne
  have hd : 0 < (f x - 1)/2 := by linarith
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hl.eventually (gt_mem_nhds zero_lt_one)).and
    (hl.eventually (gt_mem_nhds (show 0 < ((f x - 1)/2)^2/2 by positivity))))
  let S : Set (ℝ → ℝ) := u '' Ici K
  have hS : ∀ g ∈ S, H1Density g := by rintro _ ⟨k, -, rfl⟩; exact hu k
  have hΓ : ∀ g ∈ S, (∫ x in (0:ℝ)..1, deriv g x^2) ≤
      2 * (∫ x in (0:ℝ)..1, deriv f x^2) + 2 := by
    rintro _ ⟨k, hk, rfl⟩
    linarith [energy_le (hu k) h, (hK k hk).1]
  have hsup : ∀ g ∈ S, ∃ y ∈ Icc (0:ℝ) 1, 1 + (f x - 1)/2 ≤ g y := by
    rintro _ ⟨k, hk, rfl⟩
    have h3 := (value_le (hu k) h hx).trans
      (show _ ≤ ((f x - 1)/2)^2 by linarith [(hK k hk).2])
    exact ⟨x, hx, by linarith [(abs_le.mp (abs_le_of_sq_le_sq h3 hd.le)).1]⟩
  have hsl : SlopesClose S := by
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
      (hl.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))
    have h1 := (slopeErr_lim h).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))
    have h2 : ∀ᶠ i : ℕ in atTop, ∀ k ∈ Finset.range K₁, slopeErr (2^i) (u k) < ε :=
      (Finset.eventually_all _).mpr fun k _ =>
        (slopeErr_lim (hu k)).eventually (gt_mem_nhds hε)
    refine eventually_atTop.mp ?_
    filter_upwards [h1, h2] with i h1 h2
    rintro _ ⟨k, -, rfl⟩
    rcases lt_or_ge k K₁ with hk | hk
    · exact (h2 k (Finset.mem_range.mpr hk)).le
    · linarith [slopeErr_le (hu k) h (J := 2^i) (by positivity), hK₁ k hk]
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_sharp hR hS hΓ hd hsup hsl (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hn.eventually_ge_atTop N)
  refine ⟨max K K₂, fun k hk => ?_⟩
  have h1 := hN (n k) (hK₂ k ((le_max_right _ _).trans hk.le)) (u k)
    ⟨k, (le_max_left _ _).trans hk.le, rfl⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.one_le, h1.le]

end OracleCount.Uniform
