module

public import RegularSecond.Shared.BestLoss

/-! # From all widths to a window

A bound for the noise on widths in a window [H, H'] controls the gain. Below H bins are merged, which
only lowers the noise. Above H' the noise falls short of its mean by at most 2/(nh). No lower bound
on the bias is needed. -/

open MeasureTheory Set
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {h a : ℝ} {f f' : ℝ → ℝ} {j : ℤ} {n : ℕ} {X : Fin n → ℝ}

theorem hasSum_noise (hh : 0 < h) (hf : MemLp f 2 volume) (hn : 0 < n) (X : Fin n → ℝ) :
    HasSum (fun j => (count h a X j - n * mass f h a j) ^ 2 / (n ^ 2 * h)) (noise f h a X) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine (noise_eq_tsum hh hf X).congr_fun fun j => ?_
  field_simp

/-- The noise is never far below its mean. -/
theorem noise_ge_weak (hf : WeakDensity f) (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ) :
    1 / (n * h) - 2 / (n * h) ≤ noise f h a X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := hasSum_noise (a := a) hh hf.sq hn X
  have h2 := (((hasSum_count_one h a X).sub
    ((hasSum_mass (a := a) hh hf.integrable).mul_left (2 * (n:ℝ)))).div_const ((n:ℝ) ^ 2 * h))
  rw [hf.mass] at h2
  have h3 : ((n:ℝ) - 2 * n * 1) / (n ^ 2 * h) = 1 / (n * h) - 2 / (n * h) := by field_simp
  rw [← h3]
  refine hasSum_le (fun j => ?_) h2 h1
  gcongr
  have h4 := density_mass_nonneg_weak hf h a j
  set l := (n:ℝ) * mass f h a j
  have h5 : 0 ≤ l := by positivity
  rw [show 2 * (n:ℝ) * mass f h a j = 2 * l by simp only [l]; ring]
  rcases Nat.eq_zero_or_pos (count h a X j) with h0 | h0
  · rw [h0]; push_cast; nlinarith
  · have : (1:ℝ) ≤ count h a X j := by exact_mod_cast h0
    nlinarith [sq_nonneg ((count h a X j : ℝ) - l - 1)]

theorem noise_ge (hf : Density f f') (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ) :
    1 / (n * h) - 2 / (n * h) ≤ noise f h a X :=
  noise_ge_weak hf.weak hh hn X

theorem mem_cell_merge (hh : 0 < h) {r : ℕ} (hr : 0 < r) (x : ℝ) :
    bin (r * h) a x = bin h a x / r := by
  have hr' : (0:ℤ) < r := by exact_mod_cast hr
  have hrh : (0:ℝ) < r * h := by positivity
  set k := bin h a x
  obtain ⟨h1, h2⟩ := (bin_eq_iff hh).mp (rfl : bin h a x = k)
  have h3 : k / r * r ≤ k := Int.ediv_mul_le k hr'.ne'
  have h4 : k + 1 ≤ (k / r + 1) * r := Int.lt_ediv_add_one_mul_self k hr'
  have h5 : ((k / r : ℤ) : ℝ) * r ≤ k := by exact_mod_cast h3
  have h6 : (k:ℝ) + 1 ≤ ((k / r : ℤ) + 1) * r := by exact_mod_cast h4
  refine (bin_eq_iff hrh).mpr ⟨lt_of_le_of_lt ?_ h1, h2.trans ?_⟩
  · nlinarith
  · nlinarith

theorem ediv_eq_iff_exists {r : ℕ} (hr : 0 < r) (k J : ℤ) :
    k / r = J ↔ ∃ i : Fin r, k = J * r + i := by
  have hr' : (0:ℤ) < r := by exact_mod_cast hr
  constructor
  · rintro rfl
    have h1 := Int.emod_nonneg k hr'.ne'
    have h2 := Int.emod_lt_of_pos k hr'
    refine ⟨⟨(k % r).toNat, by omega⟩, ?_⟩
    simp only [Int.toNat_of_nonneg h1]
    exact (Int.ediv_mul_add_emod k r).symm
  · rintro ⟨i, rfl⟩
    rw [add_comm, Int.add_mul_ediv_right _ _ hr'.ne', Int.ediv_eq_zero_of_lt (by omega)
      (by exact_mod_cast i.2), zero_add]

theorem mass_merge (hh : 0 < h) (hf : Integrable f) {r : ℕ} (hr : 0 < r) (J : ℤ) :
    mass f (r * h) a J = ∑ i : Fin r, mass f h a (J * r + i) := by
  have hrh : (0:ℝ) < r * h := by positivity
  have h1 : cell (r * h) a J = ⋃ i : Fin r, cell h a (J * r + i) := by
    ext x
    rw [← bin_eq_iff hrh, mem_cell_merge hh hr, ediv_eq_iff_exists hr, mem_iUnion]
    simp only [← bin_eq_iff hh]
  simp only [mass]
  rw [h1]
  refine integral_iUnion_fintype (fun i => measurableSet_cell _ _ _) (fun i k hik => ?_)
    fun i => hf.integrableOn
  exact cell_disjoint hh (by simpa [Fin.ext_iff] using hik)

theorem count_merge (hh : 0 < h) {r : ℕ} (hr : 0 < r) (X : Fin n → ℝ) (J : ℤ) :
    (count (r * h) a X J : ℝ) = ∑ i : Fin r, (count h a X (J * r + i) : ℝ) := by
  simp only [count_eq_sum, mem_cell_merge hh hr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : bin h a (X k) / r = J
  · obtain ⟨i, hi⟩ := (ediv_eq_iff_exists hr _ _).mp hk
    rw [ite_eq_left hk, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left hi]
    intro m _ hm
    refine ite_eq_right fun he => hm ?_
    rw [hi] at he
    ext
    omega
  · rw [ite_eq_right hk, Finset.sum_eq_zero fun i _ => ite_eq_right fun he =>
      hk ((ediv_eq_iff_exists hr _ _).mpr ⟨i, he⟩)]

/-- Merging bins lowers the noise. -/
theorem noise_merge_weak (hf : WeakDensity f) (hh : 0 < h) (hn : 0 < n) {r : ℕ} (hr : 0 < r)
    (X : Fin n → ℝ) : noise f (r * h) a X ≤ noise f h a X := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : NeZero r := ⟨hr.ne'⟩
  have h1 := hasSum_noise (a := a) (mul_pos hr' hh) hf.sq hn X
  have h2 := hasSum_noise (a := a) hh hf.sq hn X
  have h3 := ((Int.divModEquiv r).symm.hasSum_iff.mpr h2).prod_fiberwise fun J => hasSum_fintype _
  refine hasSum_le (fun J => ?_) h1 h3
  have e (i : Fin r) : (Int.divModEquiv r).symm (J, i) = J * r + i := by
    simp [Int.divModEquiv]
  simp only [Function.comp_apply, e]
  rw [count_merge hh hr, mass_merge hh hf.integrable hr, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_div]
  have h5 : (∑ i : Fin r, ((count h a X (J * r + i) : ℝ) - n * mass f h a (J * r + i))) ^ 2 ≤
      r * ∑ i : Fin r, ((count h a X (J * r + i) : ℝ) - n * mass f h a (J * r + i)) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
      (f := fun i => (count h a X (J * r + i) : ℝ) - n * mass f h a (J * r + i))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (r * ∑ i : Fin r, ((count h a X (J * r + i) : ℝ) -
        n * mass f h a (J * r + i)) ^ 2) * (n ^ 2 * h) := by gcongr
    _ = _ := by ring

theorem noise_merge (hf : Density f f') (hh : 0 < h) (hn : 0 < n) {r : ℕ} (hr : 0 < r)
    (X : Fin n → ℝ) : noise f (r * h) a X ≤ noise f h a X :=
  noise_merge_weak hf.weak hh hn hr X

/-- **Reduction to a window.** -/
theorem bestLoss_ge (hf : Density f f') (hn : 0 < n) {𝒢 : Set (ℝ × ℝ)} (hp : ∀ G ∈ 𝒢, 0 < G.1)
    (hne : 𝒢.Nonempty) {H H' ξ : ℝ} (hH : 0 < H) (hHH : 2 * H ≤ H')
    (hr : bestRisk 𝒢 f n ≤ 1 / (n * (2 * H))) (hξ : 0 ≤ ξ) (X : Fin n → ℝ)
    (hw : ∀ h a, H ≤ h → h ≤ H' → 1 / (n * h) - noise f h a X ≤ ξ) :
    bestRisk 𝒢 f n - ξ - 2 / (n * H') ≤ bestLoss 𝒢 f X := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hH' : 0 < H' := by linarith
  have : Nonempty 𝒢 := hne.to_subtype
  have h0 : 0 ≤ 2 / (n * H') := by positivity
  refine le_ciInf fun G => ?_
  obtain ⟨⟨h, a⟩, hG⟩ := G
  have hh : 0 < h := hp _ hG
  change _ ≤ loss f h a X
  have hM : bestRisk 𝒢 f n ≤ bias f h a + 1 / (n * h) :=
    (bestRisk_le f n hG).trans (risk_le hf hh hn)
  rw [loss_eq hh hf.sq]
  rcases lt_or_ge h H with h1 | h1
  · set r := ⌈H / h⌉₊
    have hr0 : 0 < r := Nat.ceil_pos.mpr (by positivity)
    have r1 : H ≤ r * h := by
      have := Nat.le_ceil (H / h)
      rwa [div_le_iff₀ hh] at this
    have r2 : r * h ≤ 2 * H := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ H / h by positivity)).le
      have := mul_le_mul_of_nonneg_right this hh.le
      rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
      linarith
    have r3 := hw (r * h) a r1 (r2.trans hHH)
    have r4 := noise_merge (a := a) hf hh hn hr0 X
    have r5 : 1 / (n * (2 * H)) ≤ 1 / (n * (r * h)) := by gcongr
    have := bias_nonneg f h a
    linarith
  · rcases le_or_gt h H' with h2 | h2
    · have := hw h a h1 h2
      linarith
    · have h3 := noise_ge (a := a) hf hh hn X
      have h4 : 2 / (n * h) ≤ 2 / (n * H') := by gcongr
      linarith

/-- The gain is at most the expected shortfall of the noise in the window. -/
theorem gain_le (hf : Density f f') (hn : 0 < n) {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) {H H' : ℝ} (hH : 0 < H)
    (hHH : 2 * H ≤ H') (hr : bestRisk 𝒢 f n ≤ 1 / (n * (2 * H))) {ξ : (Fin n → ℝ) → ℝ}
    (hξ : ∀ X, 0 ≤ ξ X) (hi : Integrable ξ (sampleLaw f n))
    (hw : ∀ X h a, H ≤ h → h ≤ H' → 1 / (n * h) - noise f h a X ≤ ξ X) :
    gain 𝒢 f n ≤ (∫ X, ξ X ∂sampleLaw f n) + 2 / (n * H') := by
  have := hf.isProbability_sample n
  have hp : ∀ G ∈ 𝒢, 0 < G.1 := by
    rcases h𝒢 with h1 | h1
    · rw [h1]; exact fun G h => h
    · rw [mem_singleton_iff.mp h1]; exact fun G h => h.1
  have h1 : ∫ X, (bestRisk 𝒢 f n - 2 / (n * H') - ξ X) ∂sampleLaw f n ≤
      ∫ X, bestLoss 𝒢 f X ∂sampleLaw f n := by
    refine integral_mono ((integrable_const _).sub hi) (integrable_bestLoss hf h𝒢 n) fun X => ?_
    have := bestLoss_ge hf hn hp ⟨_, one_mem_grids h𝒢 zero_lt_one⟩ hH hHH hr (hξ X) X (hw X)
    linarith
  rw [integral_sub (integrable_const _) hi] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  rw [gain]
  linarith

end OracleCount.RegularSecond
