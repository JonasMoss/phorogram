module

public import RegularSecond.Upper.Pieces

/-! # The shortfall over a region, for all grids at once

A region inside a window of radius R needs a mesh of size polynomial in nR. Its place on the line
does not matter. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Upper

variable {f f' : ℝ → ℝ} {n : ℕ} {h a h₀ a₀ δ : ℝ} {M : ℕ} {I : Finset ℤ}

/-- The second moments over a region, for bins of width h. -/
def spread (f : ℝ → ℝ) (n : ℕ) (I : Finset ℤ) (h : ℝ) : ℝ :=
  6 * n ^ 2 * h * ∑ i ∈ I, peak f i * pm f i + 2 * n * ∑ i ∈ I, pm f i + 1

theorem one_le_spread_weak (hf : WeakDensity f) (hh : 0 ≤ h) : 1 ≤ spread f n I h := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ I) => mul_nonneg (peak_nonneg_weak hf i) (pm_nonneg_weak hf i)
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ I) => pm_nonneg_weak hf i
  unfold spread
  have : 0 ≤ 6 * n ^ 2 * h * ∑ i ∈ I, peak f i * pm f i + 2 * n * ∑ i ∈ I, pm f i := by positivity
  linarith

theorem one_le_spread (hf : Density f f') (hh : 0 ≤ h) : 1 ≤ spread f n I h :=
  one_le_spread_weak hf.weak hh

theorem spread_mono_weak (hf : WeakDensity f) (h1 : h₀ ≤ h) : spread f n I h₀ ≤ spread f n I h := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ I) => mul_nonneg (peak_nonneg_weak hf i) (pm_nonneg_weak hf i)
  unfold spread
  gcongr

theorem spread_mono (hf : Density f f') (h1 : h₀ ≤ h) : spread f n I h₀ ≤ spread f n I h :=
  spread_mono_weak hf.weak h1

/-- The level at which a node fails. -/
def level (f : ℝ → ℝ) (n : ℕ) (I : Finset ℤ) (s h : ℝ) : ℝ := h * √(240 * s * spread f n I h)

/-- The samples for which a node of the mesh fails. -/
def bad (f : ℝ → ℝ) (n : ℕ) (I : Finset ℤ) (s δ : ℝ) (M : ℕ) (h₀ a₀ : ℝ) : Set (Fin n → ℝ) :=
  {x | level f n I s h₀ ≤ coreShort (dlaw f) n (bins M) (core h₀ a₀ δ)
    (fun j => volume.real (core h₀ a₀ δ j ∩ region I)) (draw n x) ∨
    3 ≤ countIn (rim h₀ a₀ δ M) (draw n x)}

theorem bad_tail_weak (hf : WeakDensity f) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} {I : Finset ℤ} {s δ : ℝ} {M : ℕ}
    {h₀ a₀ : ℝ}, 0 < n → 0 ≤ s → 0 ≤ δ → 0 < h₀ → h₀ ≤ 1 → MeasurableSet (bad f n I s δ M h₀ a₀) ∧
    (sampleLaw f n).real (bad f n I s δ M h₀ a₀) ≤
      K * √n * (exp (-(120 * s)) + (n * (dlaw f).real (rim h₀ a₀ δ M)) ^ 3) := by
  have hp : IsProbabilityMeasure (dlaw f) := hf.isProbability
  obtain ⟨K, hK, h⟩ := node_tail (dlaw f)
  refine ⟨K, hK, ?_⟩
  intro n I s δ M h₀ a₀ hn hs hδ h0 h1
  have hW := one_le_spread_weak (n := n) (I := I) hf h0.le
  set W := spread f n I h₀
  have hW0 : 0 < W := by linarith
  have hsq : level f n I s h₀ ^ 2 = h₀ ^ 2 * (240 * s * W) := by
    rw [level, mul_pow, sq_sqrt (by positivity)]
  have h2 := h (J := bins M) (C := core h₀ a₀ δ) (O := rim h₀ a₀ δ M) (V := h₀ ^ 2 * W)
    (w := fun j => volume.real (core h₀ a₀ δ j ∩ region I)) (t := level f n I s h₀) hn
    (measurableSet_core h₀ a₀ δ) (measurableSet_rim h₀ a₀ δ M)
    (fun i _ j _ hij => (cell_disjoint (a := a₀) h0 hij).mono
      (Ioc_subset_Ioc (by linarith) (by linarith)) (Ioc_subset_Ioc (by linarith) (by linarith)))
    (fun j => measureReal_nonneg) (by positivity)
    ((core_var_weak hf h0 h1 hδ _).trans (by gcongr; simp only [W, spread]; linarith))
    (by unfold level; positivity)
  rw [hsq, show h₀ ^ 2 * (240 * s * W) / (2 * (h₀ ^ 2 * W)) = 120 * s by field_simp; ring] at h2
  exact h2

theorem bad_tail (hf : Density f f') : ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} {I : Finset ℤ} {s δ : ℝ} {M : ℕ}
    {h₀ a₀ : ℝ}, 0 < n → 0 ≤ s → 0 ≤ δ → 0 < h₀ → h₀ ≤ 1 → MeasurableSet (bad f n I s δ M h₀ a₀) ∧
    (sampleLaw f n).real (bad f n I s δ M h₀ a₀) ≤
      K * √n * (exp (-(120 * s)) + (n * (dlaw f).real (rim h₀ a₀ δ M)) ^ 3) :=
  bad_tail_weak hf.weak

theorem near_node {η : ℝ} (hM : η * (M + 2) ≤ δ) (h1 : h₀ ≤ h) (h2 : h ≤ h₀ + η)
    (h3 : a₀ ≤ a) (h4 : a ≤ a₀ + η) : Near h₀ a₀ δ M h a := by
  intro j hj hj'
  have h5 : |(j:ℝ)| ≤ M + 1 := by
    have h6 : (-M:ℝ) ≤ j := by exact_mod_cast hj
    have h7 : (j:ℝ) ≤ M + 1 := by exact_mod_cast hj'
    exact abs_le.mpr ⟨by linarith, h7⟩
  rw [show a + j * h - (a₀ + j * h₀) = (a - a₀) + j * (h - h₀) by ring]
  refine (abs_add_le _ _).trans (le_trans ?_ hM)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h3)]
  have h8 : |(j:ℝ)| * (h - h₀) ≤ (M + 1) * η :=
    mul_le_mul h5 (by linarith) (by linarith) (by positivity)
  linarith

theorem bin_mem_bins {c R : ℝ} (hn : 0 < n) (hR : 0 ≤ R) (hh : 1 / (n:ℝ) ≤ h) (hc : c ≤ a)
    (hc' : a ≤ c + h) (hM : (R + 2) * n ≤ M) (hI : ∀ i ∈ I, c - R ≤ i ∧ (i:ℝ) + 1 ≤ c + R) {x : ℝ}
    (hx : x ∈ region I) : bin h a x ∈ bins M := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hnh : 1 ≤ h * n := by rwa [div_le_iff₀ hn'] at hh
  obtain ⟨i, hi, hx1, hx2⟩ := mem_iUnion₂.mp hx
  obtain ⟨h1, h2⟩ := hI i hi
  obtain ⟨h3, h4⟩ := (bin_eq_iff hh0).mp (rfl : bin h a x = bin h a x)
  set j := bin h a x
  have hRh : R ≤ R * n * h := by nlinarith
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have h5 : -(R * n + 2) * h ≤ j * h := by linarith
    have h6 := le_of_mul_le_mul_right h5 hh0
    have h7 : (-M:ℝ) ≤ j := by nlinarith
    exact_mod_cast h7
  · have h5 : j * h ≤ R * n * h := by linarith
    have h6 := le_of_mul_le_mul_right h5 hh0
    have h7 : (j:ℝ) ≤ M := by nlinarith
    exact_mod_cast h7

/-- Off the bad set of the node below it, every grid has a small shortfall. -/
theorem shortfall_of_node_weak (hf : WeakDensity f) {c R s η Φ : ℝ} (hn : 0 < n) (hs : 1 ≤ s) (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hM : η * (M + 2) ≤ δ) (hM' : (R + 2) * n ≤ M)
    (hI : ∀ i ∈ I, c - R ≤ i ∧ (i:ℝ) + 1 ≤ c + R) (hΦ : ∀ i ∈ I, peak f i ≤ Φ) (hΦ0 : 0 ≤ Φ)
    (hh : 1 / (n:ℝ) ≤ h) (hh1 : h ≤ 1) (hc : c ≤ a) (hc' : a ≤ c + h) (h0 : 0 < h₀)
    (h1 : h₀ ≤ h) (h2 : h ≤ h₀ + η) (h3 : a₀ ≤ a) (h4 : a ≤ a₀ + η)
    (he : (2 * n + 1) * (n * (dlaw f).real (rim h₀ a₀ δ M)) + 4 * δ * n ^ 2 ≤ 1)
    {X : Fin n → ℝ} (hX : X ∉ bad f n I s δ M h₀ a₀) :
    shortfall f h a X (region I) ≤ 17 * h * √(s * spread f n I h) + 4 * n * h ^ 2 * Φ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hnh : 1 ≤ h * n := by rwa [div_le_iff₀ hn'] at hh
  simp only [bad, mem_ofPred_eq, not_or, not_le] at hX
  have hW := one_le_spread_weak (n := n) (I := I) hf hh0.le
  rw [shortfall_eq hh0 X (measurableSet_region I) fun x hx =>
    bin_mem_bins hn hR hh hc hc' hM' hI hx]
  refine (short_le_core_weak hf hh0 (near_node hM h1 h2 h3 h4) hδ
    (Λ := n * (h * Φ)) (by positivity) (fun j _ hj => mass_le_peak_weak hf hh0 hh1 hΦ hj) X).trans ?_
  have c1 : (countIn (rim h₀ a₀ δ M) (draw n X) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hX.2
  have c2 : 2 * h * (n * (h * Φ)) * countIn (rim h₀ a₀ δ M) (draw n X) ≤
      2 * h * (n * (h * Φ)) * 2 := by gcongr
  have c3 : level f n I s h₀ ≤ 16 * h * √(s * spread f n I h) := by
    have e1 : √(240 * s * spread f n I h₀) ≤ 16 * √(s * spread f n I h) := by
      have e2 (Y : ℝ) : 16 * √Y = √(16 ^ 2 * Y) := by
        rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      rw [e2]
      refine sqrt_le_sqrt ?_
      have := spread_mono_weak (n := n) (I := I) hf h1
      have := one_le_spread_weak (n := n) (I := I) hf h0.le
      nlinarith
    calc _ ≤ h * (16 * √(s * spread f n I h)) := by unfold level; gcongr
      _ = _ := by ring
  have c4 : 1 ≤ √(s * spread f n I h) := by
    rw [show (1:ℝ) = √1 by simp]
    exact sqrt_le_sqrt (by nlinarith)
  have c5 : h * (2 * n + 1) * (n * (dlaw f).real (rim h₀ a₀ δ M)) + 4 * δ * n ≤ h := by
    have : 4 * δ * n ≤ h * (4 * δ * n ^ 2) := by
      calc 4 * δ * n = 4 * δ * n * 1 := by ring
        _ ≤ 4 * δ * n * (h * n) := by gcongr
        _ = _ := by ring
    nlinarith
  have c6 : h ≤ h * √(s * spread f n I h) := le_mul_of_one_le_right hh0.le c4
  linarith [hX.1]

theorem shortfall_of_node (hf : Density f f') {c R s η Φ : ℝ} (hn : 0 < n) (hs : 1 ≤ s) (hR : 0 ≤ R)
    (hδ : 0 ≤ δ) (hM : η * (M + 2) ≤ δ) (hM' : (R + 2) * n ≤ M)
    (hI : ∀ i ∈ I, c - R ≤ i ∧ (i:ℝ) + 1 ≤ c + R) (hΦ : ∀ i ∈ I, peak f i ≤ Φ) (hΦ0 : 0 ≤ Φ)
    (hh : 1 / (n:ℝ) ≤ h) (hh1 : h ≤ 1) (hc : c ≤ a) (hc' : a ≤ c + h) (h0 : 0 < h₀)
    (h1 : h₀ ≤ h) (h2 : h ≤ h₀ + η) (h3 : a₀ ≤ a) (h4 : a ≤ a₀ + η)
    (he : (2 * n + 1) * (n * (dlaw f).real (rim h₀ a₀ δ M)) + 4 * δ * n ^ 2 ≤ 1)
    {X : Fin n → ℝ} (hX : X ∉ bad f n I s δ M h₀ a₀) :
    shortfall f h a X (region I) ≤ 17 * h * √(s * spread f n I h) + 4 * n * h ^ 2 * Φ :=
  shortfall_of_node_weak hf.weak hn hs hR hδ hM hM' hI hΦ hΦ0 hh hh1 hc hc' h0 h1 h2 h3 h4 he hX

end OracleCount.RegularSecond.Upper
