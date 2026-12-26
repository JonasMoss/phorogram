module

public import RegularSecond.Upper.Mesh

/-! # The shortfall as a sum over pieces, and in expectation -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Upper

variable {f f' : ℝ → ℝ} {n : ℕ} {h a : ℝ} {I : Finset ℤ} {i : ℤ}

/-- The local shortfall of the noise at one point. -/
def dens (f : ℝ → ℝ) (h a : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  avg f h a x / (n * h) - (hist h a X x - avg f h a x) ^ 2

theorem dens_integrable_weak (hf : WeakDensity f) (hh : 0 < h) (X : Fin n → ℝ) :
    Integrable (dens f h a X) :=
  ((integrable_avg hh hf.integrable).div_const _).sub
    ((memLp_hist hh X).sub (memLp_avg hh hf.sq)).integrable_sq

theorem dens_integrable (hf : Density f f') (hh : 0 < h) (X : Fin n → ℝ) :
    Integrable (dens f h a X) :=
  dens_integrable_weak hf.weak hh X

theorem integral_dens_weak (hf : WeakDensity f) (hh : 0 < h) (X : Fin n → ℝ) :
    ∫ x, dens f h a X x = 1 / (n * h) - noise f h a X := by
  have i2 : Integrable fun x => (hist h a X x - avg f h a x) ^ 2 :=
    ((memLp_hist hh X).sub (memLp_avg hh hf.sq)).integrable_sq
  unfold dens noise
  rw [integral_sub ((integrable_avg hh hf.integrable).div_const _) i2, integral_div,
    integral_avg hh hf.integrable, hf.mass]

theorem integral_dens (hf : Density f f') (hh : 0 < h) (X : Fin n → ℝ) :
    ∫ x, dens f h a X x = 1 / (n * h) - noise f h a X :=
  integral_dens_weak hf.weak hh X

theorem setIntegral_dens (hh : 0 < h) (hn : 0 < n) (X : Fin n → ℝ) (B : Set ℝ) :
    ∫ x in B, dens f h a X x = shortfall f h a X B / (n * h) ^ 2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [shortfall, ← integral_div]
  congr 1
  ext x
  simp only [dens, short, hist, avg]
  field_simp

theorem piece_disjoint : Pairwise (Function.onFun Disjoint piece) := by
  have h := cell_disjoint (h := 1) (a := 0) one_pos
  intro i j hij
  simpa [Function.onFun, cell, piece] using h hij

theorem setIntegral_region {g : ℝ → ℝ} (hg : Integrable g) (I : Finset ℤ) :
    ∫ x in region I, g x = ∑ i ∈ I, ∫ x in piece i, g x :=
  integral_biUnion_finset I (fun i _ => measurableSet_piece i)
    (fun _ _ _ _ hij => piece_disjoint hij) fun _ _ => hg.integrableOn

theorem hasSum_pieces {g : ℝ → ℝ} (hg : Integrable g) :
    HasSum (fun i => ∫ x in piece i, g x) (∫ x, g x) := by
  simpa [cell, piece] using hasSum_cells (h := 1) (a := 0) one_pos hg

/-- Bin averages put no more mass on a piece than f has near it. -/
theorem avg_piece_le_weak (hf : WeakDensity f) (hh : 0 < h) (h1 : h ≤ 1) (i : ℤ) :
    ∫ x in piece i, avg f h a x ≤ pm f i := by
  have hi := (integrable_avg (a := a) hh hf.integrable).indicator (measurableSet_piece i)
  have hw : Integrable ((wide i).indicator f) := hf.integrable.indicator (measurableSet_wide i)
  have s1 := hasSum_cells (a := a) hh hi
  have s2 := hasSum_cells (a := a) hh hw
  rw [integral_indicator (measurableSet_piece i)] at s1
  rw [integral_indicator (measurableSet_wide i)] at s2
  refine hasSum_le (fun j => ?_) s1 s2
  have hm := density_mass_nonneg_weak hf h a j
  rcases (cell h a j ∩ piece i).eq_empty_or_nonempty with h0 | h0
  · have e : ∫ x in cell h a j, (piece i).indicator (avg f h a) x = 0 := by
      rw [← integral_zero ℝ ℝ (μ := volume.restrict (cell h a j))]
      refine setIntegral_congr_fun (measurableSet_cell h a j) fun x hx => ?_
      exact indicator_of_notMem (fun hx' => (h0 ▸ ⟨hx, hx'⟩ : x ∈ (∅ : Set ℝ))) _
    rw [e]
    exact integral_nonneg fun x => indicator_nonneg (fun x _ => hf.nonneg x) x
  · have hs : cell h a j ⊆ wide i :=
      subset_wide ((show a + ((j:ℝ) + 1) * h - (a + j * h) = h by ring).le.trans h1) h0
    have e1 : ∫ x in cell h a j, (wide i).indicator f x = mass f h a j :=
      setIntegral_congr_fun (measurableSet_cell h a j) fun x hx => indicator_of_mem (hs hx) f
    rw [e1]
    calc _ ≤ ∫ _ in cell h a j, mass f h a j / h := by
          refine setIntegral_mono_on hi.integrableOn (integrableOn_const (volume_cell_ne_top j))
            (measurableSet_cell h a j) fun x hx => ?_
          refine indicator_le_self' (fun x _ => ?_) x |>.trans (le_of_eq ?_)
          · exact div_nonneg (density_mass_nonneg_weak hf _ _ _) hh.le
          · rw [avg, (bin_eq_iff hh).mpr hx]
      _ = _ := by rw [setIntegral_const_cell hh]; field_simp

theorem avg_piece_le (hf : Density f f') (hh : 0 < h) (h1 : h ≤ 1) (i : ℤ) :
    ∫ x in piece i, avg f h a x ≤ pm f i :=
  avg_piece_le_weak hf.weak hh h1 i

theorem dens_piece_le_weak (hf : WeakDensity f) (hh : 0 < h) (h1 : h ≤ 1) (X : Fin n → ℝ) (i : ℤ) :
    ∫ x in piece i, dens f h a X x ≤ pm f i / (n * h) := by
  have hi := integrable_avg (a := a) hh hf.integrable
  calc _ ≤ ∫ x in piece i, avg f h a x / (n * h) :=
        setIntegral_mono (dens_integrable_weak hf hh X).integrableOn (hi.div_const _).integrableOn
          fun x => sub_le_self _ (sq_nonneg _)
    _ = (∫ x in piece i, avg f h a x) / (n * h) := integral_div _ _
    _ ≤ _ := by gcongr; exact avg_piece_le_weak hf hh h1 i

theorem dens_piece_le (hf : Density f f') (hh : 0 < h) (h1 : h ≤ 1) (X : Fin n → ℝ) (i : ℤ) :
    ∫ x in piece i, dens f h a X x ≤ pm f i / (n * h) :=
  dens_piece_le_weak hf.weak hh h1 X i

theorem sqrt_spread_le_weak (hf : WeakDensity f) (hh : 0 ≤ h) :
    √(spread f n I h) ≤ 3 * (n * √h * √(∑ i ∈ I, peak f i * pm f i)) +
      2 * (√n * √(∑ i ∈ I, pm f i)) + 1 := by
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ I) => mul_nonneg (peak_nonneg_weak hf i) (pm_nonneg_weak hf i)
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ I) => pm_nonneg_weak hf i
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  set A := ∑ i ∈ I, peak f i * pm f i
  set P := ∑ i ∈ I, pm f i
  have e1 : (n * √h * √A) ^ 2 = n ^ 2 * h * A := by rw [mul_pow, mul_pow, sq_sqrt hh, sq_sqrt h1]
  have e2 : (√n * √P) ^ 2 = n * P := by rw [mul_pow, sq_sqrt (Nat.cast_nonneg n), sq_sqrt h2]
  have p1 : 0 ≤ n * √h * √A := by positivity
  have p2 : 0 ≤ √n * √P := by positivity
  have p3 : 0 ≤ (n:ℝ) ^ 2 * h * A := by positivity
  have p4 : 0 ≤ (n:ℝ) * P := by positivity
  unfold spread
  change 6 * n ^ 2 * h * A + 2 * n * P + 1 ≤ _
  nlinarith [mul_nonneg p1 p2]

theorem sqrt_spread_le (hf : Density f f') (hh : 0 ≤ h) :
    √(spread f n I h) ≤ 3 * (n * √h * √(∑ i ∈ I, peak f i * pm f i)) +
      2 * (√n * √(∑ i ∈ I, pm f i)) + 1 :=
  sqrt_spread_le_weak hf.weak hh

/-- The size of the bound for a region. -/
def rate (f : ℝ → ℝ) (n : ℕ) (I : Finset ℤ) (s H : ℝ) : ℝ :=
  √s * (√(∑ i ∈ I, peak f i * pm f i) / (n * √H) + √(∑ i ∈ I, pm f i) / (n * √n * H) +
    1 / (n ^ 2 * H))

/-- **One region.** An integrable bound for all grids at once. -/
theorem region_bound_weak (hf : WeakDensity f) {F : ℝ} (hF : ∀ x, f x ≤ F) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {n : ℕ} {I : Finset ℤ} {c R s Φ H : ℝ}, 0 < n → 1 ≤ s → n ≤ exp s → 0 ≤ R → R ≤ exp s →
    F ≤ exp s → (∀ i ∈ I, c - R ≤ i ∧ (i:ℝ) + 1 ≤ c + R) → (∀ i ∈ I, peak f i ≤ Φ) → 0 ≤ Φ →
    1 / (n:ℝ) ≤ H →
    ∃ ζ : (Fin n → ℝ) → ℝ, Integrable ζ (sampleLaw f n) ∧ (∀ X, 0 ≤ ζ X) ∧
      ∫ X, ζ X ∂sampleLaw f n ≤
        C * (rate f n I s H + Φ / n + (∑ i ∈ I, pm f i) / (n ^ 2 * H)) ∧
      ∀ X h a, H ≤ h → h ≤ 1 → ∑ i ∈ I, ∫ x in piece i, dens f h a X x ≤ ζ X := by
  obtain ⟨C, hC, hb⟩ := block_weak hf hF
  refine ⟨4 * C, by linarith, ?_⟩
  intro n I c R s Φ H hn hs hnE hR hRE hFE hI hΦ hΦ0 hH
  obtain ⟨A, hA, hpA, hbA⟩ := hb hn hs hnE hR hRE hFE hI hΦ hΦ0
  have := hf.isProbability_sample n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hP := Finset.sum_nonneg fun i (_ : i ∈ I) => pm_nonneg_weak hf i
  have hs0 : 0 ≤ √s := sqrt_nonneg s
  have hr : 0 ≤ rate f n I s H := by unfold rate; positivity
  set b := 3 * C * rate f n I s H + 4 * Φ / n
  have hb0 : 0 ≤ b := by positivity
  set d := (∑ i ∈ I, pm f i) / (n * H)
  have hd0 : 0 ≤ d := by positivity
  have hint : Integrable (A.indicator fun _ => d) (sampleLaw f n) :=
    (integrable_const d).indicator hA
  refine ⟨fun X => b + A.indicator (fun _ => d) X, (integrable_const b).add hint,
    fun X => add_nonneg hb0 (indicator_nonneg (fun _ _ => hd0) X), ?_, ?_⟩
  · rw [integral_add (integrable_const b) hint, integral_indicator_const d hA]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h1 : exp (-s) ≤ 1 / n := by
      rw [exp_neg, one_div]
      exact inv_anti₀ hn' hnE
    have h2 : (sampleLaw f n).real A * d ≤ C * ((∑ i ∈ I, pm f i) / (n ^ 2 * H)) := by
      calc _ ≤ C * (1 / n) * d := by gcongr; exact hpA.trans (by gcongr)
        _ = _ := by simp only [d]; field_simp
    have h3 : 0 ≤ (∑ i ∈ I, pm f i) / (n ^ 2 * H) := by positivity
    have h4 : 4 * Φ / n ≤ 4 * C * (Φ / n) := by
      have : 0 ≤ Φ / n := by positivity
      rw [mul_div_assoc]
      nlinarith
    simp only [b]
    nlinarith [mul_nonneg (zero_le_one.trans hC) hr, mul_nonneg (zero_le_one.trans hC) h3]
  · intro X h a hHh hh1
    have hh0 : 0 < h := hH0.trans_le hHh
    by_cases hX : X ∈ A
    · simp only [indicator_of_mem hX]
      refine le_trans ?_ (le_add_of_nonneg_left hb0)
      simp only [d, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => (dens_piece_le_weak hf hh0 hh1 X i).trans ?_
      have := pm_nonneg_weak hf i
      gcongr
    · simp only [indicator_of_notMem hX, add_zero]
      rw [← setIntegral_region (dens_integrable_weak hf hh0 X), setIntegral_dens hh0 hn]
      have h1 := hbA X hX h a (hH.trans hHh) hh1
      have h2 : C * h * √(s * spread f n I h) / (n * h) ^ 2 ≤ 3 * C * rate f n I s H := by
        have hsp := sqrt_spread_le_weak (n := n) (I := I) hf hh0.le
        set sA := √(∑ i ∈ I, peak f i * pm f i)
        set sP := √(∑ i ∈ I, pm f i)
        have e1 : √h ^ 2 = h := sq_sqrt hh0.le
        have e2 : √n ^ 2 = n := sq_sqrt hn'.le
        have q1 : 0 < √h := sqrt_pos.mpr hh0
        have q2 : 0 < √(n:ℝ) := sqrt_pos.mpr hn'
        have q3 : 0 < √H := sqrt_pos.mpr hH0
        rw [sqrt_mul (by linarith)]
        calc _ ≤ C * h * (√s * (3 * (n * √h * sA) + 2 * (√n * sP) + 1)) / (n * h) ^ 2 := by gcongr
          _ = C * (√s * (3 * (sA / (n * √h)) + 2 * (sP / (n * √n * h)) + 1 / (n ^ 2 * h))) := by
              have e3 : sA / (n * √h) = n * √h * sA / (n ^ 2 * h) := by
                rw [div_eq_div_iff (by positivity) (by positivity)]
                calc _ = sA * (n ^ 2 * h) := rfl
                  _ = sA * (n ^ 2 * √h ^ 2) := by rw [e1]
                  _ = _ := by ring
              have e4 : sP / (n * √n * h) = √n * sP / (n ^ 2 * h) := by
                rw [div_eq_div_iff (by positivity) (by positivity)]
                calc _ = sP * (n * n * h) := by ring
                  _ = sP * (n * √n ^ 2 * h) := by rw [e2]
                  _ = _ := by ring
              rw [e3, e4]
              field_simp
          _ ≤ C * (√s * (3 * (sA / (n * √H)) + 3 * (sP / (n * √n * H)) +
              3 * (1 / (n ^ 2 * H)))) := by
              have t1 : sA / (n * √h) ≤ sA / (n * √H) := by gcongr
              have t2 : sP / (n * √n * h) ≤ sP / (n * √n * H) := by gcongr
              have t3 : 1 / ((n:ℝ) ^ 2 * h) ≤ 1 / (n ^ 2 * H) := by gcongr
              have t4 : 0 ≤ sP / (n * √n * H) := by positivity
              have t5 : 0 ≤ 1 / ((n:ℝ) ^ 2 * H) := by positivity
              have : 3 * (sA / (n * √h)) + 2 * (sP / (n * √n * h)) + 1 / (n ^ 2 * h) ≤
                  3 * (sA / (n * √H)) + 3 * (sP / (n * √n * H)) + 3 * (1 / (n ^ 2 * H)) := by
                linarith
              gcongr
          _ = _ := by unfold rate; ring
      calc _ ≤ (C * h * √(s * spread f n I h) + 4 * n * h ^ 2 * Φ) / (n * h) ^ 2 := by gcongr
        _ = C * h * √(s * spread f n I h) / (n * h) ^ 2 + 4 * Φ / n := by field_simp
        _ ≤ _ := by simp only [b]; linarith

theorem region_bound (hf : Density f f') {F : ℝ} (hF : ∀ x, f x ≤ F) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {n : ℕ} {I : Finset ℤ} {c R s Φ H : ℝ}, 0 < n → 1 ≤ s → n ≤ exp s → 0 ≤ R → R ≤ exp s →
    F ≤ exp s → (∀ i ∈ I, c - R ≤ i ∧ (i:ℝ) + 1 ≤ c + R) → (∀ i ∈ I, peak f i ≤ Φ) → 0 ≤ Φ →
    1 / (n:ℝ) ≤ H →
    ∃ ζ : (Fin n → ℝ) → ℝ, Integrable ζ (sampleLaw f n) ∧ (∀ X, 0 ≤ ζ X) ∧
      ∫ X, ζ X ∂sampleLaw f n ≤
        C * (rate f n I s H + Φ / n + (∑ i ∈ I, pm f i) / (n ^ 2 * H)) ∧
      ∀ X h a, H ≤ h → h ≤ 1 → ∑ i ∈ I, ∫ x in piece i, dens f h a X x ≤ ζ X :=
  region_bound_weak hf.weak hF

end OracleCount.RegularSecond.Upper
