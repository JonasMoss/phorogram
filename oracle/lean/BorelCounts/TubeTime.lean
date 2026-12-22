module

public import Count.LeafBound
public import Count.Comparator
import Mathlib.Tactic

/-! Time spent near a fitted curve. One integrable envelope of order `n^{2/3}` bounds the
time the empirical count spends within `r` of every curve of bounded energy, for all
`r ≥ 1` at once. This is estimate (1) of the Borel argument. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- Observed count minus fitted count, in probability time. -/
def countGap (w : Batch) (v : ℝ → ℝ) (y : ℝ) : ℝ := before w y - w.1 * y - √(w.1 : ℝ) * v y

/-- Times in `(a,a+b]` at which the two counts differ by at most `r`. -/
def nearTimes (w : Batch) (v : ℝ → ℝ) (a b r : ℝ) : Set ℝ :=
  {y | y ∈ Ioc a (a + b) ∧ |countGap w v y| ≤ r}

theorem nearTimes_le (w : Batch) (v : ℝ → ℝ) (a r : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    volume.real (nearTimes w v a b r) ≤ b := by
  have hs : nearTimes w v a b r ⊆ Ioc a (a + b) := fun y hy => hy.1
  refine (measureReal_mono hs (by simp)).trans_eq ?_
  rw [Real.volume_real_Ioc_of_le (by linarith)]; ring

/-- Unit energy on a window bounds the near time by the window envelope. -/
theorem nearTimes_window {w : Batch} {a b r K : ℝ} {v : ℝ → ℝ} (hw : Function.Injective w.2)
    (hb : 0 < b) (hn : 1 ≤ (w.1 : ℝ) * b) (hu : HasEnergyOn v a (a + b) 1) (hK : 1 ≤ K)
    (hr : 1 ≤ r)
    (hq : ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc (1 / √((w.1 : ℝ) * b)) 1,
      tubeMass (1 / √((w.1 : ℝ) * b)) (windowJumps a b w) u d ≤ K * d) :
    (w.1 : ℝ) * volume.real (nearTimes w v a b r) ≤ √((w.1 : ℝ) * b) * K * r := by
  have hs : 1 ≤ √((w.1 : ℝ) * b) := one_le_sqrt.mpr hn
  have hs0 : 0 < √((w.1 : ℝ) * b) := one_pos.trans_le hs
  have hsq : √((w.1 : ℝ) * b) * √((w.1 : ℝ) * b) = w.1 * b := mul_self_sqrt (by linarith)
  have hn' : 0 < (w.1 : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hn) hb.le
  rcases le_or_gt √((w.1 : ℝ) * b) r with h | h
  · calc
      _ ≤ (w.1 : ℝ) * b := mul_le_mul_of_nonneg_left (nearTimes_le w v a r hb.le) hn'.le
      _ = √((w.1 : ℝ) * b) * 1 * √((w.1 : ℝ) * b) := by rw [mul_one, hsq]
      _ ≤ _ := by gcongr
  let ε := 1 / √((w.1 : ℝ) * b)
  let C := ∑ i, if w.2 i ≤ a then (1 : ℝ) else 0
  let u := fun x => (v (a + b * x) - (C - (w.1 : ℝ) * a) / √(w.1 : ℝ)) / √b
  have hu' : HasEnergyOn u 0 1 1 := hu.rescale hb _
  have hgap (y : ℝ) (hy : y ∈ Ioc a (a + b)) :
      preState ε (windowJumps a b w) ((y - a) / b) - u ((y - a) / b) = countGap w v y * ε := by
    rw [window_preState hw hb hn hy]
    simp only [u, ε, countGap]
    rw [show a + b * ((y - a) / b) = y by field_simp; ring, sqrt_mul hn'.le]
    have h₁ : √(w.1 : ℝ) ≠ 0 := (sqrt_pos.mpr hn').ne'
    have h₂ : √b ≠ 0 := (sqrt_pos.mpr hb).ne'
    field_simp
    unfold C
    ring
  have hd : r * ε ∈ Icc ε 1 := by
    have hε : 0 < ε := by positivity
    refine ⟨le_mul_of_one_le_left hε.le hr, ?_⟩
    rw [mul_one_div, div_le_one hs0]; exact h.le
  have hsub : nearTimes w v a b r ⊆
      (fun y => (y - a) / b) ⁻¹' (timeTubeSet (preState ε (windowJumps a b w)) u (r * ε)) := by
    rintro y ⟨hy, hg⟩
    refine ⟨⟨div_pos (by linarith [hy.1]) hb, (div_le_one hb).mpr (by linarith [hy.2])⟩, ?_⟩
    change |preState ε (windowJumps a b w) ((y - a) / b) - u ((y - a) / b)| ≤ r * ε
    rw [hgap y hy, abs_mul, abs_of_pos (by positivity : 0 < ε)]
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  have hfin : volume (timeTubeSet (preState ε (windowJumps a b w)) u (r * ε)) ≠ ⊤ :=
    measure_ne_top_of_subset (inter_subset_left) (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)
  have hvol : volume ((fun y => (y - a) / b) ⁻¹'
      (timeTubeSet (preState ε (windowJumps a b w)) u (r * ε))) =
      ENNReal.ofReal b * volume (timeTubeSet (preState ε (windowJumps a b w)) u (r * ε)) := by
    have e : (fun y => (y - a) / b) = (fun x => x * b⁻¹) ∘ fun y => y + -a := by
      ext y; simp [div_eq_mul_inv, sub_eq_add_neg]
    rw [e, preimage_comp, measure_preimage_add_right,
      Real.volume_preimage_mul_right (inv_ne_zero hb.ne'), inv_inv, abs_of_pos hb]
  have h₂ : volume.real (nearTimes w v a b r) ≤
      b * volume.real (timeTubeSet (preState ε (windowJumps a b w)) u (r * ε)) := by
    refine (measureReal_mono hsub (by rw [hvol]; exact ENNReal.mul_ne_top (by simp) hfin)).trans_eq ?_
    rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le, measureReal_def]
  have h₃ := (time_le_tubeMass ε (windowJumps a b w) u (r * ε)).trans (hq u hu' _ hd)
  calc
    _ ≤ (w.1 : ℝ) * (b * (K * (r * ε))) :=
      mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₃ hb.le)) hn'.le
    _ = w.1 * b * ε * K * r := by ring
    _ = _ := by
      have : (w.1 : ℝ) * b * ε = √((w.1 : ℝ) * b) := by
        simp only [ε]
        rw [mul_one_div, div_eq_iff hs0.ne', hsq]
      rw [this]

/-- One envelope per window, whether the energy test passes or the window is terminal. -/
theorem potential_time :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → ∀ a b : ℝ, 0 ≤ a → 0 < b → a + b ≤ 1 →
      b ≤ 1 / 2 → 1 ≤ (n : ℝ) * b →
      ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧
        Integrable (fun x => K x ^ 4) (iidLaw linearLaw n) ∧
        (∫ x, K x ^ 4 ∂iidLaw linearLaw n) ≤ M ∧
        ∀ᵐ x ∂iidLaw linearLaw n, ∀ v, ((n : ℝ) * b ≤ 2 ∨ HasEnergyOn v a (a + b) 1) →
          ∀ r, 1 ≤ r → (n : ℝ) * volume.real (nearTimes (sampleTimes n x) v a b r) ≤
            √((n : ℝ) * b) * K x * r := by
  obtain ⟨M, hM, h⟩ := fixed_sample_potential
  refine ⟨2 ^ 4 * M, by positivity, ?_⟩
  intro n hn a b ha hb hab hh hnb
  let ε := 1 / √((n : ℝ) * b)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := (div_le_one (by positivity)).mpr (one_le_sqrt.mpr hnb)
  have heq : (n : ℝ) * b = 1 / ε ^ 2 := by
    unfold ε
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
  obtain ⟨K, hk, h1, hi, h4, _, ht⟩ := h n hn a b ε ha hb hab hh hε hε' heq
  refine ⟨fun x => 2 * K x, hk.const_mul 2, fun x => by linarith [h1 x], ?_, ?_, ?_⟩
  · simp only [mul_pow]; exact hi.const_mul _
  · simp only [mul_pow]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  filter_upwards [ht, sampleTimes_injective n] with x hx hi' v hstop r hr
  have hs : 1 ≤ √((n : ℝ) * b) := one_le_sqrt.mpr hnb
  have hsq : √((n : ℝ) * b) * √((n : ℝ) * b) = n * b := mul_self_sqrt (by linarith)
  have hKr : 0 ≤ √((n : ℝ) * b) * K x * r :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith [h1 x])) (by linarith)
  rcases hstop with hlast | hu
  · calc
      _ ≤ (n : ℝ) * b := mul_le_mul_of_nonneg_left (nearTimes_le _ v a r hb.le) (by positivity)
      _ = √((n : ℝ) * b) * √((n : ℝ) * b) := hsq.symm
      _ ≤ √((n : ℝ) * b) * 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hsq, hs, hlast]) (by linarith)
      _ ≤ √((n : ℝ) * b) * (2 * K x) * r := by
        have : √((n : ℝ) * b) * 2 * 1 ≤ √((n : ℝ) * b) * 2 * (K x * r) :=
          mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (h1 x) hr) (by linarith)
        linarith
  · have := nearTimes_window (w := sampleTimes n x) (r := r) hi' hb hnb hu (h1 x) hr
      (fun u hu d hd => by
        have h₀ : ε ≤ d := hd.1
        have h₁ : tubeMass ε (windowJumps a b (sampleTimes n x)) u d + 2 * d ≤ K x * d :=
          hx u hu d hd
        change tubeMass ε (windowJumps a b (sampleTimes n x)) u d ≤ K x * d
        linarith)
    exact this.trans (by
      change √((n : ℝ) * b) * K x * r ≤ √((n : ℝ) * b) * (2 * K x) * r
      linarith)

/-- **Estimate (1).** On a scale `T = n^{1/3}` and under a budget `D` of mean `O(T)` on the
energy, there is one envelope `U` with mean `O(T²)`. For almost every sample, every curve `v`
within the budget and every radius `r ≥ 1`, the time `y ∈ (0,n]` at which the observed count
is within `r` of the fitted count has length at most `U r`. -/
theorem near_time_majorant (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n : ℝ) = T ^ 3 →
    ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw linearLaw n) → (∫ X, D X ∂iidLaw linearLaw n) ≤ A * T →
    ∃ U : (Fin n → ℝ) → ℝ, Measurable U ∧ (∀ X, 0 ≤ U X) ∧
      Integrable U (iidLaw linearLaw n) ∧ (∫ X, U X ∂iidLaw linearLaw n) ≤ C * T ^ 2 ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ v, HasEnergyOn v 0 1 (D X) → ∀ r, 1 ≤ r →
        (n : ℝ) * volume.real (nearTimes (sampleTimes n X) v 0 1 r) ≤ U X * r := by
  obtain ⟨M, hM, h⟩ := potential_time
  refine ⟨10 * (2 + 2 * A) + 20 * M, by positivity, ?_⟩
  intro n T hT hn D hm h0 hi he
  have ht : 0 < T := by linarith
  have hn' : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by rw [hn]; positivity)
  obtain ⟨d, J, hd, hlast, hs⟩ := upper_scales hT hn
  have hwin (j : ℕ) (hj : j < J + 1) (i : Fin (2 ^ (d + j))) :=
    h n hn' (left (d + j) i) (width (d + j)) (left_nonneg _ _) (width_pos _)
      (by linarith only [right_le i.isLt, right_sub_left (d + j) i])
      (hs j (Nat.le_of_lt_succ hj)).1 (hs j (Nat.le_of_lt_succ hj)).2.1
  choose! K hkm hk0 hki hk4 hgood using hwin
  let R (X : Fin n → ℝ) := 2 * T + 2 * D X
  have hr (X) : 0 ≤ R X := by unfold R; linarith [h0 X]
  have hri : Integrable R (iidLaw linearLaw n) := (integrable_const _).add (hi.const_mul _)
  have hre : (∫ X, R X ∂iidLaw linearLaw n) ≤ (2 + 2 * A) * T := by
    unfold R
    rw [integral_add (integrable_const _) (hi.const_mul _)]
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
    linarith only [he]
  have hb (j : ℕ) (_ : j < J + 1) : ((2 ^ (d + j) : ℕ) : ℝ) ≤ 2 * T * 2 ^ j := by
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  obtain ⟨U, hum, hui, hue, hul⟩ := leaf_sum (K := K) (by linarith) hM hb hkm hk0 hki hk4
    (show Measurable R from measurable_const.add (measurable_const.mul hm)) hr hri hre
  refine ⟨U, hum, fun X => by simpa using hul X (fun _ => ∅) (fun _ _ => by simpa using hr X),
    hui, hue, ?_⟩
  have hall : ∀ᵐ X ∂iidLaw linearLaw n, ∀ j, ∀ _ : j < J + 1, ∀ i : Fin (2 ^ (d + j)),
      ∀ v, ((n : ℝ) * width (d + j) ≤ 2 ∨
        HasEnergyOn v (left (d + j) i) (left (d + j) i + width (d + j)) 1) →
      ∀ r, 1 ≤ r → (n : ℝ) * volume.real
        (nearTimes (sampleTimes n X) v (left (d + j) i) (width (d + j)) r) ≤
          √((n : ℝ) * width (d + j)) * K j i X * r :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ae_all_iff.mpr (hgood j hj)
  filter_upwards [hall] with X hX v hv r hr1
  obtain ⟨L, hL, hstop, hcover⟩ := energy_stopping hv d J
  let W (j : ℕ) (i : Fin (2 ^ (d + j))) :=
    nearTimes (sampleTimes n X) v (left (d + j) i) (width (d + j)) r
  have hfin (j : ℕ) (i : Fin (2 ^ (d + j))) : volume (W j i) ≠ ⊤ :=
    measure_ne_top_of_subset (fun y hy => hy.1 : W j i ⊆ Ioc _ _) (by simp)
  have hsub : nearTimes (sampleTimes n X) v 0 1 r ⊆
      ⋃ j ∈ Finset.range (J + 1), ⋃ i ∈ L j, W j i := by
    rintro y ⟨hy, hg⟩
    obtain ⟨j, hj, i, hi, hm⟩ := hcover y (by simpa using hy)
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range_succ_iff.mpr hj, mem_iUnion₂.mpr ⟨i, hi, hm, hg⟩⟩
  have hvol : volume.real (nearTimes (sampleTimes n X) v 0 1 r) ≤
      ∑ j ∈ Finset.range (J + 1), ∑ i ∈ L j, volume.real (W j i) := by
    refine (measureReal_mono hsub ?_).trans ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun j _ => measureReal_biUnion_finset_le _ _))
    exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun j _ =>
      measure_biUnion_lt_top (Finset.finite_toSet _) fun i _ => (hfin j i).lt_top).ne
  calc
    _ ≤ (n : ℝ) * ∑ j ∈ Finset.range (J + 1), ∑ i ∈ L j, volume.real (W j i) :=
      mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg n)
    _ = ∑ j ∈ Finset.range (J + 1), ∑ i ∈ L j, (n : ℝ) * volume.real (W j i) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (J + 1), ∑ i ∈ L j, T / √((2 : ℝ) ^ j) * K j i X * r := by
      refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_
      have hj' := Finset.mem_range.mp hj
      have hj'' := Nat.le_of_lt_succ hj'
      refine (hX j hj' i v ?_ r hr1).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hs j hj'').2.2 (hk0 j hj' i X)) (by linarith))
      rcases hstop j hj'' i hi with rfl | hu
      · exact Or.inl hlast
      · exact Or.inr hu
    _ = (∑ j ∈ Finset.range (J + 1), ∑ i ∈ L j, T / √((2 : ℝ) ^ j) * K j i X) * r := by
      simp only [Finset.sum_mul]
    _ ≤ U X * r := mul_le_mul_of_nonneg_right
      (hul X L fun j hj => (hL j (Nat.le_of_lt_succ hj)).trans (by unfold R; linarith only [hd]))
      (by linarith)

end OracleCount
