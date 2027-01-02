module

public import RegularSecond.Gap.Variance
public import RegularSecond.Gap.Main

/-! # The gap in the Gaussian model near m₀ -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Gap
open Noise Formula

variable {f f' : ℝ → ℝ}

/-- $\sqrt{m_0}/(n\sqrt{\log n})$ -/
def gapScale (f' : ℝ → ℝ) (n : ℕ) : ℝ := √(bestCount f' n) / (n * √(log n))

theorem TwoNear.smul {ι : Type*} {θ t : ℝ} {X : ι → ℝ} (h : TwoNear θ X) (ht : 0 ≤ t) :
    TwoNear (t * θ) fun i => t * X i := by
  obtain ⟨i, j, hij, h⟩ := h
  refine ⟨i, j, hij, fun k => ?_⟩
  simp only [← mul_add]
  exact ⟨mul_le_mul_of_nonneg_left (h k).1 ht, mul_le_mul_of_nonneg_left (h k).2 ht⟩

/-- **The gap of the Gaussian losses**, for any risks r and any set of numbers of bins near m₀. -/
theorem gauss_gap_uniform (hf : UnitH1 f f') : ∃ C > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1/2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ ε > (0:ℝ), ∀ M : ℕ, 0 < M → n ≤ M → ∀ W : Finset ℕ, W.card ≤ n →
      (∀ m ∈ W, m ∣ M ∧ Close f' δ n m) → ∀ r : ℕ → ℝ,
      (normalLaw (Fin M)).real {w | TwoNear (ε * gapScale f' n)
        fun m : W => -(r m + gForm (lossA f n M m) 0 w)} ≤ C * ε + 7 / n := by
  obtain ⟨C1, hC1, c1, hc1, δ, hδ, hδ1, hvar⟩ := var_facts hf
  obtain ⟨q, hq, hop⟩ := lossA_op hf
  set u := √(2 / C1) with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u ^ 2 = 2 / C1 := sq_sqrt (by positivity)
  set c := min 1 (2 * c1 / C1)
  have hc : 0 < c := by positivity
  refine ⟨8 * exp 8 / c * u, by positivity, δ, hδ, hδ1, ?_⟩
  filter_upwards [hvar, (best_tendsto hf).eventually_ge_atTop 2, eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    log_le_best hf 1 (400 * (u * q) / c) (p := 1/2) (by norm_num)]
    with n hvar hb hn hL hlog ε hε M hM hnM W hW hWn r
  simp only [Function.comp] at hL
  set b := bestCount f' n
  have hb0 : 0 < b := by linarith
  have hsb : 0 < √b := by positivity
  have hsb2 : √b ^ 2 = b := sq_sqrt hb0.le
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set t := u * (n / √b) with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ^ 2 * (b / n ^ 2) = 2 / C1 := by
    rw [ht, mul_pow, div_pow, hsb2, hu2]; field_simp
  have hmem (m : W) : m.1 ∣ M ∧ Close f' δ n m.1 ∧ 0 < m.1 := by
    obtain ⟨h1, h2⟩ := hWn m m.2
    exact ⟨h1, h2, Nat.pos_of_dvd_of_pos h1 hM⟩
  have hlogn : 0 < √(log (n:ℝ)) := by positivity
  let B (m : W) : Matrix (Fin M) (Fin M) ℝ := (-t) • lossA f n M m
  have hz : ((-t) • (0 : Fin M → ℝ)) = 0 := smul_zero _
  have hvB (m : W) : gVar (B m) 0 = t ^ 2 * gVar (lossA f n M m) 0 := by
    have := Maxima.gVar_smul (-t) (lossA f n M m) 0
    rw [hz] at this; rw [this]; ring
  have hcB (m k : W) : gCov (B m) 0 (B k) 0 = t ^ 2 * gCov (lossA f n M m) 0 (lossA f n M k) 0 := by
    have := Maxima.gCov_smul (-t) (-t) (lossA f n M m) (lossA f n M k) 0 0
    rw [hz] at this; rw [this]; ring
  have key := gap_forms (q := t * (q / n)) B (fun m => -t * r m) (N := n) (c := c) (ε := ε * u) hL
    (by simpa using hW)
    (fun m => by
      have := (hop hn (hmem m).2.2 hM (hmem m).1).1
      exact this.smul _)
    (fun m => by
      have := Maxima.opBound_smul (hop hn (hmem m).2.2 hM (hmem m).1).2 (-t)
      rwa [abs_neg, abs_of_pos ht0] at this)
    (by positivity)
    (fun m => by
      rw [hvB]
      calc _ ≤ t ^ 2 * (C1 * (b / n ^ 2)) := by
            gcongr; exact (hvar M hM hnM m m (hmem m).1 (hmem m).1 (hmem m).2.1 (hmem m).2.1).1
        _ = C1 * (t ^ 2 * (b / n ^ 2)) := by ring
        _ = 2 := by rw [ht2]; field_simp)
    hc (min_le_left _ _)
    (fun m k hmk => by
      rw [hvB, hcB, ← mul_sub]
      calc c ≤ 2 * c1 / C1 := min_le_right _ _
        _ = c1 * (t ^ 2 * (b / n ^ 2)) := by rw [ht2]; ring
        _ = t ^ 2 * (c1 * (b / n ^ 2)) := by ring
        _ ≤ _ := by
          gcongr
          exact (hvar M hM hnM m k (hmem m).1 (hmem k).1 (hmem m).2.1 (hmem k).2.1).2
            fun h => hmk (Subtype.ext h))
    (by
      rw [pow_one, ← sqrt_eq_rpow, div_mul_eq_mul_div, div_le_iff₀ hc] at hlog
      rw [ht]
      calc _ = 400 * (u * q) * log n / √b := by field_simp
        _ ≤ √b * c / √b := by gcongr
        _ = c := by field_simp)
    (by positivity)
  have e : 8 * exp 8 / c * (ε * u) = 8 * exp 8 / c * u * ε := by ring
  rw [e] at key
  refine (measureReal_mono fun w hw => ?_).trans key
  have h := TwoNear.smul hw.out ht0.le
  have e1 : t * (ε * gapScale f' n) = ε * u / √(log n) := by
    rw [ht, show gapScale f' n = √b / (n * √(log n)) from rfl]; field_simp
  have e2 : (fun m : W => t * -(r m + gForm (lossA f n M m) 0 w)) =
      fun m : W => -t * r m + gForm (B m) 0 w := by
    funext m
    have := Maxima.gForm_smul (-t) (lossA f n M m) 0 w
    rw [hz] at this
    simp only [B]
    rw [this]; ring
  rw [e1, e2] at h
  exact h

theorem gauss_gap (hf : UnitH1 f f') : ∃ C > (0:ℝ), ∃ δ > (0:ℝ), δ ≤ 1/2 ∧ ∀ ε > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → n ≤ M → ∀ W : Finset ℕ, W.card ≤ n →
      (∀ m ∈ W, m ∣ M ∧ Close f' δ n m) → ∀ r : ℕ → ℝ,
      (normalLaw (Fin M)).real {w | TwoNear (ε * gapScale f' n)
        fun m : W => -(r m + gForm (lossA f n M m) 0 w)} ≤ C * ε + 7 / n := by
  obtain ⟨C,hC,δ,hδ,hδ1,h⟩ := gauss_gap_uniform hf
  exact ⟨C,hC,δ,hδ,hδ1,fun ε hε => h.mono fun _ hn => hn ε hε⟩

end OracleCount.RegularSecond.Gap
