module

public import RegularSecond.LineFormula.Covs
public import RegularSecond.Noise.Center

/-! # The Gaussian model, without its common part

The common part of the statistics is estimated by the average over a fixed number K of reference
grids. What is left has variance about V/3, and it is nearly uncorrelated between grids whose numbers
of bins per unit length differ by a large constant. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
namespace LineFormula
open Noise Upper

section abstract
variable {κ : Type*} [Fintype κ] {K : ℕ} {R : ℕ → Matrix κ κ ℝ} {A A' : Matrix κ κ ℝ}

/-- The average of K matrices. -/
def meanM (K : ℕ) (R : ℕ → Matrix κ κ ℝ) : Matrix κ κ ℝ := (K:ℝ)⁻¹ • ∑ k ∈ Finset.range K, R k

theorem cov_meanM (K : ℕ) (R : ℕ → Matrix κ κ ℝ) (B : Matrix κ κ ℝ) :
    gCov (meanM K R) 0 B 0 = (K:ℝ)⁻¹ * ∑ k ∈ Finset.range K, gCov (R k) 0 B 0 := by
  have h1 := gCov_smul_left (K:ℝ)⁻¹ (∑ k ∈ Finset.range K, R k) B 0 0
  have h2 := gCov_sum_left (Finset.range K) R (fun _ => 0) B 0
  simp only [smul_zero, Finset.sum_const_zero] at h1 h2
  rw [meanM, h1, h2]

theorem cov_sub (A C A' C' : Matrix κ κ ℝ) : gCov (A - C) 0 (A' - C') 0 =
    gCov A 0 A' 0 - gCov C 0 A' 0 - (gCov C' 0 A 0 - gCov C' 0 C 0) := by
  have h (A C B : Matrix κ κ ℝ) : gCov (A - C) 0 B 0 = gCov A 0 B 0 - gCov C 0 B 0 := by
    simpa using gCov_sub_left A C B 0 0 0
  rw [h, gCov_comm A, gCov_comm C, h, h, gCov_comm A' A]
  rw [gCov_comm A' C]; ring

/-- An average of numbers close to o, up to one exception. -/
theorem avg_one {g : ℕ → ℝ} {o e B : ℝ} (hK : 0 < K) (he : 0 ≤ e) (hB : 0 ≤ B) {p : ℕ → Prop}
    (hp : ∀ k < K, ∀ k' < K, p k → p k' → k = k') (h1 : ∀ k < K, p k → |g k - o| ≤ B)
    (h2 : ∀ k < K, ¬ p k → |g k - o| ≤ e) :
    |(K:ℝ)⁻¹ * ∑ k ∈ Finset.range K, g k - o| ≤ e + B / K := by
  classical
  have hc : (0:ℝ) < K := by exact_mod_cast hK
  have e1 : (K:ℝ)⁻¹ * ∑ k ∈ Finset.range K, g k - o =
      (K:ℝ)⁻¹ * ∑ k ∈ Finset.range K, (g k - o) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]; field_simp
  rw [e1, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  have h3 : ∑ k ∈ Finset.range K, |g k - o| ≤ K * e + B := by
    calc _ ≤ ∑ k ∈ Finset.range K, (e + if p k then B else 0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk := Finset.mem_range.mp hk
          by_cases h : p k
          · rw [ite_eq_left h]; linarith [h1 k hk h]
          · rw [ite_eq_right h]; linarith [h2 k hk h]
      _ = K * e + ((Finset.range K).filter p).card * B := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * e + 1 * B := by
          gcongr
          have : ((Finset.range K).filter p).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
            obtain ⟨a1, a2⟩ := Finset.mem_filter.mp ha
            obtain ⟨b1, b2⟩ := Finset.mem_filter.mp hb
            exact hp a (Finset.mem_range.mp a1) b (Finset.mem_range.mp b1) a2 b2
          exact_mod_cast this
      _ = _ := by ring
  calc _ ≤ (K:ℝ)⁻¹ * (K * e + B) := by
        gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans h3
    _ = _ := by field_simp

/-- **Removing the average.** -/
theorem cen_close {o e : ℝ} (hK : 0 < K)
    (h1 : |gCov (meanM K R) 0 A 0 - o| ≤ e) (h2 : |gCov (meanM K R) 0 A' 0 - o| ≤ e)
    (h3 : ∀ k < K, |gCov (meanM K R) 0 (R k) 0 - o| ≤ e) :
    |gCov (A - meanM K R) 0 (A' - meanM K R) 0 - (gCov A 0 A' 0 - o)| ≤ 3 * e ∧
    |gCov (meanM K R) 0 (meanM K R) 0 - o| ≤ e := by
  have hc : (0:ℝ) < K := by exact_mod_cast hK
  have he : 0 ≤ e := (abs_nonneg _).trans h1
  have h4 : |gCov (meanM K R) 0 (meanM K R) 0 - o| ≤ e := by
    rw [cov_meanM]
    have := avg_one (g := fun k => gCov (R k) 0 (meanM K R) 0) (p := fun _ => False) (o := o) (e := e)
      (B := 0) hK he le_rfl (by simp) (by simp) fun k hk _ => by rw [gCov_comm]; exact h3 k hk
    simpa using this
  refine ⟨?_, h4⟩
  rw [cov_sub]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

end abstract

/-- The Gaussian matrix of a grid. -/
def matG (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (P : Finset ℝ) (G : ℝ × ℝ) : Matrix (Finset P) (Finset P) ℝ :=
  (gridFam f n l G.1 G.2).gA (dlaw f) P n

/-- The reference grids. -/
def refG (f' : ℝ → ℝ) (T : ℝ) (n k : ℕ) : ℝ × ℝ := (1 / (lineCount f' n + 2 * T * k), 0)

/-- The ends of the heavy bins are cut points. -/
def Cut (f : ℝ → ℝ) (n : ℕ) (l : ℝ) (P : Finset ℝ) (G : ℝ × ℝ) : Prop :=
  0 < G.1 ∧ ∀ j ∈ heavyF f n l G.1 G.2, G.2 + j * G.1 ∈ P ∧ G.2 + (j + 1) * G.1 ∈ P

theorem Cut.good {f : ℝ → ℝ} {n : ℕ} {l : ℝ} {P : Finset ℝ} {G : ℝ × ℝ} (h : Cut f n l P G) :
    (gridFam f n l G.1 G.2).Good P := gridFam_good h.1 h.2

/-- The common part. -/
def comG (f f' : ℝ → ℝ) (T : ℝ) (K n : ℕ) (l : ℝ) (P : Finset ℝ) : Matrix (Finset P) (Finset P) ℝ :=
  meanM K fun k => matG f n l P (refG f' T n k)

end LineFormula

namespace LineH1
open Noise LineFormula Upper
variable {f f' : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hΩ hf

/-- **The model.** -/
theorem model {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ ε > (0:ℝ), ε ≤ 1 / 4 ∧ ∃ T > (0:ℝ),
    ∃ K > (0:ℕ), ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 0 < l → l ≤ lineCount f' n * √(lineCount f' n) →
    ∀ P : Finset ℝ, (∀ k < K, Cut f n l P (refG f' T n k)) →
    gVar (comG f f' T K n l P) 0 ≤ 2 * varV f f' n ∧
    ∀ G : ℝ × ℝ, Win f' n ε G.1 → Cut f n l P G →
      |gVar (matG f n l P G - comG f f' T K n l P) 0 - varV f f' n / 3| ≤ δ * varV f f' n ∧
      ∀ G' : ℝ × ℝ, Win f' n ε G'.1 → Cut f n l P G' → T ≤ |1 / G'.1 - 1 / G.1| →
        |gCov (matG f n l P G - comG f f' T K n l P) 0 (matG f n l P G' - comG f f' T K n l P) 0| ≤
          δ * varV f f' n := by
  obtain ⟨ε, hε, hε1, T, hT, η, hη, R, hR, H⟩ := gauss_covs hΩ hf (show 0 < δ / 12 by positivity)
    (by linarith)
  set K := ⌈24 / δ⌉₊ + 1 with hK
  have hK0 : 0 < K := by omega
  have hKr : (0:ℝ) < K := by exact_mod_cast hK0
  have hKδ : 2 / K ≤ δ / 12 := by
    have h1 : 24 / δ ≤ K := (Nat.le_ceil _).trans (by rw [hK]; push_cast; linarith)
    rw [div_le_iff₀ hδ] at h1
    rw [div_le_div_iff₀ hKr (by norm_num)]; linarith
  refine ⟨ε, hε, hε1, T, hT, K, hK0, ?_⟩
  filter_upwards [H, eventually_gt_atTop 0, (count_tendsto hΩ hf).eventually_ge_atTop (2 * T * K / ε)]
    with n h1 hn hbK l hl hl2 P hP
  have hV := varV_pos hΩ hf hn
  have hb0 := count_pos hΩ hf hn
  set V := varV f f' n
  set b := lineCount f' n
  have hbK' : 2 * T * K ≤ ε * b := by rw [div_le_iff₀ hε] at hbK; linarith
  have e1 (k : ℕ) : 1 / (refG f' T n k).1 = b + 2 * T * k := by simp [refG, b]
  have hw : ∀ k < K, Win f' n ε (refG f' T n k).1 := fun k hk => by
    refine ⟨(hP k hk).1, ?_⟩
    rw [e1, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    refine le_trans ?_ hbK'
    have : (k:ℝ) ≤ K := by exact_mod_cast hk.le
    gcongr
  have cb (G G' : ℝ × ℝ) (hG : Win f' n ε G.1) (cG : Cut f n l P G) (hG' : Win f' n ε G'.1)
      (cG' : Cut f n l P G') : CovBounds (δ / 12) V T η R
        (gCov (matG f n l P G) 0 (matG f n l P G') 0) G.1 G.2 G'.1 G'.2 :=
    h1 l hl hl2 P _ _ _ _ hG hG' cG.good cG'.good
  -- the mean covariance with the references
  have mc (G : ℝ × ℝ) (hG : Win f' n ε G.1) (cG : Cut f n l P G) :
      |gCov (comG f f' T K n l P) 0 (matG f n l P G) 0 - 2 / 3 * V| ≤ δ / 6 * V := by
    rw [comG, cov_meanM]
    refine (avg_one (e := δ / 12 * V) (B := 2 * V) hK0 (by positivity) (by positivity)
      (p := fun k => |1 / G.1 - 1 / (refG f' T n k).1| < T) ?_ ?_ ?_).trans ?_
    · intro k _ k' _ h2 h3
      rw [e1, abs_lt] at h2 h3
      by_contra hne
      have h4 : (1:ℝ) ≤ |(k:ℝ) - k'| := by
        have : (1:ℤ) ≤ |(k:ℤ) - k'| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
        exact_mod_cast this
      have h5 : |2 * T * ((k:ℝ) - k')| < 2 * T := by
        rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      rw [abs_mul, abs_of_pos (by positivity)] at h5
      nlinarith
    · intro k hk _
      have := cb _ _ (hw k hk) (hP k hk) hG cG
      have hu := this.up; have hlo := this.low
      have : δ * V ≤ V := mul_le_of_le_one_left hV.le hδ1
      rw [abs_le]; constructor <;> linarith
    · intro k hk h2
      exact (cb _ _ (hw k hk) (hP k hk) hG cG).far (not_lt.mp h2)
    · calc δ / 12 * V + 2 * V / K = (δ / 12 + 2 / K) * V := by ring
        _ ≤ _ := by gcongr; linarith
  refine ⟨?_, fun G hG cG => ?_⟩
  · have := (cen_close (A := matG f n l P (refG f' T n 0)) (A' := matG f n l P (refG f' T n 0)) hK0
      (mc _ (hw 0 hK0) (hP 0 hK0)) (mc _ (hw 0 hK0) (hP 0 hK0))
      fun k hk => mc _ (hw k hk) (hP k hk)).2
    have h3 := (abs_le.mp this).2
    have : δ * V ≤ V := mul_le_of_le_one_left hV.le hδ1
    change gVar (comG f f' T K n l P) 0 - _ ≤ _ at h3
    linarith
  · have key (G' : ℝ × ℝ) (hG' : Win f' n ε G'.1) (cG' : Cut f n l P G') :=
      (cen_close (A := matG f n l P G) (A' := matG f n l P G') hK0 (mc G hG cG) (mc G' hG' cG')
        fun k hk => mc _ (hw k hk) (hP k hk)).1
    refine ⟨?_, fun G' hG' cG' hT' => ?_⟩
    · have h2 := key G hG cG
      have h3 := cb G G hG cG hG cG
      have h4 := h3.up
      have h5 := h3.near fun x _ => by
        rw [LineFormula.phase, sub_self, abs_zero]; exact hη.le
      change |gVar (matG f n l P G - comG f f' T K n l P) 0 - _| ≤ _ at h2
      obtain ⟨h6, h7⟩ := abs_le.mp h2
      rw [abs_le]; constructor <;> linarith
    · obtain ⟨h2, h3⟩ := abs_le.mp (key G' hG' cG')
      obtain ⟨h4, h5⟩ := abs_le.mp ((cb G G' hG cG hG' cG').far hT')
      change _ ≤ gCov (matG f n l P G - comG f f' T K n l P) 0
        (matG f n l P G' - comG f f' T K n l P) 0 - _ at h2
      change gCov (matG f n l P G - comG f f' T K n l P) 0
        (matG f n l P G' - comG f f' T K n l P) 0 - _ ≤ _ at h3
      rw [abs_le]; constructor <;> linarith

/-- The norms. -/
theorem model_op {n : ℕ} (hn : 0 < n) {l T : ℝ} {K : ℕ} (hK : 0 < K) {P : Finset ℝ}
    (hP : ∀ k < K, Cut f n l P (refG f' T n k)) {G : ℝ × ℝ} (hG : Cut f n l P G) :
    (matG f n l P G - comG f f' T K n l P).IsSymm ∧ (comG f f' T K n l P).IsSymm ∧
    OpBound (matG f n l P G - comG f f' T K n l P) (2 * ((1 + √(∫ t, f' t ^ 2)) / n)) ∧
    OpBound (comG f f' T K n l P) ((1 + √(∫ t, f' t ^ 2)) / n) := by
  have hp : IsProbabilityMeasure (dlaw f) := (weak hΩ hf).isProbability
  have hc : (0:ℝ) < K := by exact_mod_cast hK
  set q := (1 + √(∫ t, f' t ^ 2)) / (n:ℝ)
  have hq : 0 ≤ q := by positivity
  have op (G : ℝ × ℝ) (hG : Cut f n l P G) : OpBound (matG f n l P G) q :=
    Fam.gA_op (dlaw f) n hG.good hq (fam_load hΩ hf hG.1 hn)
  have sy (G : ℝ × ℝ) : (matG f n l P G).IsSymm := Fam.gA_symm _ _ _ _
  have s2 : (comG f f' T K n l P).IsSymm := by
    rw [comG, meanM, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum,
      Finset.sum_congr rfl fun k _ => (sy (refG f' T n k)).eq]
  have o2 : OpBound (comG f f' T K n l P) q := by
    have := Maxima.opBound_smul (opBound_sum (I := Finset.range K)
      (A := fun k => matG f n l P (refG f' T n k)) fun k hk =>
        op _ (hP k (Finset.mem_range.mp hk))) ((K:ℝ)⁻¹)
    rw [Finset.card_range, abs_of_pos (inv_pos.mpr hc), ← mul_assoc, inv_mul_cancel₀ hc.ne',
      one_mul] at this
    exact this
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_sub, sy, s2], s2, ?_, o2⟩
  have := opBound_smul_add (op G hG) (Maxima.opBound_smul o2 (-1))
  rw [neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul, ← two_mul] at this
  exact this

end LineH1
end OracleCount.RegularSecond
