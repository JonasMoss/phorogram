module

public import RegularSecond.LineFormula.Heavy
public import RegularSecond.LineFormula.Equid
public import RegularSecond.LineFormula.Value

/-! # Covariances in the window

For grids with 1/h near m₀ the Gaussian statistics have variance at most about $V=2\|f\|^2m_0/n^2$.
The covariance is about 2V/3 when the numbers of bins per unit length differ by a large constant, and
almost V when the phase is small. All this is uniform in the origins. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond
open LineFormula Upper

variable {f f' : ℝ → ℝ} {Ω : Set ℝ} {𝒢 : Set (ℝ × ℝ)} {h a : ℝ} {n : ℕ}

/-- $V=2\|f\|^2m_0/n^2$ -/
def LineFormula.varV (f f' : ℝ → ℝ) (n : ℕ) : ℝ := 2 * (∫ x, f x ^ 2) * lineCount f' n / n ^ 2

/-- h is in the window. -/
def LineFormula.Win (f' : ℝ → ℝ) (n : ℕ) (ε h : ℝ) : Prop :=
  0 < h ∧ |1 / h - lineCount f' n| ≤ ε * lineCount f' n

/-- The arithmetic behind `covs`. -/
theorem LineFormula.cov_alg {u Q d ε δ y o c : ℝ} (hu0 : 0 < u) (hQ : 0 < Q) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd8 : d * 8 = δ * Q) (hε0 : 0 < ε) (hε2 : ε ≤ δ / 16) (y1 : 1 - ε ≤ y) (y2 : y ≤ 1 + ε)
    (ho0 : 0 ≤ o) (up : c ≤ u * (y * o)) (lo : u * (y * (o - d)) ≤ c) :
    (o ≤ Q + d → c ≤ (1 + δ) * (u * Q)) ∧
    (|o - 2 / 3 * Q| ≤ d → |c - 2 / 3 * (u * Q)| ≤ δ * (u * Q)) ∧
    (Q - d ≤ o → (1 - δ) * (u * Q) ≤ c) := by
  have hd0 : 0 < d := by have := mul_pos hδ hQ; linarith
  have hdQ : d ≤ Q / 8 := by have := mul_le_mul_of_nonneg_right hδ1 hQ.le; linarith
  have hεQ : ε * Q ≤ d / 2 := by have := mul_le_mul_of_nonneg_right hε2 hQ.le; linarith
  have hεd : ε * d ≤ d / 16 := by
    have : ε ≤ 1 / 16 := by linarith
    have := mul_le_mul_of_nonneg_right this hd0.le; linarith
  have hy0 : 0 < y := by linarith
  refine ⟨fun h1 => ?_, fun h3 => ?_, fun h4 => ?_⟩
  · refine up.trans ?_
    rw [show (1 + δ) * (u * Q) = u * ((1 + δ) * Q) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hu0.le
    calc y * o ≤ (1 + ε) * (Q + d) := by gcongr
      _ = Q + d + ε * Q + ε * d := by ring
      _ ≤ Q + δ * Q := by linarith
      _ = _ := by ring
  · obtain ⟨h4, h5⟩ := abs_le.mp h3
    have k1 : u * (2 / 3 * Q - δ * Q) ≤ u * (y * (o - d)) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0.le
      have : (1 - ε) * (o - d) ≤ y * (o - d) := mul_le_mul_of_nonneg_right y1 (by linarith)
      have h6 : (1 - ε) * (2 / 3 * Q - 2 * d) ≤ (1 - ε) * (o - d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h7 : (1 - ε) * (2 / 3 * Q - 2 * d) = 2 / 3 * Q - 2 * d - 2 / 3 * (ε * Q) + 2 * (ε * d) := by
        ring
      have : 0 < ε * d := by positivity
      linarith
    have k2 : u * (y * o) ≤ u * (2 / 3 * Q + δ * Q) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0.le
      calc y * o ≤ (1 + ε) * (2 / 3 * Q + d) := by gcongr; linarith
        _ = 2 / 3 * Q + d + 2 / 3 * (ε * Q) + ε * d := by ring
        _ ≤ _ := by linarith
    rw [mul_sub] at k1
    rw [mul_add] at k2
    have e1 : u * (2 / 3 * Q) = 2 / 3 * (u * Q) := by ring
    have e2 : u * (δ * Q) = δ * (u * Q) := by ring
    rw [e1, e2] at k1 k2
    rw [abs_le]; constructor <;> linarith
  · refine le_trans ?_ lo
    rw [show (1 - δ) * (u * Q) = u * ((1 - δ) * Q) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hu0.le
    have h6 : 0 ≤ Q - d - d := by linarith
    calc (1 - δ) * Q = Q - 8 * d := by linarith
      _ ≤ (1 - ε) * (Q - d - d) := by
          have : (1 - ε) * (Q - d - d) = Q - d - d - ε * Q + 2 * (ε * d) := by ring
          have : 0 < ε * d := by positivity
          linarith
      _ ≤ y * (o - d) := by gcongr

/-- What the next theorem says about a covariance c. -/
structure LineFormula.CovBounds (δ V T η R c h a h' a' : ℝ) : Prop where
  up : c ≤ (1 + δ) * V
  low : -(δ * V) ≤ c
  far : T ≤ |1 / h' - 1 / h| → |c - 2 / 3 * V| ≤ δ * V
  near : (∀ x ∈ Icc (-R) R, |phase h a h' a' x| ≤ η) → (1 - δ) * V ≤ c

namespace LineH1
variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f')
include hf

include hΩ in
theorem varV_pos (hn : 0 < n) : 0 < varV f f' n := by
  have := sq_pos hf
  have := count_pos hΩ hf hn
  have : (0:ℝ) < n := by exact_mod_cast hn
  unfold varV; positivity

/-- V is the square of the scale without the logarithm. -/
theorem scale_eq (hn : 0 < n) (hb : 1 < lineCount f' n) :
    lineScale f f' n = √(varV f f' n / 2) * √(log (lineCount f' n)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq := (sq_pos hf).le
  have hb0 : 0 < lineCount f' n := by linarith
  rw [lineScale, varV, sqrt_mul hb0.le]
  have : 2 * (∫ x, f x ^ 2) * lineCount f' n / n ^ 2 / 2 =
      (∫ x, f x ^ 2) * lineCount f' n / n ^ 2 := by ring
  rw [this, sqrt_div (by positivity), sqrt_mul hq, sqrt_sq hn'.le]
  ring

include hΩ

theorem light_small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 0 < l →
    l ≤ lineCount f' n * √(lineCount f' n) → l * (2 * lineCount f' n) / n ≤ δ := by
  have hb := count_tendsto hΩ hf
  have hA := slope_pos hΩ hf
  set A := ∫ x, f' x ^ 2
  filter_upwards [(tendsto_sqrt_atTop.comp hb).eventually_ge_atTop (A / (3 * δ)),
    hb.eventually_ge_atTop 1, eventually_gt_atTop 0] with n h1 h2 h3 l hl hl2
  have hn' : (0:ℝ) < n := by exact_mod_cast h3
  have hc := count_cube hΩ hf n
  change _ = A * n / 6 at hc
  simp only [Function.comp] at h1
  set b := lineCount f' n
  have hs : √b ^ 2 = b := sq_sqrt (by linarith)
  have hs0 : 0 < √b := sqrt_pos.mpr (by linarith)
  rw [div_le_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ hn']
  have e : (n:ℝ) = 6 * b ^ 3 / A := by rw [hc]; field_simp
  calc l * (2 * b) ≤ b * √b * (2 * b) := by gcongr
    _ = 2 * b ^ 2 * √b := by ring
    _ ≤ δ * n := by
        rw [e]
        have h4 : A * √b ≤ 3 * δ * b := by
          calc A * √b ≤ (√b * (3 * δ)) * √b := by gcongr
            _ = 3 * δ * √b ^ 2 := by ring
            _ = _ := by rw [hs]
        have h5 : δ * (6 * b ^ 3 / A) = 2 * b ^ 2 * (3 * δ * b / A) := by field_simp; ring
        rw [h5]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ hA, mul_comm]; exact h4

/-- **All covariances in the window.** -/
theorem covs {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ ε > (0:ℝ), ε ≤ 1 / 4 ∧ ∃ T > (0:ℝ),
    ∃ η > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 0 < l →
    l ≤ lineCount f' n * √(lineCount f' n) → ∀ h a h' a', Win f' n ε h → Win f' n ε h' →
    CovBounds δ (varV f f' n) T η R
      ((gridFam f n l h a).cov (dlaw f) n (gridFam f n l h' a')) h a h' a' := by
  have hw := weak hΩ hf
  have hQ := sq_pos hf
  set Q := ∫ x, f x ^ 2 with hQd
  set d := δ * Q / 8 with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨h₀, h0, h1, T, hT, η, hη, R, hR, H⟩ := overlaps hw hd0
  set ε := min (h₀ / 4) (δ / 16) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ h₀ / 4 := min_le_left _ _
  have hε2 : ε ≤ δ / 16 := min_le_right _ _
  refine ⟨ε, hε0, by linarith, T, hT, η, hη, R, hR, ?_⟩
  filter_upwards [light_small hΩ hf hd0, eventually_gt_atTop 0,
    (count_tendsto hΩ hf).eventually_ge_atTop (2 / h₀)] with n h2 hn hbn l hl hl2 h a h' a' hh hh'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hb0 := count_pos hΩ hf hn
  set b := lineCount f' n
  obtain ⟨hh0, hh1⟩ := hh
  obtain ⟨hh0', hh1'⟩ := hh'
  obtain ⟨a1, a2⟩ := abs_le.mp hh1
  obtain ⟨a3, a4⟩ := abs_le.mp hh1'
  have hsm : h ≤ h₀ := by
    have : 1 / h₀ ≤ 1 / h := by
      have : 2 / h₀ = 2 * (1 / h₀) := by ring
      nlinarith
    exact (one_div_le_one_div h0 hh0).mp this
  have hclose : |h' - h| ≤ h₀ * h := by
    have e : h' - h = h * (h' * (1 / h - 1 / h')) := by field_simp
    have e2 : |1 / h - 1 / h'| ≤ 2 * ε * b := by rw [abs_le]; constructor <;> linarith
    have e3 : h' * (b / 2) ≤ 1 := by
      have : b / 2 ≤ 1 / h' := by nlinarith
      calc h' * (b / 2) ≤ h' * (1 / h') := by gcongr
        _ = 1 := by field_simp
    rw [e, abs_mul, abs_of_pos hh0, mul_comm, abs_mul, abs_of_pos hh0']
    refine mul_le_mul_of_nonneg_right ?_ hh0.le
    calc h' * |1 / h - 1 / h'| ≤ h' * (2 * ε * b) := by gcongr
      _ = 4 * ε * (h' * (b / 2)) := by ring
      _ ≤ 4 * ε * 1 := by gcongr
      _ ≤ h₀ := by linarith
  obtain ⟨H1, H2, H3⟩ := H h a h' a' hh0 hsm hh0' hclose
  obtain ⟨c1, c2⟩ := gridFam_cov (a := a) (a' := a') hw hh0 hh0' hn hl
  set c := (gridFam f n l h a).cov (dlaw f) n (gridFam f n l h' a')
  set o := ovl f h a h' a' / h
  have hr : l / (n * h) ≤ d := by
    refine le_trans ?_ (h2 l hl hl2)
    have : 1 / h ≤ 2 * b := by nlinarith
    calc l / (n * h) = l * (1 / h) / n := by field_simp
      _ ≤ _ := by gcongr
  have ho0 : 0 ≤ o := div_nonneg (integral_nonneg fun x =>
    mul_nonneg (hw.nonneg x) (pieceMass_mem hw _).1) hh0.le
  -- normalise
  obtain ⟨y, hy⟩ : ∃ y, 1 / h' = y * b := ⟨1 / h' / b, by field_simp⟩
  have y1 : 1 - ε ≤ y := by
    have : (1 - ε) * b ≤ y * b := by rw [← hy]; linarith
    exact le_of_mul_le_mul_right this hb0
  have y2 : y ≤ 1 + ε := by
    have : y * b ≤ (1 + ε) * b := by rw [← hy]; linarith
    exact le_of_mul_le_mul_right this hb0
  set u := 2 * b / (n:ℝ) ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have eV : varV f f' n = u * Q := by simp only [varV, hu]; ring
  have ec : 2 / ((n:ℝ) ^ 2 * h') = u * y := by
    calc _ = 2 / (n:ℝ) ^ 2 * (1 / h') := by field_simp
      _ = _ := by rw [hy, hu]; ring
  rw [ec] at c1 c2
  rw [eV]
  have hd8 : d * 8 = δ * Q := by rw [hd]; ring
  have hy0 : 0 < y := by linarith
  have up : c ≤ u * (y * o) := by linarith
  have lo : u * (y * (o - d)) ≤ c := by
    refine le_trans ?_ c2
    rw [mul_assoc]
    gcongr
  obtain ⟨k1, k2, k3⟩ := cov_alg hu0 hQ hδ hδ1 hd8 hε0 hε2 y1 y2 ho0 up lo
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg
    fun j _ => mul_nonneg (mul_nonneg (by change (0:ℝ) ≤ 1 / (n ^ 2 * h); positivity)
      (by change (0:ℝ) ≤ 1 / (n ^ 2 * h'); positivity)) (sq_nonneg _))
  exact ⟨k1 H1, le_trans (neg_nonpos.mpr (by positivity)) hc0, fun h3 => k2 (H2 h3), fun h3 => k3 (H3 h3)⟩

/-- The ends of the heavy bins are cut points, and the size of the entries. -/
theorem fam_load {l : ℝ} (hh : 0 < h) (hn : 0 < n) :
    ∀ j ∈ (gridFam f n l h a).J, n * (gridFam f n l h a).c j *
      (dlaw f).real ((gridFam f n l h a).ivl j) ≤ (1 + √(∫ t, f' t ^ 2)) / n := by
  intro j _
  have hw := weak hΩ hf
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set B := 1 + √(∫ t, f' t ^ 2)
  have h1 : (dlaw f).real (cell h a j) ≤ h * B := by
    rw [dlaw_real_weak hw (measurableSet_cell h a j)]
    calc _ ≤ ∫ _ in cell h a j, B := setIntegral_mono hf.integrable.integrableOn
          (integrableOn_const (volume_cell_ne_top j)) fun x => le_bound hΩ hf x
      _ = _ := setIntegral_const_cell hh _ _
  change n * (1 / (n ^ 2 * h)) * (dlaw f).real (cell h a j) ≤ _
  calc _ ≤ n * (1 / (n ^ 2 * h)) * (h * B) := by gcongr
    _ = _ := by field_simp

/-- **The Gaussian covariances.** -/
theorem gauss_covs {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ ε > (0:ℝ), ε ≤ 1 / 4 ∧ ∃ T > (0:ℝ),
    ∃ η > (0:ℝ), ∃ R > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, 0 < l →
    l ≤ lineCount f' n * √(lineCount f' n) → ∀ P : Finset ℝ, ∀ h a h' a', Win f' n ε h →
    Win f' n ε h' → (gridFam f n l h a).Good P → (gridFam f n l h' a').Good P →
    CovBounds δ (varV f f' n) T η R (gCov ((gridFam f n l h a).gA (dlaw f) P n) 0
      ((gridFam f n l h' a').gA (dlaw f) P n) 0) h a h' a' := by
  have hp : IsProbabilityMeasure (dlaw f) := (weak hΩ hf).isProbability
  have hQ := sq_pos hf
  obtain ⟨ε, hε, hε1, T, hT, η, hη, R, hR, H⟩ := covs hΩ hf (half_pos hδ) (by linarith)
  refine ⟨ε, hε, hε1, T, hT, η, hη, R, hR, ?_⟩
  set B := 1 + √(∫ t, f' t ^ 2) with hB
  set Q := ∫ x, f x ^ 2 with hQd
  filter_upwards [H, eventually_gt_atTop 0,
    (count_tendsto hΩ hf).eventually_ge_atTop (6 * B ^ 2 / (δ * Q))]
    with n H1 hn hb l hl hl2 P h a h' a' hh hh' g g'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := H1 l hl hl2 h a h' a' hh hh'
  have h2 := Fam.gA_cov (dlaw f) n g g' (q := B / n) (by positivity)
    (fam_load hΩ hf hh.1 hn) (fam_load hΩ hf hh'.1 hn)
  have h3 : 6 * (B / n) ^ 2 ≤ δ / 2 * varV f f' n := by
    rw [div_le_iff₀ (by positivity)] at hb
    simp only [varV]
    rw [← hQd]
    calc 6 * (B / n) ^ 2 = 6 * B ^ 2 / n ^ 2 := by ring
      _ ≤ lineCount f' n * (δ * Q) / n ^ 2 := by gcongr
      _ = _ := by ring
  obtain ⟨h4, h5⟩ := abs_le.mp h2
  have hV := varV_pos hΩ hf hn
  refine ⟨by linarith [h1.up], by linarith [h1.low], fun h6 => ?_, fun h6 => by linarith [h1.near h6]⟩
  obtain ⟨h7, h8⟩ := abs_le.mp (h1.far h6)
  rw [abs_le]; constructor <;> linarith

end LineH1
end OracleCount.RegularSecond
