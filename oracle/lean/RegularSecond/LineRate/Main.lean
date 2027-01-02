module
public import RegularSecond.LineRate.Uniform
public import RegularSecond.LineRate.Far

/-! # Near ties are neighbours for moving menus and tolerances

Theorem 1 of `regular-exact-line.md` on the line and half-line.
The remainder is polynomial, and the bound uses outer measure even
for an arbitrary deterministic family of grids. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap
open Noise

variable {f f' : ℝ → ℝ} {Ω : Set ℝ}

/-- Two grids at least ε apart both within η gap scales of hindsight. -/
def gridTie (𝒢 : Set (ℝ × ℝ)) (f f' : ℝ → ℝ) (n : ℕ) (η ε : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ G ∈ 𝒢, ∃ G' ∈ 𝒢, ε ≤ gridDist G G' ∧
    loss f G.1 G.2 X ≤ bestLoss 𝒢 f X + η * gapScale f' n ∧
    loss f G'.1 G'.2 X ≤ bestLoss 𝒢 f X + η * gapScale f' n}

/-- Uniform in the menu as well as in ε and η. A single grid in a fixed
relative neighbourhood of m₀ suffices. -/
theorem uniform_gap_window (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ 𝒢 : Set (ℝ × ℝ), (∀ G ∈ 𝒢, OracleCount.RegularSecond.Fits Ω G.1 G.2) →
    (∃ G ∈ 𝒢, |1 / G.1 / lineCount f' n - 1| ≤ δ) →
    ∀ η ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Icc ((n:ℝ)^(-(1/8):ℝ)) (1/2),
    sampleLaw f n (gridTie 𝒢 f f' n η ε) ≤
      ENNReal.ofReal (C * (η / ε + (n:ℝ)^(-(1/400):ℝ))) := by
  obtain ⟨K,hK,κ,hκ,_,hnear⟩ := uniform_near_tie hΩ hf
  obtain ⟨c,hc,δ,hδ,R,hR,hfar⟩ := uniform_far_grids hΩ hf hκ
  refine ⟨R + K,by positivity,δ,hδ,?_⟩
  filter_upwards [hnear,hfar,big_ev hΩ hf (le_refl 1),
    (hf.count_tendsto hΩ).eventually_ge_atTop ((2/c)^2)] with
    n hnear' hfar' ⟨x,hb⟩ m2 𝒢 hfit hgrid η hη ε hε
  obtain ⟨D,hDc,hD,hae⟩ := countable_search (line_weak hΩ hf) 𝒢
  have hpos : ∀ G ∈ 𝒢, 0 < G.1 := fun G hG => (hfit G hG).1
  set m := lineCount f' n
  have m0 := hb.m0
  have hn := hb.n0
  have hl := hb.log1
  have hη0 := hη.1
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε.1
  have hs : 0 < √m := by positivity
  have hθ : 0 < η * gapScale f' n := by unfold gapScale; positivity
  have hsc : 2 * (η * gapScale f' n) ≤ c * (m / n) := by
    have e1 : 2 / c ≤ √m := by
      rw [← sqrt_sq (show 0 ≤ 2 / c by positivity)]; exact sqrt_le_sqrt m2
    have e2 : gapScale f' n ≤ √m / n := by
      unfold gapScale
      exact div_le_div_of_nonneg_left hs.le hn (le_mul_of_one_le_right hn.le (one_le_sqrt.2 hl))
    rw [div_le_iff₀ hc] at e1
    have e3 : 0 ≤ gapScale f' n := by unfold gapScale; positivity
    calc _ ≤ 2 * (1 * (√m / n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hη.2 e2 e3 zero_le_one) zero_le_two
      _ = 2 * √m / n := by ring
      _ ≤ √m * c * √m / n := by gcongr
      _ = c * (√m * √m / n) := by ring
      _ = _ := by rw [mul_self_sqrt m0.le]
  refine (tie_split_of hpos hD ((hae n).mono fun X hX G hG => hX G hG (hpos G hG))
    (κ := κ) (m := m) hθ hε0 hsc).trans ?_
  have h5 := hnear' η hη0 ε hε (nrm '' {H | H ∈ D ∧ |1 / H.1 - m| ≤ κ * m})
    ((hDc.mono (sep_subset _ _)).image _) (by
      rintro _ ⟨H, ⟨_, h⟩, rfl⟩
      exact ⟨h, Int.fract_nonneg _, Int.fract_lt_one _⟩)
  refine (add_le_add (hfar' 𝒢 hfit hgrid) h5).trans ?_
  have hu : (n:ℝ)^(1/400:ℝ) ≤ m := by
    rw [hb.pow,← rpow_natCast_mul hb.x0.le]
    refine le_trans ?_ hb.m1
    conv_rhs => rw [← rpow_one x]
    exact rpow_le_rpow_of_exponent_le hb.x1 (by norm_num)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul R K,rpow_neg hn.le]
  refine add_le_add ?_ le_rfl
  rw [div_eq_mul_inv R]
  exact mul_le_mul_of_nonneg_left
    ((inv_anti₀ (by positivity) hu).trans (le_add_of_nonneg_left (by positivity))) hR.le

/-- Theorem 1. Uniformity in both tolerances for arbitrary moving menus
with a deterministic first-order reference grid. -/
theorem uniform_gap (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') :
    ∃ C > (0:ℝ), ∀ 𝒢 : ℕ → Set (ℝ × ℝ),
    (∀ᶠ n in atTop, ∀ G ∈ 𝒢 n, OracleCount.RegularSecond.Fits Ω G.1 G.2) →
    (∃ r : ℕ → ℝ × ℝ, (∀ᶠ n in atTop, r n ∈ 𝒢 n) ∧
      Tendsto (fun n => 1 / (r n).1 / lineCount f' n) atTop (𝓝 1)) →
    ∀ᶠ n : ℕ in atTop, ∀ η ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Icc ((n:ℝ)^(-(1/8):ℝ)) (1/2),
    sampleLaw f n (gridTie (𝒢 n) f f' n η ε) ≤
      ENNReal.ofReal (C * (η / ε + (n:ℝ)^(-(1/400):ℝ))) := by
  obtain ⟨C,hC,δ,hδ,hw⟩ := uniform_gap_window hΩ hf
  refine ⟨C,hC,fun 𝒢 hfit ⟨r,hr,ht⟩ => ?_⟩
  filter_upwards [hw,hfit,hr,ht.eventually (Metric.ball_mem_nhds _ hδ)] with
    n hn hf' hr' hd
  rw [Real.dist_eq] at hd
  exact hn _ hf' ⟨r n,hr',hd.le⟩

/-- The three standard line families, uniformly in n and both tolerances. -/
theorem gap_line_rate (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f f') :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ 𝒢 ∈ lineFamilies Ω,
    ∀ η ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Icc ((n:ℝ)^(-(1/8):ℝ)) (1/2),
    sampleLaw f n (gridTie 𝒢 f f' n η ε) ≤
      ENNReal.ofReal (C * (η / ε + (n:ℝ)^(-(1/400):ℝ))) := by
  obtain ⟨C,hC,δ,hδ,hw⟩ := uniform_gap_window hΩ hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hw,(hf.count_tendsto hΩ).eventually_ge_atTop (1/δ)] with n hn hm 𝒢 h𝒢
  set m := lineCount f' n
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hc : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  refine hn 𝒢 (fun G hG => fits_of_mem h𝒢 hG) ⟨_,nat_mem h𝒢 hc,?_⟩
  change |1 / (1 / (⌈m⌉₊:ℝ)) / m - 1| ≤ δ
  rw [one_div_one_div,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ hm0,div_le_iff₀ hm0]
  rw [div_le_iff₀ hδ] at hm
  constructor <;> nlinarith [Nat.le_ceil m,Nat.ceil_lt_add_one hm0.le]

end OracleCount.RegularSecond.LineGap
