module
public import RegularSecond.Pilot.Transfer
public import RegularSecond.LineFormula.Menus
public import RegularSecond.LineGap.Localize
public import RegularSecond.LineSpline.Error

/-! # Hindsight attainment by H¹ pilots on ℝ and [0,∞)

The integer search attains a gain of γₙ over the optimal deterministic
risk even if widths can vary continuously and origins can move.
No tail hypothesis is needed for this statement. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Pilot
open LineSpline

variable {Ω : Set ℝ} {f v : ℝ → ℝ} {g : Family} {𝒢 : Set (ℝ × ℝ)}

theorem integer_eq {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) :
    bestLoss integerGrids f X = leastLoss f X := by
  have : Nonempty integerGrids := ⟨⟨_,1,one_pos,rfl⟩⟩
  refine le_antisymm (le_least fun m hm =>
    bestLoss_le f X (G := (1/(m:ℝ),0)) ⟨m,hm,rfl⟩) (le_ciInf ?_)
  rintro ⟨_,m,hm,rfl⟩
  exact least_le f hm X

variable (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
include hΩ hf

theorem line_localizes : Localizes f (LineSpline.pr v) := by
  have hi : integerGrids ∈ lineFamilies Ω := .inr (.inr rfl)
  obtain ⟨c,hc,h⟩ := LineGap.far_grids hΩ hf hi (κ := 1/2) (by norm_num)
  refine ⟨c,hc,likely_of_bounds fun ε he => ?_⟩
  filter_upwards [h ε he] with n hn
  refine le_trans (measure_mono ?_) hn
  intro X hX
  change ¬ ∀ m : ℕ, 0 < m → _ → CloseTo (LineSpline.pr v) n m at hX
  push Not at hX
  obtain ⟨m,hm,hl,hfar⟩ := hX
  refine ⟨(1/(m:ℝ),0),⟨m,hm,rfl⟩,?_,?_⟩
  · rw [CloseTo,pr_count] at hfar
    simp only [one_div,inv_inv]
    linarith
  · rw [integer_eq]
    rw [pr_count] at hl
    exact hl

/-- All H¹ target densities, arbitrary same-sample pilots, all ties.
The benchmark here is hindsight over every positive integer count. -/
theorem line_regret (hg : Accurate Ω f v g) :
    SmallRegret f (lineScale f v) g := by
  have hu : 0 < slopeEnergy (LineSpline.pr v) := by rw [pr_energy]; exact hf.slope_pos hΩ
  have h := small_regret (.inr hΩ) (hf.weak hΩ) (line_sobolev hf)
    (by positivity) (hf.le_bound hΩ) hu (line_localizes hΩ hf) (sqrt_pos.mpr hf.sq_pos) hg
  have he : scale √(∫ x, f x ^ 2) (LineSpline.pr v) = lineScale f v := by
    funext n
    rw [scale,lineScale,pr_count]
  exact he ▸ h

theorem line_tracks : Tracks f (bestRisk integerGrids f) (lineScale f v)
    (lineValue integerGrids f v) := by
  have hi : integerGrids ∈ lineFamilies Ω := .inr (.inr rfl)
  have h := formula_line _ hΩ _ _ hf _ hi
  refine tracks_of_mean (hf.weak hΩ) ?_ ?_
  · intro n hn
    rw [← funext (integer_eq (n := n) f)]
    exact h.1 n hn
  · simpa only [lineGain,integer_eq] using (h.2.2.2 (.inr rfl)).1

/-- Under (S), every pilot minimizer gains (1+oₚ(1))γₙ over the best
deterministic risk in each family, with no log-moment assumption. -/
theorem line_gain (hs : HalfSmooth Ω v) (h𝒢 : 𝒢 ∈ lineFamilies Ω)
    (hg : Accurate Ω f v g) : FullGain f (bestRisk 𝒢 f) (lineScale f v) g := by
  have hi : integerGrids ∈ lineFamilies Ω := .inr (.inr rfl)
  have h := full_gain (line_regret hΩ hf hg)
    ((hf.scale_facts hΩ 1).mono fun _ h => h.2.2.2.2)
    ((line_tracks hΩ hf).one (LineFormula.menu_value_one hΩ hf hs hi))
  intro ε he
  refine (h _ (half_pos he)).mono ?_
  filter_upwards [Metric.tendsto_nhds.mp (LineFormula.integer_menu_cost hΩ hf hs h𝒢) _
    (half_pos he)] with n hn X hx m hm
  rw [Real.dist_eq,sub_zero,LineFormula.menuCost] at hn
  rw [abs_lt,sub_div] at hn
  have hp := hx m hm
  rw [abs_le,sub_div] at hp ⊢
  constructor <;> linarith

end OracleCount.RegularSecond.Pilot
