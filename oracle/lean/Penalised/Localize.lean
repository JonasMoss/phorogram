module
public import Penalised.ThreeKnots
import Mathlib.Tactic

/-! Three-knot localisation with explicit constants. This discharges the
deterministic input of deriv_of_peak for all sufficiently large scales. -/
open MeasureTheory Filter
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {θ p M ε r q : ℝ}

theorem tilt_price_bound (hp : 0 ≤ p) (hm : 0 < M) (hq : |q| ≤ 1/4) :
    0 ≤ p/(1-q)/M^2 ∧ 6*(p/(1-q)/M^2) ≤ 8*p/M^2 := by
  have hu := (abs_le.mp hq).2
  have hd : 0 < 1-q := by linarith
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity : 0 < M^2),
    ← mul_div_assoc,div_le_iff₀ hd]
  nlinarith

/-- Every optimum has three consecutive visits, even if there are ties.
Neither the exterior path nor the number of exterior bins is restricted. -/
theorem optimal_three_knots (hs : SmallDrift θ M ε)
    (hr : 0 < r) (hr' : r ≤ 1/32) (hbudget : 224*ε + 8*|p|/M^2 < r/2)
    {W : Path} {n : ℕ} {u K : ℝ} (hq : |q| ≤ 1/4)
    (hu : -1 ≤ u) (hn : u+12 ≤ n)
    (h : ∀ t, 1 ≤ t → t ≤ 11 → |(W (u+t)-K)/M - tent 6 t| ≤ ε)
    {l : List Bin} (hl : Tiles 0 n l)
    (he : value (θ/(1-q)) (p/(1-q)) 0 n W =
      total (cost W (θ/(1-q)) (p/(1-q)) 0) l) :
    ∃ (a x b : ℝ) (left right : List Bin),
      |a-(u+6-3/2)| ≤ r ∧ |x-(u+6)| ≤ r ∧ |b-(u+6+3/2)| ≤ r ∧
      Tiles 0 a left ∧ Tiles b n right ∧ l = left ++ [(a,x),(x,b)] ++ right := by
  have hy := recentered_eq W (θ/(1-q)) u K hs.1
  have ho := best_energy hl he hs.1 _ hy
  have h₂ := (tilt_price_bound (abs_nonneg p) hs.1 hq).2
  have h₃ : |p/(1-q)/M^2| = |p|/(1-q)/M^2 := by
    rw [abs_div,abs_div,abs_of_nonneg (sq_nonneg M),
      abs_of_pos (by linarith [(abs_le.mp hq).2] : 0 < 1-q)]
  apply three_consecutive hl hr'
  apply energy_knots (δ := 2*ε) hl ho (by linarith) (by linarith) hr hr'
    (by linarith [hs.2.1]) (by rw [h₃]; linarith)
  intro t ht ht'
  exact recentered_tube hs hq h (by linarith) (by linarith)

theorem three_knot_localization (hs : SmallDrift θ M ε)
    (hr : 0 < r) (hr' : r ≤ 1/32) (hbudget : 224*ε + 8*|p|/M^2 < r/2) :
    Localizes θ p M ε r := by
  intro W q n u K hq hu hn h
  obtain ⟨l,hl,he⟩ := attained (θ/(1-q)) (p/(1-q)) 0 n W
  obtain ⟨a,x,b,left,right,ha,hx,hb,hL,hR,he'⟩ :=
    optimal_three_knots hs hr hr' hbudget hq hu hn h hl he
  exact ⟨a,x,b,left,right,ha,hx,hb,hL,hR,by rw [← he',he]⟩

/-- A sufficient amplitude for a fixed normalised tube radius. -/
def tentScale (θ p ε r : ℝ) : ℝ :=
  max 1 (max (144*|θ|/ε) (Real.sqrt (64*p/r)))

theorem scale_bounds (hr : 0 < r) (hr' : r ≤ 1/32)
    (hε : 0 < ε) (hε' : ε ≤ r/1024) (hm : tentScale θ p ε r ≤ M) :
    SmallDrift θ M ε ∧ 224*ε + 8*p/M^2 < r/2 := by
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  obtain ⟨ha,hb⟩ := max_le_iff.mp hm₂
  have ht := (div_le_iff₀ hε).mp ha
  have hd := (div_le_iff₀ hr).mp ((Real.sqrt_le_iff.mp hb).2)
  have hc : 8*p/M^2 ≤ r/8 := by
    rw [div_le_iff₀ (by nlinarith : 0 < M^2)]
    nlinarith
  exact ⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩

theorem localizes_of_scale (hp : 0 ≤ p) (hr : 0 < r) (hr' : r ≤ 1/32)
    (hε : 0 < ε) (hε' : ε ≤ r/1024) (hm : tentScale θ p ε r ≤ M) :
    Localizes θ p M ε r := by
  obtain ⟨hs,hb⟩ := scale_bounds hr hr' hε hε' hm
  exact three_knot_localization hs hr hr' (by rwa [abs_of_nonneg hp])

theorem forcing_of_scale_signed (hr : 0 < r) (hr' : r ≤ 1/32)
    (hε : 0 < ε) (hε' : ε ≤ r/1024) (hm : tentScale θ |p| ε r ≤ M) :
    Forces θ p (peakEvent M ε r) := by
  obtain ⟨hs,hb⟩ := scale_bounds hr hr' hε hε' hm
  exact peak_forces hs hr' (three_knot_localization hs hr hr' hb)

theorem forcing_of_scale (hp : 0 ≤ p) (hr : 0 < r) (hr' : r ≤ 1/32)
    (hε : 0 < ε) (hε' : ε ≤ r/1024) (hm : tentScale θ p ε r ≤ M) :
    Forces θ p (peakEvent M ε r) :=
  peak_forces (scale_bounds hr hr' hε hε' hm).1 hr'
    (localizes_of_scale hp hr hr' hε hε' hm)

theorem deriv_of_peak_mass (hp : 0 ≤ p) (hr : 0 < r) (hr' : r ≤ 1/32)
    (hε : 0 < ε) (hε' : ε ≤ r/1024) (hm : tentScale θ p ε r ≤ M)
    (hpos : 0 < wiener.real (block 0 ⁻¹' peakEvent M ε r)) :
    ∃ c, HasDerivAt (J θ p) c 0 ∧ HasDerivAt (H θ p) c 0 :=
  common_cut_deriv θ hp ⟨_,(peak_closed M ε r).measurableSet,hpos,
    forcing_of_scale hp hr hr' hε hε' hm⟩

/-- A single Brownian assertion independent of slope and price suffices. -/
theorem deriv_of_unbounded_peaks
    (h : ∀ A : ℝ, ∃ M ≥ A, 0 < wiener.real (block 0 ⁻¹' peakEvent M (1/32768) (1/32)))
    (θ : ℝ) (hp : 0 ≤ p) :
    ∃ c, HasDerivAt (J θ p) c 0 ∧ HasDerivAt (H θ p) c 0 := by
  obtain ⟨M,hm,hpos⟩ := h (tentScale θ p (1/32768) (1/32))
  exact deriv_of_peak_mass hp (by norm_num) le_rfl (by norm_num) (by norm_num) hm hpos

end OracleCount.Penalised.Local
