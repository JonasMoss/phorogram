module
public import RegularSecond.Pilot.Unit
public import RegularSecond.Pilot.Line

/-! # The general pilot rule

See `unit_gain` and `line_gain` for the realized gains under (S).
Here we check existence of minimizers, give the unit-interval regret
in the exact units of Theorem 2, and compare with continuous hindsight. -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Pilot

variable {Ω : Set ℝ} {f v : ℝ → ℝ} {g : Family} {𝒢 : Set (ℝ × ℝ)}

/-- The pilot optimization has a solution for every sample for all large n. -/
theorem exists_pick : ∀ᶠ n : ℕ in atTop, ∀ (g : Family) (X : Fin n → ℝ), ∃ p, Picks g X p := by
  classical
  have hv : 0 < slopeEnergy (fun _ => 1) := by simp [slopeEnergy]
  filter_upwards [ceil_facts hv,near_menu hv,Noise.menu_facts] with n hc hm hp g X
  have mem (m : ℕ) : m ∈ Noise.menuF n ↔ m ∈ menu n :=
    Noise.mem_menuF.trans ⟨fun h => h.2, fun h => ⟨hp.2 m h, h⟩⟩
  have hne : (Noise.menuF n).Nonempty := ⟨_, (mem _).mpr (hm _ hc.1)⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image _ (fun m => lossAt (g n X) m X) hne
  exact ⟨p,(mem p).mp hp,fun m h => hmin m ((mem _).mpr h)⟩

/-- Theorem 2(1) on [0,1], with oₚ(n^(-5/6) √log n) regret. -/
theorem unit_regret_rate (hf : UnitH1 f v) (hg : Accurate (Icc 0 1) f v g) :
    SmallRegret f RegularSecond.scale g := by
  intro ε he
  have hv : 0 < slopeEnergy v := hf.nonuniform
  let B := √(∫ x in (0:ℝ)..1, f x ^ 2)
  let c := (slopeEnergy v/6) ^ (1/3:ℝ)
  have hB : 0 < B := norm_pos_of hf
  have hc : 0 < c := by unfold c; positivity
  refine (unit_regret hf hg (ε / (B*√c)) (by positivity)).mono ?_
  filter_upwards [ceil_facts hv,near_menu hv,Noise.menu_facts,eventually_gt_atTop 0]
    with n hc' hm hp hn X hx p h
  have hM := bestCount_pos hv hn
  have hm' : bestCount v n ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast (hp.2 _ (hm _ hc'.1)).2)
  refine (hx p h).trans (add_le_add le_rfl ?_)
  rw [RegularSecond.scale,Spline.five_sixths hv hn,unitScale,sqrt_mul hM.le]
  change ε / (B*√c) * (B * (_ * _) / (n:ℝ)) ≤ ε * ((√c)⁻¹ * _ * _)
  have ht := sqrt_le_sqrt (Real.log_le_log hM hm')
  field_simp
  gcongr

set_option maxHeartbeats 500000 in
/-- With the quarter-log moment, the same rule also matches continuous
hindsight (arbitrary widths, and free origins on ℝ) up to oₚ(γₙ). -/
theorem continuous_regret (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hs : HalfSmooth Ω v)
    (h𝒢 : 𝒢 ∈ lineFamilies Ω) (hm : LogMoment f (1/4)) (hg : Accurate Ω f v g) :
    ∀ ε > (0:ℝ), Likely f fun n X => ∀ p, Picks g X p →
      lossAt f p X ≤ bestLoss 𝒢 f X + ε * lineScale f v n := by
  intro ε he
  have hi : integerGrids ∈ lineFamilies Ω := .inr (.inr rfl)
  have h := LineFormula.integer_menu_hindsight hΩ hf hs h𝒢 hm
  have hL : Likely f fun n X =>
      leastLoss f X - bestLoss 𝒢 f X ≤ ε/2 * lineScale f v n := by
    refine likely_of_bounds fun η hη => ?_
    filter_upwards [h.eventually_le_const (mul_pos (half_pos he) hη),
      hf.scale_facts hΩ 1] with n hn hfacts
    have hγ := hfacts.2.2.2.2
    have := (hf.weak hΩ).isProbability_sample n
    have ha := (formula_line _ hΩ _ _ hf _ hi).1 n hfacts.1
    have hb := (formula_line _ hΩ _ _ hf _ h𝒢).1 n hfacts.1
    have h0 (X : Fin n → ℝ) : 0 ≤ bestLoss integerGrids f X - bestLoss 𝒢 f X := by
      rw [sub_nonneg,integer_eq]
      exact le_least (f := f) (X := X) fun m hm =>
        bestLoss_le (G := (1/(m:ℝ),0)) f X (nat_mem h𝒢 hm)
    have ht := mul_meas_ge_le_integral_of_nonneg (.of_forall h0) (ha.sub hb)
      (ε/2 * lineScale f v n)
    rw [integral_sub ha hb] at ht
    rw [div_le_iff₀ hγ] at hn
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono ?_) (le_of_mul_le_mul_left
      (ht.trans (hn.trans_eq (by ring))) (mul_pos (half_pos he) hγ)))
    intro X hx
    change ε/2 * lineScale f v n ≤ bestLoss integerGrids f X - bestLoss 𝒢 f X
    rw [integer_eq]
    exact le_of_not_ge hx
  refine ((line_regret hΩ hf hg _ (half_pos he)).and hL).mono ?_
  exact .of_forall fun _ _ hx p hp => by linarith [hx.1 p hp,hx.2]

end OracleCount.RegularSecond.Pilot
