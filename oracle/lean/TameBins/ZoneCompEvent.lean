module

public import TameBins.ZoneInterface
import Mathlib.Tactic

/-!
# Lemma 5, the numbers and the events

In a zone with `K ≥ 256` units put `H = K^(1/8)`. A side of the zone is a row of three stretches of
`H` units each. Off an event with a probability of at most
`C (1 + log⁺ (1/(φℓ))) exp (-c √H)` every best histogram has a knot in the first and in the third
stretch, and there is a cut in the second one (`side`). `hoelder` bounds the count on this event.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Zone

variable {f : ℝ → ℝ} {φ s a b : ℝ} {n : ℕ}

/-! ## Numbers -/

/-- The length of the stretches in units. -/
def few (n : ℕ) (φ s a b : ℝ) : ℝ := units n φ s a b ^ (1 / 8 : ℝ)

/-- The factor with the logarithm. -/
def logs (n : ℕ) (φ s : ℝ) : ℝ := 1 + Real.posLog (1 / (φ * unit n φ s))

theorem one_le_logs : 1 ≤ logs n φ s := le_add_of_nonneg_right Real.posLog_nonneg

/-- The numbers of a zone with many units: `ℓ` is the unit, `K` the number of units and `H` that of a
stretch, and `N = n φ ℓ`. -/
structure Numbers (n : ℕ) (φ s a b ℓ K H : ℝ) : Prop where
  unit_pos : 0 < ℓ
  length : b - a = K * ℓ
  two : 2 ≤ H
  pow : K = H ^ 8
  room : 6 * H ≤ K
  obs : K ^ 2 ≤ n * φ * ℓ
  root : K ^ (1 / 4 : ℝ) = H ^ 2

theorem IsZone.slope_le (h : IsZone f φ s a b) : s * (b - a) ≤ φ := by
  have ha := left_mem_Icc.2 h.lt.le
  have hb := right_mem_Icc.2 h.lt.le
  have h1 := h.low a ha
  have h2 := h.low b hb
  have h3 := h.top a ha
  have h4 := h.top b hb
  have h5 := h.pos
  rcases h.slope with k | k <;> linarith [(k a ha b hb h.lt.le).1]

theorem unit_cube (hn : 0 < n) (hφ : 0 < φ) (hs : 0 < s) : n * s ^ 2 * unit n φ s ^ 3 = φ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : unit n φ s ^ 3 = φ / (n * s ^ 2) := by
    rw [unit, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [h]; field_simp

theorem IsZone.numbers (h : IsZone f φ s a b) (hn : 0 < n) (hK : 256 ≤ units n φ s a b) :
    Numbers n φ s a b (unit n φ s) (units n φ s a b) (few n φ s a b) := by
  have hφ := h.pos
  have hs := h.slope_pos
  have hl := Zone.unit_pos hn hφ hs
  set K := units n φ s a b with hKd
  have hK0 : 0 ≤ K := by linarith
  have hlen : b - a = K * unit n φ s := by rw [hKd, units]; field_simp
  have hpow : K = few n φ s a b ^ 8 := by
    rw [few, ← Real.rpow_natCast, ← Real.rpow_mul hK0]; norm_num
  have hH0 : 0 ≤ few n φ s a b := Real.rpow_nonneg hK0 _
  have two : 2 ≤ few n φ s a b := by
    by_contra! hc
    have : few n φ s a b ^ 8 < 2 ^ 8 := pow_lt_pow_left₀ hc hH0 (by norm_num)
    rw [← hpow] at this; norm_num at this; linarith
  refine ⟨hl, hlen, two, hpow, ?_, ?_, ?_⟩
  · have : (2 : ℝ) ^ 7 ≤ few n φ s a b ^ 7 := pow_le_pow_left₀ (by norm_num) two 7
    rw [hpow]; nlinarith
  · have h1 := h.slope_le
    rw [hlen] at h1
    have h2 := unit_cube hn hφ hs
    set l := unit n φ s
    have h3 : (s * (K * l)) ^ 2 ≤ φ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 : φ ^ 2 = n * φ * l * (s * l) ^ 2 := by linear_combination (-φ) * h2
    have h5 : K ^ 2 * (s * l) ^ 2 ≤ n * φ * l * (s * l) ^ 2 := by rw [← h4]; linarith
    exact le_of_mul_le_mul_right h5 (by positivity)
  · rw [few, ← Real.rpow_natCast, ← Real.rpow_mul hK0]; norm_num

/-- Units for the greatest slope. -/
theorem units_eight (hn : 0 < n) (hφ : 0 < φ) (hs : 0 < s) (α β : ℝ) :
    units n φ (8 * s) α β = 4 * units n φ s α β := by
  have h1 := unit_pos hn hφ hs
  have h2 := unit_pos hn hφ (show 0 < 8 * s by positivity)
  have h3 := unit_cube hn hφ hs
  have h4 := unit_cube hn hφ (show 0 < 8 * s by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h5 : unit n φ s = 4 * unit n φ (8 * s) := by
    refine (pow_left_inj₀ h1.le (by positivity) (three_ne_zero)).1 ?_
    have : (n * s ^ 2) * unit n φ s ^ 3 = (n * s ^ 2) * (4 * unit n φ (8 * s)) ^ 3 := by
      rw [h3]; linear_combination -h4
    exact mul_left_cancel₀ (by positivity) this
  rw [units, units, h5]; field_simp

/-- Powers against the exponential of the root. -/
theorem exp_root {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 0 ≤ H →
    H ^ 16 * Real.exp (-(c * √H)) ≤ C := by
  refine ⟨(Nat.factorial 32 : ℝ) / c ^ 32, by positivity, fun H hH => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (c * √H) (by positivity) 32
  have h2 : (c * √H) ^ 32 = c ^ 32 * H ^ 16 := by
    rw [mul_pow, show 32 = 2 * 16 by norm_num, pow_mul (√H), Real.sq_sqrt hH]
  rw [h2, div_le_iff₀ (by positivity)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-! ## The third moment on a small event -/

theorem hoelder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (h0 : ∀ x, 0 ≤ Y x) (hY : MemLp Y 3 μ) {B : Set Ω} (hB : MeasurableSet B) :
    ∫ x, B.indicator Y x ^ 2 ∂μ ≤
      (∫ x, Y x ^ 3 ∂μ) ^ (2 / 3 : ℝ) * μ.real B ^ (1 / 3 : ℝ) := by
  have e (x) : B.indicator Y x ^ 2 = Y x ^ 2 * B.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ B <;> simp [hx]
  simp only [e]
  have pq : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h1 : MemLp (fun x => Y x ^ 2) (ENNReal.ofReal (3 / 2)) μ := by
    have := hY.norm_rpow_div (q := 2) (.inr two_ne_zero) ENNReal.ofNat_ne_top
    have e3 : (3 : ℝ≥0∞) / 2 = ENNReal.ofReal (3 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    rw [e3] at this
    refine (memLp_congr_ae (.of_forall fun x => ?_)).1 this
    simp
  have h2 : MemLp (B.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal 3) μ :=
    memLp_indicator_const _ hB.nullMeasurableSet _ (.inr (measure_ne_top _ _))
  refine (integral_mul_le_Lp_mul_Lq_of_nonneg pq (.of_forall fun x => sq_nonneg _)
    (.of_forall fun x => indicator_nonneg (fun _ _ => zero_le_one) _) h1 h2).trans (le_of_eq ?_)
  congr 1
  · norm_num
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (h0 x)]; norm_num
  · have : (fun x => B.indicator (fun _ => (1 : ℝ)) x ^ (3 : ℝ)) = B.indicator fun _ => 1 := by
      funext x; by_cases hx : x ∈ B <;> simp [hx]
    rw [this, integral_indicator_const _ hB, smul_eq_mul, mul_one]

/-! ## The events -/

/-- **One side of a zone.** The three stretches are `[x,x+h]`, `[x+h,x+2h]` and `[x+2h,x+3h]`, and `h` is
`H` units. -/
theorem side (hL : Long.NoLongBin) (hC : ZoneCuts) : ∃ C c K₀ : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (φ s a b : ℝ), Density f → IsZone f φ s a b →
      (law f).real (Icc a b) ≤ 1 / 2 → K₀ ≤ units n φ s a b → ∀ x h : ℝ,
      h = few n φ s a b * unit n φ s → a ≤ x → x + 3 * h ≤ b →
      ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
        (samples f n).real Bad ≤ C * logs n φ s * Real.exp (-(c * √(few n φ s a b))) ∧
        ∀ X ∉ Bad, ∀ D : Set ℝ, D.OrdConnected → Icc a b ⊆ D →
          (∃ τ, Gap.Cuts f D X a b (x + h) (x + 2 * h) τ) ∧ ∀ t, Gap.IsBest f D X t →
            Long.Hits x (x + h) t ∧ Long.Hits (x + 2 * h) (x + 3 * h) t := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := hL
  obtain ⟨C₂, c₂, K₂, hC₂, hc₂, H₂⟩ := hC
  refine ⟨2 * C₁ + C₂, min c₁ c₂, max K₂ 256, by positivity, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [H₂, eventually_gt_atTop 0] with n H₂ hn f φ s a b hf hZ hm hK x h hh hx hx'
  have := hf.prob_samples n
  have N := hZ.numbers hn ((le_max_right _ _).trans hK)
  have hφ := hZ.pos
  have hs := hZ.slope_pos
  have hl := N.unit_pos
  have hH := N.two
  set H := few n φ s a b with hHd
  have hH0 : 0 < H := by linarith
  have h0 : 0 < h := by rw [hh]; positivity
  have hu (α : ℝ) : units n φ s α (α + h) = H := by
    rw [units, hh, add_sub_cancel_left]; field_simp
  have hu2 : units n φ s (x + h) (x + 2 * h) = H := by
    rw [show x + 2 * h = x + h + h by ring]; exact hu _
  have hr : √H ≤ H ^ 3 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc H = H ^ 1 := (pow_one _).symm
      _ ≤ H ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = _ := by ring
  have hlog : 1 + Real.posLog (1 / (φ * h)) ≤ logs n φ s := by
    refine add_le_add le_rfl (Real.posLog_le_posLog
      (le_trans (by simp) (one_div_pos.2 (mul_pos hφ h0)).le) ?_)
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hh]; nlinarith [mul_pos hφ hl]
  have hL0 : 0 < logs n φ s := one_pos.trans_le one_le_logs
  set c := min c₁ c₂
  -- no long bins
  have long (α : ℝ) (h1 : a ≤ α) (h2 : α + h ≤ b) : ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
      (samples f n).real Bad ≤ C₁ * logs n φ s * Real.exp (-(c * √H)) ∧
      ∀ X ∉ Bad, ∀ D : Set ℝ, D.OrdConnected → Icc a b ⊆ D → ∀ t, Gap.IsBest f D X t →
        Long.Hits α (α + h) t := by
    have hS := hZ.stretch h1 (lt_add_of_pos_right α h0) h2
    obtain ⟨Bad, k1, k2, k3⟩ := H₁ f α (α + h) φ s hf hS n
    rw [cube_eq hn hφ hs, hu, add_sub_cancel_left] at k2
    refine ⟨Bad, k1, ?_, fun X hX D hD hI t ht => (k3 X hX).best ?_ hD
      ((Icc_subset_Icc h1 h2).trans hI) ht⟩
    · refine (ENNReal.toReal_le_of_le_ofReal ?_ k2).trans ?_
      · have := Real.posLog_nonneg (x := 1 / (φ * h)); positivity
      · gcongr
        exact min_le_left _ _
    · rw [Long.room, add_sub_cancel_left]; positivity
  obtain ⟨B₁, a1, a2, a3⟩ := long x hx (by linarith)
  obtain ⟨B₂, b1, b2, b3⟩ := long (x + 2 * h) (by linarith) (by linarith)
  obtain ⟨B₃, c1, c2, c3⟩ := H₂ f φ s a b hf hZ hm ((le_max_left _ _).trans hK) (x + h) (x + 2 * h)
    (by linarith) (by linarith) (by linarith)
  rw [hu2] at c2
  have c2' : (samples f n).real B₃ ≤ C₂ * logs n φ s * Real.exp (-(c * √H)) := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) c2).trans ?_
    have h1 : C₂ * 1 ≤ C₂ * logs n φ s := by gcongr; exact one_le_logs
    rw [mul_one] at h1
    gcongr
    exact min_le_right _ _
  refine ⟨B₁ ∪ B₂ ∪ B₃, (a1.union b1).union c1, ?_, fun X hX D hD hI => ?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _) le_rfl).trans ?_)
    linarith
  · simp only [mem_union, not_or] at hX
    refine ⟨c3 X hX.2 D hI, fun t ht => ⟨a3 X hX.1.1 D hD hI t ht, ?_⟩⟩
    have := b3 X hX.1.2 D hD hI t ht
    rwa [show x + 2 * h + h = x + 3 * h by ring] at this

end TameBins.Zone
