module

public import TameBins.EdgeOuterCut
public import TameBins.LongMonoMain
public import TameBins.ZoneCompEvent

/-!
# The outer shell of an arm is a zone

`Slow.zone`: a dyadic shell in an interval where `f` is `Slow` is one zone. `last_far`: a best list from
a knot to infinity does not end before a stretch, on the event `Long.Tame`. The rest are numbers.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Edge.Out
open OracleCount (draw)
open FreeCuts (Knot below upto)

variable {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ} {X : Fin n → ℝ} {p : Knot} {s : List Knot}
  {x y T α β φ σ : ℝ}

/-! ## The zone -/

theorem _root_.TameBins.Edge.Slow.falls (h : Slow f I) (hx : x ∈ I) (hy : y ∈ I) (h0 : 0 < x)
    (hxy : x ≤ y) :
    f y ≤ f x := by
  have h1 := h.fall x hx y hy h0 hxy
  have h2 : 0 < y := h0.trans_le hxy
  have h3 := h.pos y hy h2
  have h4 : 0 < x ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos h0 _
  have h5 : x ^ (7 / 8 : ℝ) ≤ y ^ (7 / 8 : ℝ) := Real.rpow_le_rpow h0.le hxy (by norm_num)
  refine le_of_mul_le_mul_right (le_trans ?_ h1) h4
  gcongr

/-- The differences of `f`, on the scale of `f`. -/
theorem _root_.TameBins.Edge.Slow.diff (h : Slow f I) (hx : x ∈ I) (hy : y ∈ I) (h0 : 0 < x)
    (hxy : x ≤ y) :
    f x * (7 / 8 * ((y - x) / y)) ≤ f x - f y ∧ f x - f y ≤ f x * (9 / 8 * ((y - x) / y)) := by
  have h2 : 0 < y := h0.trans_le hxy
  have h3 := h.pos x hx h0
  have hu : x / y = 1 + -((y - x) / y) := by field_simp; ring
  have hu1 : (-1 : ℝ) ≤ -((y - x) / y) := by
    rw [neg_le_neg_iff, div_le_one h2]; linarith
  have key {r : ℝ} : (x / y) ^ r = x ^ r / y ^ r := Real.div_rpow h0.le h2.le r
  have p7 : 0 < y ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos h2 _
  have p9 : 0 < y ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos h2 _
  constructor
  · have a1 : (x / y) ^ (7 / 8 : ℝ) ≤ 1 + 7 / 8 * -((y - x) / y) := by
      rw [hu]; exact rpow_one_add_le_one_add_mul_self hu1 (by norm_num) (by norm_num)
    have a2 : f y ≤ f x * (x / y) ^ (7 / 8 : ℝ) := by
      rw [key, ← mul_div_assoc, le_div_iff₀ p7]; exact h.fall x hx y hy h0 hxy
    nlinarith [mul_le_mul_of_nonneg_left a1 h3.le]
  · have a1 : 1 + 9 / 8 * -((y - x) / y) ≤ (x / y) ^ (9 / 8 : ℝ) := by
      rw [hu]; exact one_add_mul_self_le_rpow_one_add hu1 (by norm_num)
    have a2 : f x * (x / y) ^ (9 / 8 : ℝ) ≤ f y := by
      rw [key, ← mul_div_assoc, div_le_iff₀ p9]; exact h.rise x hx y hy h0 hxy
    nlinarith [mul_le_mul_of_nonneg_left a1 h3.le]

/-- `f` falls at most by the factor `16/35` in a shell. -/
theorem _root_.TameBins.Edge.Slow.half (h : Slow f I) (hT : 0 < T) (hI : Icc T (2 * T) ⊆ I)
    (hx : x ∈ Icc T (2 * T)) :
    16 / 35 * f T ≤ f x := by
  have hT' : T ∈ I := hI ⟨le_rfl, by linarith⟩
  have h1 := h.rise T hT' x (hI hx) hT hx.1
  have h0 := hT.trans_le hx.1
  have h3 := h.pos x (hI hx) h0
  have pT : 0 < T ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos hT _
  have h4 : x ^ (9 / 8 : ℝ) ≤ 35 / 16 * T ^ (9 / 8 : ℝ) := by
    calc _ ≤ (2 * T) ^ (9 / 8 : ℝ) := Real.rpow_le_rpow h0.le hx.2 (by norm_num)
      _ = 2 ^ (9 / 8 : ℝ) * T ^ (9 / 8 : ℝ) := Real.mul_rpow (by norm_num) hT.le
      _ ≤ _ := by
        gcongr
        refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (8 : ℕ) ≠ 0)).1 ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
  have h5 : f T * T ^ (9 / 8 : ℝ) ≤ (35 / 16 * f x) * T ^ (9 / 8 : ℝ) :=
    h1.trans (by nlinarith [mul_le_mul_of_nonneg_left h4 h3.le])
  have := le_of_mul_le_mul_right h5 pT
  linarith

/-- **A dyadic shell is a zone.** -/
theorem _root_.TameBins.Edge.Slow.zone (h : Slow f I) (hT : 0 < T) (hI : Icc T (2 * T) ⊆ I) :
    Zone.IsZone f (f T) (f T / (5 * T)) T (2 * T) := by
  have hT' : T ∈ I := hI ⟨le_rfl, by linarith⟩
  have hf := h.pos T hT' hT
  refine ⟨by linarith, by positivity, fun x hx => ?_, fun x hx => h.falls hT' (hI hx) hT hx.1,
    .inr fun x hx y hy hxy => ?_⟩
  · linarith [h.half hT hI hx]
  have h0 := hT.trans_le hx.1
  have hy0 := h0.trans_le hxy
  obtain ⟨h1, h2⟩ := h.diff (hI hx) (hI hy) h0 hxy
  have h3 := h.half hT hI hx
  have h4 := h.falls hT' (hI hx) hT hx.1
  have hxy' := sub_nonneg.2 hxy
  have h3' := h.pos x (hI hx) h0
  constructor
  · refine le_trans ?_ h1
    have h5 : (y - x) / (2 * T) ≤ (y - x) / y := by gcongr; exact hy.2
    calc f T / (5 * T) * (y - x) = (16 / 35 * f T) * (7 / 8 * ((y - x) / (2 * T))) := by
          field_simp; ring
      _ ≤ _ := by gcongr
  · refine h2.trans ?_
    have h5 : (y - x) / y ≤ (y - x) / T := by gcongr; exact hy.1
    have h6 : 0 ≤ (y - x) / T := by positivity
    calc f x * (9 / 8 * ((y - x) / y)) ≤ f T * (9 / 8 * ((y - x) / T)) := by gcongr
      _ ≤ f T * (8 / 5 * ((y - x) / T)) := by
        gcongr f T * (?_ * _); norm_num
      _ = _ := by field_simp

/-! ## The last bin -/

/-- **A best list to infinity does not end before a stretch.** -/
theorem last_far (hf : Density f) (hn : 0 < n) (hm : Long.MonoStretch f I α β φ σ)
    (hd : AntitoneOn f I) (hw : Long.Tame f n I α β (1 / 2) (draw n X))
    (hs : Opt (mass f n) I X p none s) : ∃ z ∈ s, α < z.1 := by
  by_contra! hc
  obtain ⟨u, y, rfl⟩ : ∃ u y, s = u ++ [y] := by
    obtain ⟨v, rfl⟩ := hs.1.cons
    exact ⟨_, _, (List.dropLast_append_getLast (by simp)).symm⟩
  obtain ⟨h1, h2⟩ := Long.mid_mem hm.lt
  have hy := hs.1.mem y (by simp)
  have hyα := hc y (by simp)
  set q : Knot := (Long.mid α β, below X (Long.mid α β)) with hq
  have hyq : y.1 < q.1 := hyα.trans_lt h1
  have hqI : q ∈ Gap.knots I X := ⟨hm.sub ⟨h1.le, h2.le⟩, le_rfl, FreeCuts.below_le_upto X _⟩
  have h3 : IsPart I X y none [y, q] := by
    refine ⟨List.isChain_cons_cons.2 ⟨⟨hyq, Gap.knots_mono I X y hy q hqI hyq⟩, by simp⟩, rfl,
      by simp, fun z hz => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    exacts [hy, hqI]
  have h4 := hs.2 _ (isPart_append.2 ⟨(isPart_append.1 hs.1).1, h3⟩)
  rw [total_append y [q] u] at h4
  have h5 := hw.last hm hf (by norm_num) (by norm_num) hd hy.2 hy.1 hyα
  rw [← mass_sub hf] at h5
  have h6 : 0 < Long.room α β σ := by
    have := sub_pos.2 hm.lt
    have := hm.slope_pos
    unfold Long.room; positivity
  have h7 : 0 < 2 * (1 - (1 / 2 : ℝ) ^ 2) * ((n : ℝ) ^ 2 * Long.room α β σ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ 2 := by norm_num
    positivity
  simp only [total, price, add_zero, hq] at h4
  change ((below X (Long.mid α β) : ℝ) - y.2) * ((below X (Long.mid α β) - y.2) - _) / _ + _ ≤ 0 at h5
  linarith

/-! ## Numbers -/

/-- The unit for `n = y^48` observations. -/
theorem unit_pow {y : ℝ} (hy : 0 < y) (hn : (n : ℝ) = y ^ 48) (hφ : 0 < φ) (hσ : 0 < σ) :
    Zone.unit n φ σ = Zone.unit 1 φ σ / y ^ 16 := by
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [Nat.cast_zero] at hn; have : 0 < y ^ 48 := by positivity
      linarith
    · exact h
  have h1 := Zone.unit_pos hn0 hφ hσ
  have h2 := Zone.unit_pos one_pos hφ hσ
  have h3 := Zone.unit_cube hn0 hφ hσ
  have h4 := Zone.unit_cube one_pos hφ hσ
  refine (pow_left_inj₀ h1.le (by positivity) three_ne_zero).1 ?_
  have h5 : ((n : ℝ) * σ ^ 2) * Zone.unit n φ σ ^ 3 =
      (n * σ ^ 2) * (Zone.unit 1 φ σ / y ^ 16) ^ 3 := by
    rw [h3, hn]; push_cast at h4; field_simp; linarith
  exact mul_left_cancel₀ (by positivity) h5

/-- The rates for `y = n^(1/48)`, where `h = y^(-14)` is the length of a stretch. -/
theorem outer_rates {A C c φ δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) : ∀ᶠ y : ℝ in atTop,
    C * (1 + y ^ 14 / φ) * Real.exp (-(c * y)) ≤ δ / y ^ 48 ∧
      8 + A * (1 + y ^ 2) * y ^ 34 ≤ δ * y ^ 48 := by
  have h0 (k : ℕ) : Tendsto (fun y : ℝ => y ^ k * Real.exp (-(c * y))) atTop (𝓝 0) := by
    simpa only [neg_mul, Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) c hc
  have h1 : Tendsto (fun y : ℝ => C * (y ^ 48 * Real.exp (-(c * y))) +
      C / φ * (y ^ 62 * Real.exp (-(c * y)))) atTop (𝓝 0) := by
    simpa using ((h0 48).const_mul C).add ((h0 62).const_mul (C / φ))
  have h2 (k : ℕ) (hk : k ≠ 0) : Tendsto (fun y : ℝ => (y ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)
  have h3 : Tendsto (fun y : ℝ => 8 * (y ^ 48)⁻¹ + A * ((y ^ 14)⁻¹ + (y ^ 12)⁻¹)) atTop (𝓝 0) := by
    simpa using ((h2 48 (by norm_num)).const_mul 8).add
      (((h2 14 (by norm_num)).add (h2 12 (by norm_num))).const_mul A)
  filter_upwards [h1.eventually_le_const hδ, h3.eventually_le_const hδ, eventually_gt_atTop 0]
    with y a1 a2 hy
  constructor
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) a1
    ring
  · have := mul_le_mul_of_nonneg_right a2 (show 0 ≤ y ^ 48 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp

end TameBins.Edge.Out
