module

public import TautString.SlopePoint

/-! # Two points of the string are nearly independent

An event is local at x if for every η it agrees, up to probability η, with an event of the
observations within K n^{-1/3} of x, where K may depend on η. Events that are local at two different
points are asymptotically independent (`Localized.pair`). The event that the scaled error of the
slope at x exceeds t is local at x, for almost every x with f'(x) ≠ 0 (`error_localized`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {lo hi : ℕ → ℝ} {S : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} {x y t d : ℝ}
  {A B : (n : ℕ) → Set (Fin n → ℝ)}

/-- The events A n are close to events of windows of the order n^{-1/3} around x. -/
def Localized (f : ℝ → ℝ) (x : ℝ) (A : (n : ℕ) → Set (Fin n → ℝ)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop, ∃ R : Set (Fin n → ℝ),
    Near x (K/cube n) R ∧ (sampleLaw f n).real {X | ¬ (X ∈ A n ↔ X ∈ R)} ≤ η

theorem Near.mono {n : ℕ} {w w' : ℝ} {R : Set (Fin n → ℝ)} (h : Near x w R) (hw : w ≤ w') :
    Near x w' R := by
  refine ⟨h.1, fun X Y H => h.2 X Y fun i => (H i).imp id fun e => ?_⟩
  have hs := Icc_subset_Icc (show x-w' ≤ x-w by linarith) (show x+w ≤ x+w' by linarith)
  exact ⟨fun h' => e.1 (hs h'), fun h' => e.2 (hs h')⟩

theorem Localized.union (hf : H1Density f) (hA : Localized f x A) (hB : Localized f x B) :
    Localized f x fun n => A n ∪ B n := by
  have := hf.prob
  intro η hη
  obtain ⟨K₁, k1, h1⟩ := hA (η/2) (by positivity)
  obtain ⟨K₂, k2, h2⟩ := hB (η/2) (by positivity)
  refine ⟨max K₁ K₂, lt_max_of_lt_left k1, fun K hK => ?_⟩
  filter_upwards [h1 K ((le_max_left _ _).trans hK), h2 K ((le_max_right _ _).trans hK)]
    with n ⟨R, r1, r2⟩ ⟨T, t1, t2⟩
  refine ⟨R ∪ T, ⟨r1.1.union t1.1, fun X Y H => or_congr (r1.2 X Y H) (t1.2 X Y H)⟩, ?_⟩
  refine (measureReal_mono fun X hX => ?_).trans ((measureReal_union_le
    {X | ¬ (X ∈ A n ↔ X ∈ R)} {X | ¬ (X ∈ B n ↔ X ∈ T)}).trans (by linarith))
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact hX (or_congr h.1 h.2)

/-- The probability of a shrinking window tends to zero. -/
theorem window_mass (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (K : ℝ) :
    Tendsto (fun n => (densLaw f).real (Icc (x-K/cube n) (x+K/cube n))) atTop (𝓝 0) := by
  obtain ⟨B, hB, h⟩ := exists_mass_le hf
  have h0 : Tendsto (fun n => K/cube n) atTop (𝓝 0) := unit_tendsto K
  have h1 : Tendsto (fun n => B*(2*|K/cube n|)) atTop (𝓝 0) := by
    simpa using (h0.abs.const_mul 2).const_mul B
  refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_ h1
  have a1 := (h0.const_sub x).eventually_const_lt (show 0 < x - 0 by linarith [hx.1])
  have a2 := (h0.const_add x).eventually_lt_const (show x + 0 < 1 by linarith [hx.2])
  filter_upwards [a1, a2] with n b1 b2
  rcases le_total (x-K/cube n) (x+K/cube n) with h2 | h2
  · refine (densLaw_Icc_le hf b1.le h2 b2.le).trans ((h _ _ b1.le h2 b2.le).trans ?_)
    have := le_abs_self (K/cube n)
    gcongr; linarith
  · rcases h2.eq_or_lt with h3 | h3
    · refine (densLaw_Icc_le hf b1.le h3.ge b2.le).trans ((h _ _ b1.le h3.ge b2.le).trans ?_)
      have := le_abs_self (K/cube n)
      gcongr; linarith
    · rw [Icc_eq_empty h3.not_ge, measureReal_empty]; positivity

/-- **Events at two different points are asymptotically independent.** -/
theorem Localized.pair (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hxy : x ≠ y) (hA : Localized f x A) (hB : Localized f y B) :
    Tendsto (fun n => (sampleLaw f n).real (A n ∩ B n) -
      (sampleLaw f n).real (A n) * (sampleLaw f n).real (B n)) atTop (𝓝 0) := by
  have := hf.prob
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := min (ε/12) (1/2)
  have hη : 0 < η := by positivity
  obtain ⟨K₁, k1, h1⟩ := hA η hη
  obtain ⟨K₂, k2, h2⟩ := hB η hη
  let K := max K₁ K₂
  have hsep : ∀ᶠ n in atTop, K/cube n < |x-y|/2 :=
    (unit_tendsto K).eventually_lt_const (half_pos (abs_pos.2 (sub_ne_zero.2 hxy)))
  filter_upwards [h1 K (le_max_left _ _), h2 K (le_max_right _ _), hsep,
    (window_mass hf hx K).eventually_le_const hη, (window_mass hf hy K).eventually_le_const hη]
    with n ⟨R, r1, r2⟩ ⟨T, t1, t2⟩ a1 a2 a3
  have hd : Disjoint (Icc (x-K/cube n) (x+K/cube n)) (Icc (y-K/cube n) (y+K/cube n)) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have : |x-y| ≤ 2*(K/cube n) := abs_le.2
      ⟨by linarith [hz.1, hz.2, hz'.1, hz'.2], by linarith [hz.1, hz.2, hz'.1, hz'.2]⟩
    linarith
  have h3 := event_cov (μ := densLaw f) measurableSet_Icc measurableSet_Icc hd hη (min_le_right _ _)
    a2 a3 r1.1 t1.1 r1.2 t1.2
  set P := sampleLaw f n
  change |P.real (R ∩ T) - P.real R * P.real T| ≤ 2*η at h3
  have cmp {C D E : Set (Fin n → ℝ)} {s : ℝ} (hE : P.real E ≤ s) (h : ∀ X, X ∉ E → (X ∈ C ↔ X ∈ D)) :
      |P.real C - P.real D| ≤ s := by
    have b1 : P.real C ≤ P.real D + P.real E := (measureReal_mono fun X hX => by
      by_cases hb : X ∈ E
      · exact .inr hb
      · exact .inl ((h X hb).1 hX)).trans (measureReal_union_le _ _)
    have b2 : P.real D ≤ P.real C + P.real E := (measureReal_mono fun X hX => by
      by_cases hb : X ∈ E
      · exact .inr hb
      · exact .inl ((h X hb).2 hX)).trans (measureReal_union_le _ _)
    rw [abs_le]; constructor <;> linarith
  have c1 := cmp r2 fun X hX => not_not.1 hX
  have c2 := cmp t2 fun X hX => not_not.1 hX
  have c3 := cmp (C := A n ∩ B n) (D := R ∩ T) ((measureReal_union_le _ _).trans (add_le_add r2 t2))
    fun X hX => by
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hX
      exact and_congr hX.1 hX.2
  have p1 : P.real (A n) ≤ 1 := measureReal_le_one
  have p2 : P.real T ≤ 1 := measureReal_le_one
  have p3 : 0 ≤ P.real (A n) := measureReal_nonneg
  have p4 : 0 ≤ P.real T := measureReal_nonneg
  have c4 : |P.real (A n) * P.real (B n) - P.real R * P.real T| ≤ 2*η := by
    have e : P.real (A n) * P.real (B n) - P.real R * P.real T =
      P.real (A n) * (P.real (B n) - P.real T) + (P.real (A n) - P.real R) * P.real T := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p3, abs_of_nonneg p4]
    nlinarith [abs_nonneg (P.real (B n) - P.real T), abs_nonneg (P.real (A n) - P.real R)]
  have hηε : η ≤ ε/12 := min_le_left _ _
  rw [Real.dist_eq, sub_zero]
  rw [abs_le] at h3 c3 c4
  rw [abs_lt]
  constructor <;> linarith [h3.1, h3.2, c3.1, c3.2, c4.1, c4.2]

/-- The events of the switch relation are local. -/
theorem slope_localized (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f d x)
    (hd0 : d ≠ 0) (s : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ¬ ∃ r, Fits X r x (κ/cube n) d (s n X)} ≤ ε) (u : ℝ) :
    Localized f x (fun n => {X | f x + u*slopeUnit (f x) d/cube n < s n X}) ∧
    Localized f x (fun n => {X | s n X < f x + u*slopeUnit (f x) d/cube n}) := by
  have := hf.prob
  have e : ext f x = f x := ext_eq (Ioo_subset_Icc_self hx)
  obtain ⟨lam, hlam, h⟩ := switch_limit hf.dens hx (hd.congr_of_eventuallyEq (ext_near f hx)) hd0
    (by rw [e]; exact pos_of_deriv hf hx hd hd0) u
  rw [e] at h
  have key (η : ℝ) (hη : 0 < η) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop,
      ∃ R L : Set (Fin n → ℝ), (Near x (K/cube n) R ∧ Near x (K/cube n) L) ∧
      (sampleLaw f n).real {X | ¬ (f x + u*slopeUnit (f x) d/cube n < s n X ↔ X ∈ R)} ≤ η ∧
      (sampleLaw f n).real {X | ¬ (s n X < f x + u*slopeUnit (f x) d/cube n ↔ X ∈ L)} ≤ η := by
    obtain ⟨κ₀, h1⟩ := hs η hη
    obtain ⟨M₀, hM₀, h2⟩ := h 1 one_pos
    obtain ⟨M, h3, h4⟩ := ((eventually_ge_atTop M₀).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hlam).eventually_ge_atTop κ₀)).exists
    refine ⟨M*lam, mul_pos (by exact_mod_cast hM₀.trans_le h3) hlam, fun K hK => ?_⟩
    filter_upwards [h2 M h3, h1 _ h4, eventually_gt_atTop 0] with n ⟨R, L, h5, h6, _⟩ h8 hn
    have hw : width lam M n ≤ K/cube n := by
      rw [width, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hK (cube_nonneg n)
    rw [show (M:ℝ)*lam/cube n = width lam M n from mul_div_assoc _ _ _] at h8
    refine ⟨R, L, ⟨h5.1.mono hw, h5.2.mono hw⟩, ?_, ?_⟩ <;>
      refine (measureReal_mono ?_).trans h8 <;> intro X hX hr <;> obtain ⟨r, hr⟩ := hr <;> apply hX
    · exact (h6 X _ _ hr).1
    · exact (h6 X _ _ hr).2
  exact ⟨fun η hη => (key η hη).imp fun K₀ h => ⟨h.1, fun K hK => (h.2 K hK).mono
      fun n ⟨R, L, h1, h2, _⟩ => ⟨R, h1.1, h2⟩⟩,
    fun η hη => (key η hη).imp fun K₀ h => ⟨h.1, fun K hK => (h.2 K hK).mono
      fun n ⟨R, L, h1, _, h2⟩ => ⟨L, h1.2, h2⟩⟩⟩

/-- **The scaled error at x exceeds t**: this event is local at x. -/
theorem error_localized (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo)
    (hr : Radius hi) : ∃ T : Finset ℝ, ∀ x ∈ Ioo (0:ℝ) 1, x ∉ T → ∀ {d : ℝ}, HasDerivAt f d x →
      d ≠ 0 → ∀ S, SlopeOf f lo hi S → ∀ t : ℝ,
      Localized f x fun n => {X | t < cube n * |S n X x - ext f x|} := by
  obtain ⟨T, h⟩ := slope_fits hf hp hl hr
  refine ⟨T, fun x hx hxT d hd hd0 S hS t => ?_⟩
  have hpos := pos_of_deriv hf hx hd hd0
  have ha : 0 < slopeUnit (f x) d := by
    have : 0 < |d| := abs_pos.2 hd0
    unfold slopeUnit; positivity
  have h1 := (slope_localized hf hx hd hd0 _ (h x hx hxT hd hd0 S hS) (t/slopeUnit (f x) d)).1
  have h2 := (slope_localized hf hx hd hd0 _ (h x hx hxT hd hd0 S hS) (-t/slopeUnit (f x) d)).2
  rw [ext_eq (Ioo_subset_Icc_self hx)]
  intro η hη
  obtain ⟨K₀, k0, hK⟩ := h1.union hf h2 η hη
  refine ⟨K₀, k0, fun K hK' => ?_⟩
  filter_upwards [hK K hK', eventually_gt_atTop 0] with n ⟨R, r1, r2⟩ hn
  have hT := cube_pos hn
  refine ⟨R, r1, le_of_eq_of_le (congrArg _ (Set.ext fun X => ?_)) r2⟩
  refine not_congr (iff_congr ?_ Iff.rfl)
  simp only [mem_ofPred_eq, mem_union]
  rw [div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ ha.ne', ← div_lt_iff₀' hT, lt_abs, neg_div]
  refine or_congr ?_ ?_ <;> constructor <;> intro h <;> linarith

end OracleCount.TautString
