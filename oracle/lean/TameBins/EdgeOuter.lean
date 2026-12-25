module

public import TameBins.EdgeOuterZone
public import TameBins.LongMain
public import TameBins.ZoneCuts
public import TameBins.EnvelopeZone
public import TameBins.ZoneComp

/-!
# The outer end of an arm

`outer_held`: off an event with a probability of at most `δ/n`, all best lists over the outer shell of
the arm and all best histograms can take one knot near the outer end, and there are few bins outside of
it, with a second moment of at most `δ n`. The interface `OuterEnd` is a part of it (`outerEnd`). For
`n = y^48` the three stretches have the length `y^(-14)`, that is `n^(1/24)` units.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Out
open OracleCount (draw)
open FreeCuts (Knot below upto)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {J : ℤ} {δ : ℝ}

theorem _root_.TameBins.Edge.Kind.shell_eq (k : Kind) (J : ℤ) :
    0 < (k.shell J).1 ∧ (k.shell J).2 = 2 * (k.shell J).1 := by
  cases k
  · refine ⟨by simp only [Kind.shell]; positivity, ?_⟩
    simp only [Kind.shell]; rw [← zpow_one_add₀ two_ne_zero]; congr 1; ring
  · refine ⟨by simp only [Kind.shell]; positivity, ?_⟩
    simp only [Kind.shell]; rw [← zpow_one_add₀ two_ne_zero]; congr 1; ring

theorem _root_.TameBins.Edge.Kind.shell_sub (k : Kind) (J : ℤ) : Icc (k.shell J).1
    (k.shell J).2 ⊆ k.arm J := by
  cases k
  · exact Icc_subset_Icc_left (by simp only [Kind.shell]; positivity)
  · exact Icc_subset_Ici_self

theorem _root_.TameBins.Edge.Kind.closed (k : Kind) (J : ℤ) : IsClosed (k.arm J) := by
  cases k
  exacts [isClosed_Icc, isClosed_Ici]

theorem _root_.TameBins.Edge.Kind.interval (k : Kind) (J : ℤ) : (k.arm J).OrdConnected := by
  cases k
  exacts [ordConnected_Icc, ordConnected_Ici]

theorem _root_.TameBins.Edge.Kind.nonneg (k : Kind) (J : ℤ) : ∀ x ∈ k.arm J, 0 ≤ x := by
  cases k
  · exact fun x hx => hx.1
  · exact fun x hx => (by positivity : (0 : ℝ) ≤ 2 ^ J).trans hx

/-- The arm lies in the domain. -/
theorem _root_.TameBins.Edge.Slow.subset {k : Kind} (h : Slow f (k.arm J))
    (hD : IsDomain f D) : k.arm J ⊆ D := by
  have h1 : k.arm J ∩ Ioi 0 ⊆ D := fun x hx => by
    by_contra h0
    exact (h.pos x hx.1 hx.2).ne' (hD.support x h0)
  cases k with
  | tail => exact fun x hx => h1 ⟨hx, (by positivity : (0 : ℝ) < 2 ^ J).trans_le hx⟩
  | pole =>
    have h2 : Ioc (0 : ℝ) (2 ^ J) ⊆ D := fun x hx => h1 ⟨⟨hx.1.le, hx.2⟩, hx.1⟩
    have h3 : (0 : ℝ) ≠ 2 ^ J := by positivity
    calc Icc (0 : ℝ) (2 ^ J) = closure (Ioc 0 (2 ^ J)) := (closure_Ioc h3).symm
      _ ⊆ D := hD.closed.closure_subset_iff.2 h2

/-- **The events in the three stretches** `[x,x+h]`, `[x+h,x+2h]` and `[x+2h,x+3h]`, for `n = y^48` and
`h = y^(-14)`. -/
theorem strip_events {I : Set ℝ} {T : ℝ} (hf : Density f) (hS : Slow f I) (hT : 0 < T)
    (hsub : Icc T (2 * T) ⊆ I) (hm : (law f).real I ≤ 1 / 2)
    (hpos : ¬ BddAbove I → ∀ x ∈ I, 0 < x) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ y x h : ℝ, 1 ≤ y → (n : ℝ) = y ^ 48 → h = (y ^ 14)⁻¹ → T ≤ x → x + 3 * h ≤ 2 * T →
        ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
          (samples f n).real Bad ≤ C * (1 + y ^ 14 / f T) * Real.exp (-(c * y)) ∧ ∀ X ∉ Bad,
            (∃ τ, Gap.Cuts f I X T (2 * T) (x + h) (x + 2 * h) τ) ∧
            (∃ γ > 0, Long.Short f X x (x + h) γ) ∧
            (∃ γ > 0, Long.Short f X (x + 2 * h) (x + 3 * h) γ) ∧
            (¬ BddAbove I → ∀ p s, Opt (mass f n) I X p none s → p.1 ≤ T →
              ∃ z ∈ s, x + 2 * h < z.1) := by
  have := hf.prob
  have hZ := hS.zone hT hsub
  set φ := f T
  set σ := φ / (5 * T)
  have hφ := hZ.pos
  have hσ := hZ.slope_pos
  have hmZ : (law f).real (Icc T (2 * T)) ≤ 1 / 2 := (measureReal_mono hsub).trans hm
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := Long.noLongBin
  obtain ⟨C₂, c₂, K₀, hC₂, hc₂, H₂⟩ := Zone.zoneCuts
  obtain ⟨C₄, c₄, hC₄, hc₄, H₄⟩ := Long.tame
  set ℓ := Zone.unit 1 φ σ
  have hℓ : 0 < ℓ := Zone.unit_pos one_pos hφ hσ
  set c := min (min (c₁ / ℓ ^ 3) (c₂ / √ℓ)) (c₄ / 4 / ℓ ^ 3)
  have hc : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨2 * C₁ + C₂ + C₄, c, by positivity, hc, ?_⟩
  filter_upwards [H₂, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((max 0 (K₀ * ℓ / T)) ^ 3)]
    with n H₂ hn hnK y x h y1 hny hh hx1 hx2
  have := hf.prob_samples n
  have y0 : 0 < y := by linarith
  have hu : Zone.unit n φ σ = ℓ / y ^ 16 := unit_pow y0 hny hφ hσ
  have pw {i j : ℕ} (h : i ≤ j) : y ^ i ≤ y ^ j := pow_le_pow_right₀ y1 h
  have h0 : 0 < h := by rw [hh]; positivity
  have eu (α : ℝ) : Zone.units n φ σ α (α + h) = y ^ 2 / ℓ := by
    rw [Zone.units, hu, hh, add_sub_cancel_left]; field_simp
  have ecube (α : ℝ) : Long.cube n α (α + h) φ σ = y ^ 6 / ℓ ^ 3 := by
    rw [Zone.cube_eq hn hφ hσ, eu, div_pow]; ring
  have hexp {c' : ℝ} (hc' : 0 < c') (h1 : c ≤ c' / ℓ ^ 3) :
      Real.exp (-(c' * (y ^ 6 / ℓ ^ 3))) ≤ Real.exp (-(c * y)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc c * y ≤ c' / ℓ ^ 3 * y ^ 6 := by
          gcongr; simpa using pw (show 1 ≤ 6 by norm_num)
      _ = _ := by ring
  have p1 : 1 ≤ 1 + y ^ 14 / φ := le_add_of_nonneg_right (by positivity)
  set P := (1 + y ^ 14 / φ) * Real.exp (-(c * y)) with hP
  have hP0 : 0 < P := by positivity
  have hPe : Real.exp (-(c * y)) ≤ P := le_mul_of_one_le_left (Real.exp_pos _).le p1
  -- no long bins
  have long (α : ℝ) (h1 : T ≤ α) (h2 : α + h ≤ 2 * T) : ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
      (samples f n).real Bad ≤ C₁ * P ∧ ∀ X ∉ Bad, ∃ γ > 0, Long.Short f X α (α + h) γ := by
    obtain ⟨Bad, k1, k2, k3⟩ := H₁ f α (α + h) φ σ hf
      (hZ.stretch h1 (lt_add_of_pos_right α h0) h2) n
    refine ⟨Bad, k1, ?_, fun X hX => ⟨_, ?_, k3 X hX⟩⟩
    · rw [ecube, add_sub_cancel_left] at k2
      have hlog : Real.posLog (1 / (φ * h)) ≤ y ^ 14 / φ := by
        have e : 1 / (φ * h) = y ^ 14 / φ := by rw [hh]; field_simp
        rw [e]
        exact max_le (by positivity)
          ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
      have hlog0 := Real.posLog_nonneg (x := 1 / (φ * h))
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity) k2).trans ?_
      rw [hP, ← mul_assoc]
      have := hexp hc₁ ((min_le_left _ _).trans (min_le_left _ _))
      gcongr
    · rw [Long.room, add_sub_cancel_left]; positivity
  obtain ⟨B₁, a1, a2, a3⟩ := long x hx1 (by linarith)
  obtain ⟨B₂, b1, b2, b3⟩ := long (x + 2 * h) (by linarith) (by linarith)
  -- the cut
  have hKu : K₀ ≤ Zone.units n φ σ T (2 * T) := by
    have e : Zone.units n φ σ T (2 * T) = T / ℓ * y ^ 16 := by
      rw [Zone.units, hu]; field_simp; ring
    have h1 : max 0 (K₀ * ℓ / T) ≤ y ^ 16 := by
      refine (pow_le_pow_iff_left₀ (le_max_left _ _) (by positivity) three_ne_zero).1 ?_
      rw [← pow_mul, ← hny]; exact hnK
    rw [e]
    calc K₀ = T / ℓ * (K₀ * ℓ / T) := by field_simp
      _ ≤ _ := by gcongr; exact (le_max_right _ _).trans h1
  obtain ⟨B₃, d1, d2, d3⟩ := H₂ f φ σ T (2 * T) hf hZ hmZ hKu (x + h) (x + 2 * h) (by linarith)
    (by linarith) (by linarith)
  have d2' : (samples f n).real B₃ ≤ C₂ * P := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) d2).trans ?_
    rw [show x + 2 * h = x + h + h by ring, eu, Real.sqrt_div (by positivity),
      Real.sqrt_sq y0.le]
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) hPe) hC₂.le
    calc c * y ≤ c₂ / √ℓ * y := by gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
      _ = _ := by ring
  -- the last bin
  have tail : ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧ (samples f n).real Bad ≤ C₄ * P ∧
      ∀ X ∉ Bad, ¬ BddAbove I → ∀ p s, Opt (mass f n) I X p none s → p.1 ≤ T →
        ∃ z ∈ s, x + 2 * h < z.1 := by
    by_cases hu : BddAbove I
    · exact ⟨∅, .empty, by rw [measureReal_empty]; positivity, fun X _ h => absurd hu h⟩
    have hpos := hpos hu
    have hanti : AntitoneOn f I := fun u hu v hv huv => hS.falls hu hv (hpos u hu) huv
    have hst : Long.MonoStretch f I (x + 2 * h) (x + 2 * h + h) φ σ :=
      ⟨hZ.stretch (by linarith) (by linarith) (by linarith), hS.interval,
        (Icc_subset_Icc (by linarith) (by linarith)).trans hsub, .inr hanti⟩
    refine ⟨{X | ¬Long.Tame f n I (x + 2 * h) (x + 2 * h + h) (1 / 2) (draw n X)}, ?_, ?_,
      fun X hX _ p s hs _ => last_far hf hn hst hanti (not_not.1 hX) hs⟩
    · have h1 := OracleCount.CLT.countField_le I _
        (Long.Tame.measurable (n := n) (θ := 1 / 2) hf hst.interval hst.lt hst.sub)
      exact (OracleCount.measurable_draw n h1).compl
    · refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
        (H₄ f I _ _ φ σ (1 / 2) hf hst (by norm_num) (by norm_num) n).2).trans ?_
      rw [ecube, show c₄ * (1 / 2) ^ 2 * (y ^ 6 / ℓ ^ 3) = c₄ / 4 * (y ^ 6 / ℓ ^ 3) by ring]
      exact mul_le_mul_of_nonneg_left ((hexp (by positivity) (min_le_right _ _)).trans hPe) hC₄.le
  obtain ⟨B₄, e1, e2, e3⟩ := tail
  refine ⟨B₁ ∪ B₂ ∪ B₃ ∪ B₄, ((a1.union b1).union d1).union e1, ?_, fun X hX => ?_⟩
  · have := measureReal_union_le (μ := samples f n) (B₁ ∪ B₂ ∪ B₃) B₄
    have := measureReal_union_le (μ := samples f n) (B₁ ∪ B₂) B₃
    have := measureReal_union_le (μ := samples f n) B₁ B₂
    calc _ ≤ (2 * C₁ + C₂ + C₄) * P := by linarith
      _ = _ := by rw [hP]; ring
  · simp only [mem_union, not_or] at hX
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hX
    have h5 := b3 X h2
    rw [show x + 2 * h + h = x + 3 * h by ring] at h5
    exact ⟨d3 X h3 I hsub, a3 X h1, h5, e3 X h4⟩

theorem sq_add_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) : ∫ w, (Y w + 2) ^ 2 ∂μ ≤ 2 * ∫ w, Y w ^ 2 ∂μ + 8 := by
  have i1 := hY.integrable_sq
  calc ∫ X, (Y X + 2) ^ 2 ∂μ ≤ ∫ X, (2 * Y X ^ 2 + 8) ∂μ := by
        refine integral_mono (hY.add (memLp_const 2)).integrable_sq
          ((i1.const_mul 2).add (integrable_const _)) fun X => ?_
        simp only
        nlinarith [sq_nonneg (Y X - 2)]
    _ = _ := by
        rw [integral_add (i1.const_mul 2) (integrable_const _), integral_const_mul]; simp

/-- **The outer end of an arm**, with best lists to infinity included. -/
theorem outer_held (k : Kind) (J : ℤ) (f : ℝ → ℝ) (D : Set ℝ) (δ : ℝ) (hf : Density f)
    (hD : IsDomain f D) (hS : Slow f (k.arm J)) (hm : (law f).real (k.arm J) ≤ 1 / 2)
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ (Bad : Set (Fin n → ℝ)) (E : (Fin n → ℝ) → ℝ),
      MeasurableSet Bad ∧ (samples f n).real Bad ≤ δ / n ∧ (∀ X, 0 ≤ E X) ∧
      MemLp E 2 (samples f n) ∧ ∫ X, E X ^ 2 ∂samples f n ≤ δ * n ∧
      ∀ᵐ X ∂samples f n, X ∉ Bad → ∃ z,
        Held f (k.arm J) D X (k.shell J).1 (k.shell J).2 (E X) z (k.outside J z.1) := by
  have := hf.prob
  obtain ⟨hT, e2T⟩ := k.shell_eq J
  have hsub := k.shell_sub J
  rw [e2T] at hsub ⊢
  have hpos : ¬ BddAbove (k.arm J) → ∀ x ∈ k.arm J, 0 < x := fun hu => by
    cases k with
    | pole => exact absurd bddAbove_Icc hu
    | tail => exact fun x hx => (by positivity : (0 : ℝ) < 2 ^ J).trans_le hx
  obtain ⟨C, c, hC, hc, H⟩ := strip_events hf hS hT hsub hm hpos
  set T := (k.shell J).1 with hTd
  have hZ := hS.zone hT hsub
  set φ := f T
  set σ := φ / (5 * T)
  have hφ := hZ.pos
  have hσ := hZ.slope_pos
  have hmZ : (law f).real (Icc T (2 * T)) ≤ 1 / 2 := (measureReal_mono hsub).trans hm
  obtain ⟨C₃, hC₃, H₃⟩ := Envelope.zoneEnvelope
  set ℓ := Zone.unit 1 φ σ
  have hℓ : 0 < ℓ := Zone.unit_pos one_pos hφ hσ
  have hy : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 48 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hy.eventually (outer_rates (A := 2 * (C₃ * (1 + 12 / ℓ) * (3 * φ)))
      (C := C) (φ := φ) hc hδ), H, H₃, eventually_gt_atTop 0,
    hy.eventually_ge_atTop 1, hy.eventually_ge_atTop (3 / T)] with n ⟨r1, r2⟩ H H₃ hn y1 y2
  have := hf.prob_samples n
  set y : ℝ := (n : ℝ) ^ (1 / 48 : ℝ) with hyd
  have y0 : 0 < y := by linarith
  have hny : (n : ℝ) = y ^ 48 := by
    rw [hyd, ← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  set h : ℝ := (y ^ 14)⁻¹ with hh
  have h0 : 0 < h := by positivity
  have h3T : 3 * h ≤ T := by
    have h1 : 3 / T ≤ y ^ 14 := y2.trans (le_self_pow₀ y1 (by norm_num))
    rw [div_le_iff₀ hT] at h1
    rw [hh, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  -- the place of the three stretches
  obtain ⟨x, hx1, hx2, hxJ⟩ : ∃ x, T ≤ x ∧ x + 3 * h ≤ 2 * T ∧
      ∀ z, z ∈ Ioo (x + h) (x + 2 * h) → k.outside J z ⊆ Icc x (x + 3 * h) := by
    cases k with
    | pole =>
      refine ⟨2 * T - 3 * h, by linarith, by linarith, fun z hz => Icc_subset_Icc (by linarith [hz.1]) ?_⟩
      rw [← e2T]; simp only [Kind.shell]; linarith
    | tail =>
      refine ⟨T, le_rfl, by linarith, fun z hz => Icc_subset_Icc le_rfl (by linarith [hz.2])⟩
  obtain ⟨Bad, a1, a2, a3⟩ := H y x h y1 hny hh hx1 hx2
  -- the envelope
  have hIx : Icc x (x + 3 * h) ⊆ Icc T (2 * T) := Icc_subset_Icc hx1 hx2
  have hlen : 8 * σ * (x + 3 * h - x) ≤ 8 * φ := by
    have := hZ.slope_le
    have : σ * (x + 3 * h - x) ≤ σ * (2 * T - T) :=
      mul_le_mul_of_nonneg_left (by linarith) hσ.le
    linarith
  obtain ⟨Y, g1, g2, g3, -, g4⟩ := H₃ f φ (8 * σ) x (x + 3 * h) hf (by linarith) hφ
    (by positivity) hlen (fun u hu => ⟨hZ.low u (hIx hu), hZ.top u (hIx hu)⟩)
    (fun u hu v hv => hZ.lip u (hIx hu) v (hIx hv)) ((measureReal_mono hIx).trans hmZ)
  have hY2 : MemLp Y 2 (samples f n) := g2.mono_exponent (by norm_num)
  have g5 : ∫ X, Y X ^ 2 ∂samples f n ≤ C₃ * (1 + 12 / ℓ) * (3 * φ) * ((1 + y ^ 2) * y ^ 34) := by
    refine g3.trans ?_
    have hu : Zone.unit n φ σ = ℓ / y ^ 16 := unit_pow y0 hny hφ hσ
    have e1 : Zone.units n φ (8 * σ) x (x + 3 * h) = 12 / ℓ * y ^ 2 := by
      rw [Zone.units_eight hn hφ hσ, Zone.units, hu, add_sub_cancel_left, hh]
      field_simp; norm_num
    have e2 : (n : ℝ) * φ * (x + 3 * h - x) = 3 * φ * y ^ 34 := by
      rw [hny, add_sub_cancel_left, hh]; field_simp
    rw [e1, e2]
    have h1 : 1 + 12 / ℓ * y ^ 2 ≤ (1 + 12 / ℓ) * (1 + y ^ 2) := by
      have : 0 ≤ 12 / ℓ := by positivity
      nlinarith [sq_nonneg y]
    calc _ ≤ C₃ * ((1 + 12 / ℓ) * (1 + y ^ 2)) * (3 * φ * y ^ 34) := by gcongr
      _ = _ := by ring
  refine ⟨Bad, fun X => Y X + 2, a1, by rw [hny]; exact a2.trans r1,
    fun X => by linarith [g1 X], hY2.add (memLp_const 2), ?_, ?_⟩
  · rw [hny]
    refine (sq_add_two hY2).trans (le_trans ?_ r2)
    linarith
  · filter_upwards [g4, ae_injective f n] with X hV hX hB
    obtain ⟨b1, b2, b3, b4⟩ := a3 X hB
    have hA : Strip f (k.arm J) X T (2 * T) x h (Y X) :=
      ⟨h0, hx1, hx2, g1 X, b1, b2, b3, b4, hV⟩
    obtain ⟨z, hz, hz'⟩ := hA.held hf hn (k.closed J) hD.closed (k.interval J) hD.interval hX hsub
      (hS.subset hD)
    exact ⟨z, hz' _ (hxJ _ hz)⟩

/-- **The interface for the outer end holds.** -/
theorem outerEnd : OuterEnd := by
  intro k J f D δ hf hD hS hm hδ
  filter_upwards [outer_held k J f D δ hf hD hS hm hδ] with n ⟨Bad, E, h1, h2, h3, h4, h5, h6⟩
  refine ⟨Bad, E, h1, h2, h3, h4, h5, h6.mono fun X hX hB => ?_⟩
  obtain ⟨z, hz⟩ := hX hB
  exact ⟨z, hz.knot, hz.place, fun p q hp hq => hz.pass p (some q) hp (by simpa using hq) (by simp),
    hz.list, hz.change⟩

end TameBins.Edge.Out
