module

public import Information.Threshold
public import Information.Menu
public import Information.ExpectedHistogram

@[expose] public section

/-! The information threshold for mean risk and finite menus. The only
asymptotic input about deterministic histograms is the clipped floor. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open GeneralPilot

variable {f : ℝ → ℝ} {KJ : ℝ}

/-- Right continuity lower bound, uniform over all joint laws and decoders.
The order of quantifiers is important. Both the rate and the onset are chosen
before the measurable code, its law, and the decoder. -/
theorem small_rate_expected (hf : H1Density f) (floor : FixedFloor f KJ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {Y : Type} [MeasurableSpace Y] (ρ : Measure ((Fin n → ℝ) × Y))
        [IsProbabilityMeasure ρ] (bins : Y → Bins),
        ρ.fst = sampleLaw f n → mutualInfo ρ ≠ ⊤ →
        (∀ y, PartitionOn (fun _ => True) (bins y)) →
        (∀ M, 0 < M → Measurable (fun z : (Fin n → ℝ) × Y => score f (widthScale n) M z.1 (bins z.2))) →
        Integrable (scaledLoss f bins) ρ →
        (mutualInfo ρ).toReal / widthScale n ≤ r →
        KJ - ε ≤ ∫ z, scaledLoss f bins z ∂ρ := by
  obtain ⟨M,hM,ha⟩ := floor (ε/2) (half_pos he)
  let δ := (ε/2)^2/(8*M)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ/2, half_pos hd, ?_⟩
  filter_upwards [ha, eventually_gt_atTop 0] with n hn hn0
  intro Y _ ρ _ bins hx hk hb hs hint hi
  have hm : 0 < widthScale n := by unfold widthScale; positivity
  have hh := expected_histogram hf hM hm (scale_cube n) hx hk hb (hs M hM) hint
    (fun y => hn _ (hb y))
  by_contra! h
  have hgap : (∫ z, scaledLoss f bins z ∂ρ) ≤ KJ - ε/2 - ε/2 := by linarith
  have hl : δ * widthScale n ≤ (mutualInfo ρ).toReal :=
    information_cost hM hm ENNReal.toReal_nonneg (half_pos he) hh hgap
  exact (not_lt.mpr (le_div_iff₀ hm |>.mpr hl)) (hi.trans_lt (half_lt_self hd))

/-- Zero information rate gives the deterministic lower bound on expected
scaled loss, stated in eventual form to avoid a boundedness assumption. -/
theorem zero_rate_expected (hf : H1Density f) (floor : FixedFloor f KJ)
    {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]
    {ρ : ∀ n, Measure ((Fin n → ℝ) × Y n)} [∀ n, IsProbabilityMeasure (ρ n)]
    (hx : ∀ n, (ρ n).fst = sampleLaw f n)
    {bins : ∀ n, Y n → Bins} (hb : ∀ n y, PartitionOn (fun _ => True) (bins n y))
    (hs : ∀ n M, 0 < M → Measurable (fun z : (Fin n → ℝ) × Y n =>
      score f (widthScale n) M z.1 (bins n z.2)))
    (hint : ∀ n, Integrable (scaledLoss f (n := n) (bins n)) (ρ n))
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    (hi : Tendsto (fun n => (mutualInfo (ρ n)).toReal / widthScale n) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, KJ - ε ≤ ∫ z, scaledLoss f (n := n) (bins n) z ∂ρ n := by
  obtain ⟨r,hr,ht⟩ := small_rate_expected hf floor ε he
  filter_upwards [ht,hfin,hi.eventually (gt_mem_nhds hr)] with n h hk hl
  exact h (ρ n) (bins n) (hx n) hk (hb n) (hs n) (hint n) (le_of_lt hl)

/-- A sequence of estimators attaining a fixed improvement eventually must
pay a strictly positive information rate eventually. -/
theorem improvement_cost (hf : H1Density f) (floor : FixedFloor f KJ)
    {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)]
    {ρ : ∀ n, Measure ((Fin n → ℝ) × Y n)} [∀ n, IsProbabilityMeasure (ρ n)]
    (hx : ∀ n, (ρ n).fst = sampleLaw f n)
    {bins : ∀ n, Y n → Bins} (hb : ∀ n y, PartitionOn (fun _ => True) (bins n y))
    (hs : ∀ n M, 0 < M → Measurable (fun z : (Fin n → ℝ) × Y n =>
      score f (widthScale n) M z.1 (bins n z.2)))
    (hint : ∀ n, Integrable (scaledLoss f (n := n) (bins n)) (ρ n))
    (hfin : ∀ᶠ n in atTop, mutualInfo (ρ n) ≠ ⊤)
    {ε : ℝ} (he : 0 < ε)
    (hgap : ∀ᶠ n in atTop, (∫ z, scaledLoss f (n := n) (bins n) z ∂ρ n) ≤ KJ - ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, r < (mutualInfo (ρ n)).toReal / widthScale n := by
  obtain ⟨r,hr,ht⟩ := small_rate_expected hf floor _ (half_pos he)
  refine ⟨r,hr,?_⟩
  filter_upwards [ht,hfin,hgap] with n h hk hl
  by_contra! hi
  have := h (ρ n) (bins n) (hx n) hk (hb n) (hs n) (hint n) hi
  linarith

/-- A finite predetermined menu enjoys an explicit exponential tail. -/
theorem histogram_menu_tail (hf : H1Density f) {n : ℕ} (hn : 0 < n)
    {M u a : ℝ} (hM : 0 < M) (hu : 0 < u) (menu : Finset Bins)
    (hb : ∀ B ∈ menu, PartitionOn (fun _ => True) B)
    (ha : ∀ B ∈ menu, a ≤ ∫ x, score f (widthScale n) M x B ∂sampleLaw f n) :
    (sampleLaw f n).real {x | ∃ B ∈ menu, widthScale n ^ 2 * lossOf f x B < a-u} ≤
      menu.card * Real.exp (-(u^2 / (8*M) * widthScale n)) := by
  have := sampleLaw_prob hf n
  let E := fun B => {x : Fin n → ℝ | widthScale n ^ 2 * lossOf f x B < a-u}
  rw [show {x : Fin n → ℝ | ∃ B ∈ menu, widthScale n ^ 2 * lossOf f x B < a-u}
      = ⋃ B ∈ menu, E B by ext; simp [E]]
  refine (measureReal_biUnion_finset_le (μ := sampleLaw f n) menu E).trans ?_
  have h (B) (hB : B ∈ menu) :
      (sampleLaw f n).real (E B) ≤ Real.exp (-(u^2 / (8*M) * widthScale n)) :=
    fixed_tail hf hn hM hu (hb B hB) (ha B hB)
  simpa using Finset.sum_le_sum h

/-- Vanishing probability that even the best realized partition in a
subexponential menu beats the classical coefficient by a fixed amount. -/
theorem zero_rate_menu (hf : H1Density f) (floor : FixedFloor f KJ)
    (menu : ℕ → Finset Bins) (hb : ∀ n B, B ∈ menu n → PartitionOn (fun _ => True) B)
    (hi : Tendsto (fun n => Real.log ((menu n).card : ℝ) / widthScale n) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (sampleLaw f n).real
      {x | ∃ B ∈ menu n, widthScale n ^ 2 * lossOf f x B < KJ-ε}) atTop (𝓝 0) := by
  obtain ⟨M,hM,ha⟩ := floor (ε/2) (half_pos he)
  have hm : Tendsto widthScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  let δ := 2 * (ε/2)^2 / (4 * Real.sqrt M)^2
  have hd : 0 < δ := by unfold δ; positivity
  refine menu_tail_tendsto (card := fun n => (menu n).card) (c := 4 * Real.sqrt M)
    (u := ε/2) (r := δ/2) hm scale_cube (by positivity) (half_lt_self hd) ?_
    (fun _ => measureReal_nonneg) ?_
  · filter_upwards [hi.eventually (gt_mem_nhds (half_pos hd)),
      hm.eventually (eventually_gt_atTop 0)] with n hn hn0
    exact (div_le_iff₀ hn0).mp (le_of_lt hn)
  filter_upwards [ha, eventually_gt_atTop 0] with n hn hn0
  have hw : 0 < widthScale n := by unfold widthScale; positivity
  rw [show KJ - ε = KJ - ε/2 - ε/2 by ring]
  refine (histogram_menu_tail hf hn0 hM (half_pos he) (menu n) (hb n)
    (fun B hB => hn B (hb n B hB))).trans_eq ?_
  congr 2
  rw [← scale_cube n, div_pow, div_pow, mul_pow, Real.sq_sqrt hM.le]
  field_simp
  ring

end OracleCount.Information
