module

public import TautString.SideEvents
public import TautString.Constant

/-! # The limit law of the slope at a point

`slope_tendsto`: let f be differentiable at x with f'(x) ≠ 0 and f(x) > 0. Suppose that in a window
of width κn^{-1/3} around x the path is concave above the lower wall (convex below the upper wall if
f'(x) > 0) and touches the wall at both ends of its linear piece around x, up to a probability that
is small when κ is large. Then n^{1/3}(slope - f(x)) / (4f(x)|f'(x)|)^{1/3} has the limit law with
tail `upProb`. The case f'(x) > 0 follows by the reflection x ↦ 1-x. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {x θ lam d u : ℝ} {n : ℕ}

/-! ### Reflection -/

theorem dens_flip (h : Dens f g) : Dens (fun x => f (1-x)) (fun x => -g (1-x)) := by
  refine ⟨h.cont.comp (continuous_const.sub continuous_id), fun x => h.nonneg _, fun a b => ?_,
    fun a b => ?_, fun a b => ?_, ?_⟩
  · have := (h.int (1-a) (1-b)).comp_sub_left 1
    rw [sub_sub_cancel, sub_sub_cancel] at this
    exact this.neg
  · have := (h.sq (1-a) (1-b)).comp_sub_left 1
    simpa using this
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left g 1, ← h.ftc,
      neg_sub]
  · rw [intervalIntegral.integral_comp_sub_left f 1]
    simpa using h.mass

theorem densLaw_flip (f : ℝ → ℝ) :
    (densLaw f).map (fun x => 1 - x) = densLaw fun x => f (1-x) := by
  have hm : Measurable fun x : ℝ => 1 - x := by fun_prop
  ext A hA
  rw [Measure.map_apply hm hA, densLaw, densLaw, withDensity_apply _ (hm hA), withDensity_apply _ hA,
    Measure.restrict_restrict (hm hA), Measure.restrict_restrict hA,
    ← lintegral_indicator ((hm hA).inter measurableSet_Ioc),
    ← lintegral_indicator (hA.inter measurableSet_Ioc),
    ← lintegral_sub_left_eq_self _ 1]
  refine lintegral_congr_ae ?_
  filter_upwards [(measure_singleton (0:ℝ) : volume {(0:ℝ)} = 0) |> measure_eq_zero_iff_ae_notMem.mp,
    (measure_singleton (1:ℝ) : volume {(1:ℝ)} = 0) |> measure_eq_zero_iff_ae_notMem.mp] with x h0 h1
  have h0 : x ≠ 0 := h0
  have h1 : x ≠ 1 := h1
  by_cases hx : x ∈ A ∩ Ioc 0 1
  · rw [indicator_of_mem hx, indicator_of_mem]
    exact ⟨by simpa using hx.1, by linarith [lt_of_le_of_ne hx.2.2 h1], by linarith [hx.2.1]⟩
  · rw [indicator_of_notMem hx, indicator_of_notMem]
    rintro ⟨h2, h3, h4⟩
    exact hx ⟨by simpa using h2, lt_of_le_of_ne (by linarith) h0.symm, by linarith⟩

/-- The law of the reflected sample. -/
theorem sample_flip (h : Dens f g) (n : ℕ) (A : Set (Fin n → ℝ)) :
    (iidLaw (densLaw f) n).real {X | (fun i => 1 - X i) ∈ A} =
      (iidLaw (densLaw fun x => f (1-x)) n).real A := by
  have := h.prob
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrRight fun _ =>
    MeasurableEquiv.subLeft (1:ℝ)
  have h1 : (iidLaw (densLaw f) n).map e = iidLaw (densLaw fun x => f (1-x)) n := by
    have hp : IsProbabilityMeasure ((densLaw f).map fun x => 1 - x) := by
      rw [densLaw_flip]; exact (dens_flip h).prob
    rw [iidLaw, iidLaw, ← densLaw_flip f]
    exact Measure.pi_map_pi fun _ => (by fun_prop : Measurable fun x : ℝ => 1 - x).aemeasurable
  rw [← h1, measureReal_def, measureReal_def, e.map_apply]
  rfl

/-! ### The limit law -/

/-- Around x the sample carries a path with a linear piece of slope v, which touches the lower wall
at both ends if d < 0 and the upper wall if d > 0. -/
def Fits (X : Fin n → ℝ) (ε x h d v : ℝ) : Prop :=
  ∃ S : ℝ → ℝ, (d < 0 ∧ Above (upCdf X) ε x h v S) ∨ (0 < d ∧ Below (loCdf X) ε x h v S)

/-- The scale of the slope at a point with density a and derivative d. -/
def slopeUnit (a d : ℝ) : ℝ := (4*a*|d|)^(1/3:ℝ)

theorem width_pos {lam : ℝ} {K n : ℕ} (h : 0 < lam) (hK : 0 < K) (hn : 0 < n) : 0 < width lam K n :=
  mul_pos (by exact_mod_cast hK) (div_pos h (cube_pos hn))

/-- R is an event of the observations in the window of radius w around x. -/
def Near {n : ℕ} (x w : ℝ) (R : Set (Fin n → ℝ)) : Prop :=
  MeasurableSet R ∧ ∀ X Y, SameOn (Icc (x-w) (x+w)) X Y → (X ∈ R ↔ Y ∈ R)

theorem side_near {n : ℕ} {w c : ℝ} (hw : 0 < w) :
    Near (n := n) x w {X | RightUp (upCdf X) x w c} ∧ Near (n := n) x w {X | LeftUp (upCdf X) x w c} :=
  ⟨⟨(side_measurable hw c).1, fun _ _ H => (side_local H c).1⟩,
    (side_measurable hw c).2, fun _ _ H => (side_local H c).2⟩

theorem Near.flip {n : ℕ} {w : ℝ} {R : Set (Fin n → ℝ)} (h : Near (1-x) w R) :
    Near x w {X | (fun i => 1 - X i) ∈ R} := by
  refine ⟨(by fun_prop : Measurable fun (X : Fin n → ℝ) i => 1 - X i) h.1, fun X Y H =>
    h.2 _ _ fun i => (H i).imp (fun e => by rw [e]) fun e => ?_⟩
  have key {t : ℝ} (ht : t ∉ Icc (x-w) (x+w)) : 1-t ∉ Icc (1-x-w) (1-x+w) := fun h' =>
    ht ⟨by linarith [h'.2], by linarith [h'.1]⟩
  exact ⟨key e.1, key e.2⟩

/-- Both signs, for a density on the line: the events of the switch relation. They depend only on
the observations in the window. -/
theorem switch_limit (hD : Dens f g) (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f d x)
    (hd0 : d ≠ 0) (hp : 0 < f x) (u : ℝ) : ∃ lam : ℝ, 0 < lam ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop, ∃ R L : Set (Fin n → ℝ),
      (Near x (width lam K n) R ∧ Near x (width lam K n) L) ∧
      (∀ X r v, Fits X r x (width lam K n) d v →
        (f x + u*slopeUnit (f x) d/cube n < v ↔ X ∈ R) ∧
        (v < f x + u*slopeUnit (f x) d/cube n ↔ X ∈ L)) ∧
      |(iidLaw (densLaw f) n).real R - upProb u| ≤ ε ∧
      |(iidLaw (densLaw f) n).real L - (1 - upProb u)| ≤ ε := by
  have hθ : 0 < |d| := abs_pos.mpr hd0
  let lam := (4*f x/|d|^2)^(1/3:ℝ)
  have hlam : 0 < lam := by positivity
  have h3 : lam^3 = 4*f x/|d|^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hs : |d|^2*lam^3 = 4*f x := by rw [h3]; field_simp
  have hu : slopeUnit (f x) d = lam*|d| := by
    have h4 : (lam*|d|)^3 = 4*f x*|d| := by linear_combination |d| * hs
    rw [slopeUnit, ← h4, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [hu]
  refine ⟨lam, hlam, fun ε hε => ?_⟩
  rcases hd0.lt_or_gt with hneg | hpos
  · have hF : Falls f g x |d| lam := ⟨hD, hx, by rwa [abs_of_neg hneg, neg_neg], hθ, hp, hlam, hs⟩
    obtain ⟨K₀, h1, h2⟩ := right_limit hF u hε
    refine ⟨K₀, h1, fun K hK => ?_⟩
    filter_upwards [h2 K hK, eventually_gt_atTop 0] with n h4 hn
    refine ⟨_, _, side_near (width_pos hlam (h1.trans_le hK) hn), fun X r v hX => ?_, h4⟩
    obtain ⟨S, ⟨-, hX⟩ | ⟨h5, -⟩⟩ := hX
    · have h6 : line f x |d| lam u n = f x + u*(lam*|d|)/cube n := by
        simp only [line, mul_comm lam]
      rw [← h6]
      exact slope_iff hX
    · exact absurd h5 hneg.not_gt
  · have hd' : HasDerivAt (fun y => f (1-y)) (-|d|) (1-x) := by
      rw [abs_of_pos hpos]
      have h4 : HasDerivAt f d (1-(1-x)) := by rwa [sub_sub_cancel]
      exact h4.comp_const_sub 1 (1-x)
    have hF : Falls (fun y => f (1-y)) (fun y => -g (1-y)) (1-x) |d| lam :=
      ⟨dens_flip hD, ⟨by linarith [hx.2], by linarith [hx.1]⟩, hd', hθ,
        by simpa only [sub_sub_cancel] using hp, hlam, by simpa only [sub_sub_cancel] using hs⟩
    obtain ⟨K₀, h1, h2⟩ := right_limit hF u hε
    refine ⟨K₀, h1, fun K hK => ?_⟩
    filter_upwards [h2 K hK, eventually_gt_atTop 0] with n h4 hn
    rw [← sample_flip hD, ← sample_flip hD] at h4
    have hN := side_near (n := n) (x := 1-x) (c := line (fun y => f (1-y)) (1-x) |d| lam u n)
      (width_pos hlam (h1.trans_le hK) hn)
    refine ⟨_, _, ⟨hN.1.flip, hN.2.flip⟩, fun X r v hX => ?_, h4⟩
    obtain ⟨S, ⟨h5, -⟩ | ⟨-, hX⟩⟩ := hX
    · exact absurd h5 hpos.not_gt
    · have h6 : line (fun y => f (1-y)) (1-x) |d| lam u n = f x + u*(lam*|d|)/cube n := by
        simp only [line, sub_sub_cancel, mul_comm lam]
      rw [← h6]
      exact slope_iff_down hn hX

/-- **The limit law of the slope** s at x. The radius of the tube may be any function of the
sample. -/
theorem slope_tendsto (hf : H1Density f) (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f d x)
    (hd0 : d ≠ 0) (hp : 0 < f x) (s : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ κ₀ : ℝ, ∀ κ ≥ κ₀, ∀ᶠ n : ℕ in atTop,
      (sampleLaw f n).real {X | ¬ ∃ r, Fits X r x (κ/cube n) d (s n X)} ≤ ε) (u : ℝ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | f x + u*slopeUnit (f x) d/cube n < s n X}) atTop (𝓝 (upProb u)) ∧
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | s n X < f x + u*slopeUnit (f x) d/cube n}) atTop (𝓝 (1 - upProb u)) := by
  have e : ext f x = f x := ext_eq (Ioo_subset_Icc_self hx)
  obtain ⟨lam, hlam, h⟩ := switch_limit hf.dens hx (hd.congr_of_eventuallyEq (ext_near f hx)) hd0
    (by rwa [e]) u
  rw [e, hf.law_ext] at h
  have := hf.prob
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      |(sampleLaw f n).real {X | f x + u*slopeUnit (f x) d/cube n < s n X} - upProb u| ≤ ε ∧
      |(sampleLaw f n).real {X | s n X < f x + u*slopeUnit (f x) d/cube n} - (1 - upProb u)|
        ≤ ε := by
    obtain ⟨κ₀, h1⟩ := hs (ε/2) (by positivity)
    obtain ⟨K₀, hK₀, h2⟩ := h (ε/2) (by positivity)
    obtain ⟨K, h3, h4⟩ := ((eventually_ge_atTop K₀).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const hlam).eventually_ge_atTop κ₀)).exists
    filter_upwards [h2 K h3, h1 _ h4] with n ⟨R, L, _, h5, h6, h7⟩ h8
    rw [show (K:ℝ)*lam/cube n = width lam K n from mul_div_assoc _ _ _] at h8
    set P := sampleLaw f n
    set B := {X : Fin n → ℝ | ¬ ∃ r, Fits X r x (width lam K n) d (s n X)}
    have two {A C : Set (Fin n → ℝ)} {c : ℝ} (hA : ∀ X, X ∉ B → (X ∈ A ↔ X ∈ C))
        (hc : |P.real C - c| ≤ ε/2) : |P.real A - c| ≤ ε := by
      have a1 : P.real A ≤ P.real C + P.real B := by
        refine (measureReal_mono fun X hX => ?_).trans (measureReal_union_le _ _)
        by_cases hb : X ∈ B
        · exact .inr hb
        · exact .inl ((hA X hb).1 hX)
      have a2 : P.real C ≤ P.real A + P.real B := by
        refine (measureReal_mono fun X hX => ?_).trans (measureReal_union_le _ _)
        by_cases hb : X ∈ B
        · exact .inr hb
        · exact .inl ((hA X hb).2 hX)
      rw [abs_le] at hc ⊢
      constructor <;> linarith [hc.1, hc.2]
    exact ⟨two (fun X hX => (h5 X _ _ (not_not.mp hX).choose_spec).1) h6,
      two (fun X hX => (h5 X _ _ (not_not.mp hX).choose_spec).2) h7⟩
  constructor <;> refine Metric.tendsto_nhds.mpr fun ε hε => ?_ <;>
    filter_upwards [key (ε/2) (by positivity)] with n hn <;> rw [Real.dist_eq]
  · linarith [hn.1]
  · linarith [hn.2]

end OracleCount.TautString
