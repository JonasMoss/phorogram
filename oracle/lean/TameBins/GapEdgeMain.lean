module

public import TameBins.GapEdge
public import TameBins.GapPlain
public import TameBins.NormalLimitAll
import Mathlib.Tactic

/-!
# The gap at critical ends with integrable `√|f'|`

`sameIn_deep`: at a critical end where `√|f'|` is integrable, all best histograms have nearly the same
number of bins in all short arms. This is `GapCritical` for the first alternative of `GapEnds`.
No other hypothesis is left, and `gapCritical_of_analytic` leaves only the second alternative.

At a critical end the order `t |f'| / f` tends to 1, so `√(f(t)/t) ≤ 2 √|f'(t)|` near the end. The
integral of `√(f(t)/t)` over the shell `[T,2T]` is of the order `√(T f(T))`. So the sum in
`sameIn_shells` is at most a multiple of the integral of `√|f'|` over the arm.

`gapLaw_root` is the gap law for all densities in the class whose critical ends are of this kind
(`RootEnds`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Agree
open Gap hiding inside Rest
open FreeCuts (Knot)
open Rest (inside End CurvedEnd)
open Edge (Slow Kind kind)
open Edge.Move (fD flip)
open Zone (Critical deep pt times shells)
open Zone.Calc
open OracleCount.LineCount (LWHP LMostly)

variable {f g : ℝ → ℝ} {D I : Set ℝ} {e : End} {J : ℤ} {δ a b : ℝ}

/-! ## The coordinate `t` -/

/-- The reflection of an arm. -/
theorem sameIn_flip (hf : Density f) (a : ℝ)
    (h : SameIn (fun t => f (a - t)) (fD a D) (fD a I) δ) : SameIn f D I δ := by
  filter_upwards [h] with n h
  have hs := Edge.Move.samples_flip hf n a
  refine le_trans ?_ h
  change samples f n _ ≤ samples (fun t => f (a - t)) n _
  rw [← hs.map_eq]
  refine le_trans (measure_mono fun X hX => ?_) (Measure.le_map_apply hs.measurable.aemeasurable _)
  refine fun h1 => hX fun s s' hb hb' => ?_
  have h2 := h1 _ _ (Edge.Move.best_flip hb) (Edge.Move.best_flip hb')
  rwa [Edge.Move.inside_flip I fun z hz => Edge.Move.core_le hb.1 hz,
    Edge.Move.inside_flip I fun z hz => Edge.Move.core_le hb'.1 hz] at h2

/-- **All ends in the coordinate `t`.** -/
theorem sameIn_pt (hf : Density f) (e : End) (J : ℤ)
    (h : SameIn (fun t => f (pt t e)) {t | pt t e ∈ D} ((kind e).arm J) δ) :
    SameIn f D (Zone.arm e J) δ := by
  have h2 (z : ℝ) : ∀ t : ℝ, z - (0 - t) = z + t := fun t => by ring
  cases e with
  | top => exact h
  | bot =>
    simp only [pt, Zone.arm, End.arm, kind, Kind.arm] at h ⊢
    refine sameIn_flip hf 0 ?_
    have e1 : ∀ t : ℝ, 0 - t = -t := fun t => by ring
    have e2 : fD 0 (Iic (-(2:ℝ) ^ J)) = Ici (2 ^ J) := by ext t; simp [fD]
    rw [e2]
    simpa only [fD, e1] using h
  | left z =>
    simp only [pt, Zone.arm, End.arm, kind, Kind.arm] at h ⊢
    refine sameIn_flip hf z ?_
    have e2 : fD z (Icc (z - (2:ℝ) ^ J) z) = Icc 0 (2 ^ J) := by
      ext t; simp only [fD, mem_ofPred_eq, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    rw [e2]; exact h
  | right z =>
    simp only [pt, Zone.arm, End.arm, kind, Kind.arm] at h ⊢
    refine sameIn_flip hf z (sameIn_flip (Edge.Move.density_flip hf z) 0 ?_)
    have e2 : fD 0 (fD z (Icc z (z + (2:ℝ) ^ J))) = Icc 0 (2 ^ J) := by
      ext t; simp only [fD, mem_ofPred_eq, mem_Icc, h2]; constructor <;> rintro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    rw [e2]
    simpa only [fD, mem_ofPred_eq, h2] using h

theorem curved_view {z σ u w : ℝ} (h : Curved f u w) (hσ : |σ| = 1)
    (hm : ∀ t ∈ Ioo a b, z + σ * t ∈ Ioo u w) : Curved (Exhaust.view f z σ) a b := by
  refine ⟨fun x hx => h.pos _ (hm x hx), ?_, fun x hx => ?_, ?_⟩
  · refine h.smooth.comp (t := Ioo u w) (f := fun t => z + σ * t) ?_ fun x hx => hm x hx
    exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  · rw [Exhaust.deriv_view]
    exact mul_ne_zero (fun h0 => by simp [h0] at hσ) (h.slope _ (hm x hx))
  · refine h.convex.imp (fun k => ⟨convex_Ioo a b, fun x hx y hy α β h1 h2 h3 => ?_⟩)
      fun k => ⟨convex_Ioo a b, fun x hx y hy α β h1 h2 h3 => ?_⟩
    all_goals
      have := k.2 (hm x hx) (hm y hy) h1 h2 h3
      have e1 : α • (z + σ * x) + β • (z + σ * y) = z + σ * (α • x + β • y) := by
        simp only [smul_eq_mul]; linear_combination z * h3
      rwa [e1] at this

theorem mp_view (e : End) : MeasurePreserving (fun t => base e + side e * t) volume volume ∧
    MeasurableEmbedding fun t => base e + side e * t := by
  have k1 (z : ℝ) : MeasurePreserving (fun t => z + 1 * t) volume volume ∧
      MeasurableEmbedding fun t => z + 1 * t := by
    simp only [one_mul]
    exact ⟨measurePreserving_add_left volume z, measurableEmbedding_addLeft z⟩
  have k2 (z : ℝ) : MeasurePreserving (fun t => z + -1 * t) volume volume ∧
      MeasurableEmbedding fun t => z + -1 * t := by
    simp only [neg_mul, one_mul, ← sub_eq_add_neg]
    exact ⟨Measure.measurePreserving_sub_left volume z,
      (MeasurableEquiv.subLeft z).measurableEmbedding⟩
  cases e
  exacts [k1 0, k2 0, k1 _, k2 _]

/-! ## The sum over the shells -/

theorem ordConnected_times (J : ℤ) (e : End) : (times J e).OrdConnected := by
  cases e
  exacts [ordConnected_Ici, ordConnected_Ici, ordConnected_Ioc, ordConnected_Ioc]

theorem measurableSet_times (J : ℤ) (e : End) : MeasurableSet (times J e) := by
  cases e
  exacts [measurableSet_Ici, measurableSet_Ici, measurableSet_Ioc, measurableSet_Ioc]

theorem times_sub (J : ℤ) (e : End) : times J e ⊆ (kind e).arm J := by
  cases e
  exacts [subset_rfl, subset_rfl, Ioc_subset_Icc_self, Ioc_subset_Icc_self]

/-- **One shell and the integral of `√|f'|`.** -/
theorem shell_root {T : ℝ} (hT : 0 < T) (hS : Slow g I) (hsub : Icc T (2 * T) ⊆ I)
    (ho : ∀ t ∈ Icc T (2 * T), g t ≤ 2 * (t * |deriv g t|))
    (hi : IntegrableOn (fun t => √|deriv g t|) (Ioc T (2 * T))) :
    √(T * g T) ≤ 3 * ∫ t in Ioc T (2 * T), √|deriv g t| := by
  have hg := hS.pos T (hsub ⟨le_rfl, by linarith⟩) hT
  have hc : ∀ t ∈ Ioc T (2 * T), √(T * g T) / (3 * T) ≤ √|deriv g t| := by
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    have h1 := hS.half hT hsub ht'
    have h2 := ho t ht'
    have h3 : t * |deriv g t| ≤ 2 * T * |deriv g t| := by gcongr; exact ht.2
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have h1 := setIntegral_mono_on (integrableOn_const (by simp)) hi measurableSet_Ioc hc
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc, smul_eq_mul,
    ENNReal.toReal_ofReal (by linarith)] at h1
  have e : (2 * T - T) * (√(T * g T) / (3 * T)) = √(T * g T) / 3 := by field_simp; ring
  linarith

/-- The sum over the shells is small in short arms. -/
theorem shells_small (hS : Slow g ((kind e).arm J))
    (ho : ∀ t ∈ times J e, g t ≤ 2 * (t * |deriv g t|))
    (hi : IntegrableOn (fun t => √|deriv g t|) (times J e)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ J' in deep e, ∀ i, ∑ j ∈ (kind e).row i J', √(2 ^ j * g (2 ^ j)) ≤ η := by
  classical
  have hsub {j : ℤ} (hj : j ∈ shells J e) : Icc ((2 : ℝ) ^ j) (2 * 2 ^ j) ⊆ times J e := by
    rw [two_zpow_succ]
    exact (ordConnected_times J e).out (shell_times hj).1 (shell_times hj).2
  set b : ℤ → ℝ := (shells J e).indicator fun j => √(2 ^ j * g (2 ^ j)) with hb
  have b0 : ∀ j, 0 ≤ b j := indicator_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsum : Summable b := by
    refine summable_of_sum_le b0 (c := 3 * ∫ t in times J e, √|deriv g t|) fun F => ?_
    have e1 : ∑ j ∈ F, b j = ∑ j ∈ F.filter (· ∈ shells J e), √(2 ^ j * g (2 ^ j)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by simp only [hb, indicator_apply]
    have hF : ∀ j ∈ F.filter (· ∈ shells J e), Ioc ((2 : ℝ) ^ j) (2 * 2 ^ j) ⊆ times J e :=
      fun j hj => Ioc_subset_Icc_self.trans (hsub (Finset.mem_filter.1 hj).2)
    rw [e1]
    calc _ ≤ ∑ j ∈ F.filter (· ∈ shells J e), 3 * ∫ t in Ioc ((2 : ℝ) ^ j) (2 * 2 ^ j), √|deriv g t| :=
          Finset.sum_le_sum fun j hj => shell_root (by positivity) hS
            ((hsub (Finset.mem_filter.1 hj).2).trans (times_sub J e))
            (fun t ht => ho t (hsub (Finset.mem_filter.1 hj).2 ht)) (hi.mono_set (hF j hj))
      _ = 3 * ∫ t in ⋃ j ∈ F.filter (· ∈ shells J e), Ioc ((2 : ℝ) ^ j) (2 * 2 ^ j), √|deriv g t| := by
          rw [← Finset.mul_sum, integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) ?_
            fun j hj => hi.mono_set (hF j hj)]
          intro i _ j _ hij
          simp only [Function.onFun, two_zpow_succ]
          have key {i j : ℤ} (h : i < j) : Disjoint (Ioc ((2 : ℝ) ^ i) (2 ^ (i + 1)))
              (Ioc ((2 : ℝ) ^ j) (2 ^ (j + 1))) := disjoint_left.2 fun x h1 h2 => by
            have h3 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := zpow_le_zpow_right₀ one_le_two h
            linarith [h1.2, h2.1]
          rcases lt_or_gt_of_ne hij with h | h
          exacts [key h, (key h).symm]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
            (.of_forall fun _ => Real.sqrt_nonneg _) (.of_forall ?_)) (by norm_num)
          exact iUnion₂_subset hF
  have hin : ∀ᶠ J' in deep e, shells J' e ⊆ shells J e := by
    cases e
    · filter_upwards [eventually_ge_atTop J] with J' h using Ici_subset_Ici.2 h
    · filter_upwards [eventually_ge_atTop J] with J' h using Ici_subset_Ici.2 h
    · filter_upwards [eventually_le_atBot J] with J' h using Iio_subset_Iio h
    · filter_upwards [eventually_le_atBot J] with J' h using Iio_subset_Iio h
  filter_upwards [tail_small hsum b0 e hη, hin] with J' h1 h2 i
  have hr : ∀ j ∈ (kind e).row i J', j ∈ shells J' e := by
    intro j hj
    cases e <;> simp only [kind, Kind.row, Finset.mem_Ico] at hj
    exacts [hj.1, hj.1, hj.2, hj.2]
  calc _ = ∑ j ∈ (kind e).row i J', b j :=
        Finset.sum_congr rfl fun j hj => by simp only [hb, indicator_of_mem (h2 (hr j hj))]
    _ = ∑ j ∈ ((kind e).row i J').subtype (· ∈ shells J' e), b j :=
        (Finset.sum_subtype_of_mem b hr).symm
    _ ≤ ∑' j : shells J' e, b j := (hsum.subtype (· ∈ shells J' e)).sum_le_tsum _ fun j _ => b0 _
    _ ≤ η := h1

/-! ## The end -/

/-- What holds in short arms holds in the next larger ones. -/
theorem eventually_more {P : ℤ → Prop} (h : ∀ᶠ J in deep e, P J) :
    ∀ᶠ J in deep e, P ((kind e).more J) := by
  cases e
  exacts [(tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually h,
    (tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually h,
    (tendsto_atBot_add_const_right _ 1 tendsto_id).eventually h,
    (tendsto_atBot_add_const_right _ 1 tendsto_id).eventually h]

/-- **Critical ends with integrable `√|f'|`.** In all short arms all best histograms have nearly the
same number of bins. -/
theorem sameIn_deep (hf : Density f) (hD : IsDomain f D) (he : CurvedEnd f e) (hc : Critical f e)
    (hi : IntegrableAtFilter (fun x => √|deriv f x|) e.filter) (hδ : 0 < δ) :
    ∀ᶠ J in deep e, SameIn f D (Zone.arm e J) δ := by
  obtain ⟨B, hB, H⟩ := sameIn_shells
  set g : ℝ → ℝ := fun t => f (pt t e)
  have hgv : g = Exhaust.view f (base e) (side e) := funext fun t => by
    simp only [g, Exhaust.view, pt_eq]
  have hm := Edge.armMove f D e 0 0 hf hD
  have hdg (t : ℝ) : |deriv g t| = |deriv f (base e + side e * t)| := by
    rw [hgv, Exhaust.deriv_view, abs_mul, abs_side, one_mul]
  -- near the end
  have hL := EReal.tendsto_coe.2 hc.1
  rw [dist_eq] at hL
  have hv := EReal.tendsto_coe.1 (Exhaust.order_view (tendsto_near e) (near_pos e) (abs_side e) hL)
  rw [← hgv] at hv
  obtain ⟨U, hU, hoc, hcv⟩ := he
  obtain ⟨V, hV, hiV⟩ := hi
  have hcU : ∀ᶠ J in deep e, ∀ t ∈ times J e, base e + side e * t ∈ U :=
    eventually_times e ((tendsto_near e).eventually hU)
  have hint : ∀ᶠ J in deep e, IntegrableOn (fun t => √|deriv g t|) (times J e) := by
    filter_upwards [eventually_times e ((tendsto_near e).eventually hV)] with J hJ
    have h1 := ((mp_view e).1.integrableOn_comp_preimage (mp_view e).2).2 hiV
    refine (h1.mono_set hJ).congr_fun (fun t _ => ?_) (measurableSet_times J e)
    simp only [Function.comp, hdg]
  have hord : ∀ᶠ J in deep e, ∀ t ∈ times J e, 0 < t ∧ 1 / 2 ≤ t * |deriv g t| / g t :=
    eventually_times e ((near_pos e).and (hv.eventually_const_le (by norm_num)))
  have hslow := Edge.slowEnd f e hf ⟨U, hU, hoc, hcv⟩ hc (1 / 2) (by norm_num)
  obtain ⟨J₀, s1, s2, s3⟩ := (hslow.and (hint.and hord)).exists
  obtain ⟨η, hη, hη'⟩ : ∃ η, 0 < η ∧ B * η < √((δ / 2) ^ 3) := by
    refine ⟨√((δ / 2) ^ 3) / (2 * B), by positivity, ?_⟩
    have : 0 < √((δ / 2) ^ 3) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hslow, eventually_more hslow, eventually_more hcU,
    shells_small s1.1 (fun t ht => by
      obtain ⟨h1, h2⟩ := s3 t ht
      have h3 := s1.1.pos t (times_sub J₀ e ht) h1
      rw [le_div_iff₀ h3] at h2
      linarith) s2 hη] with J h1 h2 h3 h4
  have h5 := H g {t | pt t e ∈ D} (kind e) J η (δ / 2) hm.1 hm.2.1 h2.1 h1.2 (fun a b ha hab hs => ?_)
    h4 (by positivity) hη'
  · rw [mul_div_cancel₀ δ two_ne_zero] at h5
    exact sameIn_pt hf e J h5
  · have hsT : Icc a b ⊆ times ((kind e).more J) e := fun x hx => by
      have h := hs hx
      cases e
      exacts [h, h, ⟨ha.trans_le hx.1, h.2⟩, ⟨ha.trans_le hx.1, h.2⟩]
    have ka := h3 a (hsT (left_mem_Icc.2 hab.le))
    have kb := h3 b (hsT (right_mem_Icc.2 hab.le))
    rw [hgv]
    rcases (abs_eq zero_le_one).1 (abs_side e) with hσ | hσ
    · refine curved_view (hcv _ ka _ kb (by rw [hσ]; linarith)) (abs_side e) fun t ht => ?_
      rw [hσ]; constructor <;> linarith [ht.1, ht.2]
    · refine curved_view (hcv _ kb _ ka (by rw [hσ]; linarith)) (abs_side e) fun t ht => ?_
      rw [hσ]; constructor <;> linarith [ht.1, ht.2]

theorem sameArm_root (hf : Density f) (hD : IsDomain f D) (he : CurvedEnd f e) (hc : Critical f e)
    (hi : IntegrableAtFilter (fun x => √|deriv f x|) e.filter) : SameArm f D e := fun _ hδ =>
  (Zone.tendsto_pt e).frequently (sameIn_deep hf hD he hc hi hδ).frequently

/-! ## Consequences -/

/-- At all critical ends `√|f'|` is integrable: the first alternative of `GapEnds`. -/
def RootEnds (f : ℝ → ℝ) : Prop := ∀ e : End, CurvedEnd f e → Critical f e →
  IntegrableAtFilter (fun x => √|deriv f x|) e.filter

theorem _root_.TameBins.NoCritical.rootEnds (h : NoCritical f) : RootEnds f :=
  fun e he hc => absurd hc (h e he)

/-- **The gap law from the arms**, for one density. -/
theorem gapLaw_of_arms (hf : Shape f) (hD : IsDomain f D)
    (h : ∀ e, CurvedEnd f e → SameArm f D e) : HasGapLaw limitVar f D := fun K J hJ => by
  have hR := Rest.restSmall_of_armSmall Rest.armSmall f D hf hD
  have hN := hasNormalLimit_of_rest window_limitVar hf.density hD hR K J hJ
  exact Gap.hasGapLaw_of_parts window_limitVar hf hD hJ hN.1 hN.2 (hR K J hJ).1
    fun _ hδ => rest_of_arms hf hD hJ h hδ

/-- **The gap law** for all densities in the class with integrable `√|f'|` at the critical ends. -/
theorem gapLaw_root (hf : Shape f) (hD : IsDomain f D) (hr : RootEnds f) :
    HasGapLaw limitVar f D := gapLaw_of_arms hf hD fun e he => by
  by_cases hc : Critical f e
  exacts [sameArm_root hf.density hD he hc (hr e he hc), sameArm hf hD he hc]

/-- Without flat intervals `(m⁺ - m⁻)/√n → 0`, with the second moments. -/
theorem smallGap_root (hf : Shape f) (hD : IsDomain f D) (hr : RootEnds f)
    (h0 : Flats f fun k : Fin 0 => k.elim0) : SmallGap f D :=
  smallGap_of_law (gapLaw_root hf hD hr) h0

/-- **What is left for the gap theorem**: the critical ends with the second alternative of `GapEnds`,
where `f` is analytic. -/
def GapAnalytic : Prop := ∀ f D, Shape f → IsDomain f D → ∀ e : End, CurvedEnd f e → Critical f e →
  ¬ IntegrableAtFilter (fun x => √|deriv f x|) e.filter →
  (∀ᶠ x in e.filter, AnalyticAt ℝ f x) →
  ((∀ᶠ x in e.filter, 0 ≤ deriv (deriv fun y => Zone.dist e y * f y) x) ∨
    ∀ᶠ x in e.filter, deriv (deriv fun y => Zone.dist e y * f y) x ≤ 0) →
  Tendsto (fun x => Zone.dist e x ^ 2 * deriv (deriv fun y => Zone.dist e y * f y) x /
    (Zone.dist e x * f x)) e.filter (𝓝 0) → SameArm f D e

/-- **`GapCritical` holds for the first alternative.** -/
theorem gapCritical_of_analytic (h : GapAnalytic) : GapCritical := fun f D hf hE hD e he hc => by
  by_cases hi : IntegrableAtFilter (fun x => √|deriv f x|) e.filter
  · exact sameArm_root hf.density hD he hc hi
  · obtain ⟨h1, h2, h3⟩ := (hE _ _ (isEnd e)).resolve_left hi
    exact h f D hf hD e he hc hi h1 h2 h3

/-- **The gap theorem from the second alternative.** -/
theorem gapLaw_of_analytic (h : GapAnalytic) : GapLaw :=
  gapLaw_of_critical Zone.armCritical (gapCritical_of_analytic h)

end TameBins.Agree
