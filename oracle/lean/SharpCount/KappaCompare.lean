module

public import SharpCount.KappaMean
public import SharpCount.KappaAtlas

/-! # The gain over the steep pieces and the rate over the whole interval

On an interval where f is positive the steep pieces can be chosen such that the integral of the
mean gain over them is close to the integral of the tube rate over the whole interval, for all
small tilts, long blocks and fine meshes. The tilt does not depend on the pieces. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g ω : ℝ → ℝ} {a θ l r : ℝ}

/-- Intervals with their numbers, as an atlas. -/
def atlasOf (J : Finset (ℝ × ℝ)) (α : ℝ × ℝ → ℝ) : Finset (ℝ × ℝ × ℝ) :=
  J.map ⟨fun p => (p.1, p.2, α p), fun p q h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1⟩

theorem mem_atlasOf {J : Finset (ℝ × ℝ)} {α : ℝ × ℝ → ℝ} {e : ℝ × ℝ × ℝ} :
    e ∈ atlasOf J α ↔ ∃ p ∈ J, (p.1, p.2, α p) = e := by
  unfold atlasOf; rw [Finset.mem_map]; rfl

theorem region_atlasOf (J : Finset (ℝ × ℝ)) (α : ℝ × ℝ → ℝ) : region (atlasOf J α) = cover J := by
  ext x
  simp only [region, cover, mem_iUnion, mem_atlasOf, exists_prop]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩; exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, h⟩; exact ⟨_, ⟨p, hp, rfl⟩, h⟩

theorem gain_compare (hD : Dens f g) (hgm : Measurable g) (hω : IsTubeDensity ω) (hs : TiltScale)
    (ha : 0 < a) (hl : 0 ≤ l) (hr : r ≤ 1) (hf : ∀ x ∈ Icc l r, 0 < f x)
    {hi : ℝ} (hhi : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi) {G F : Set ℝ} (hG : MeasurableSet G)
    (hF : MeasurableSet F) (hGF : G ∪ F = Icc l r) {T k : ℕ} (hT : 0 < T) (hk : 0 < k)
    (hθ : θ ≠ 0) :
    |(∫ x in G, gainAt a f g θ T k x) - ∫ x in Icc l r, rateAt ω a f g x| ≤
      (∫ x in Ioc l r, {x | g x ≠ 0}.indicator
        (fun x => |gainAt a f g θ T k x - rateAt ω a f g x|) x) +
      hi/a * (volume.real {x ∈ G | g x = 0} + volume.real {x ∈ F | g x ≠ 0}) := by
  have hS1 : Ioc l r ⊆ Ioc 0 1 := Ioc_subset_Ioc hl hr
  have hS2 : Ioc l r ⊆ Icc l r := Ioc_subset_Icc_self
  have hle : volume.restrict (Ioc l r) ≤ volume.restrict (Ioc 0 1) :=
    Measure.restrict_mono hS1 le_rfl
  have hGs : G ⊆ Icc l r := hGF ▸ subset_union_left
  have hu : AEStronglyMeasurable (gainAt a f g θ T k) (volume.restrict (Ioc l r)) :=
    ((gainAt_aemeas hD a θ T k).mono_measure hle).aestronglyMeasurable
  have hv : AEStronglyMeasurable (rateAt ω a f g) (volume.restrict (Ioc l r)) :=
    (rateAt_aemeas hD hω hs ha measurableSet_Ioc hS1
      fun x hx => hf x (hS2 hx)).aestronglyMeasurable
  have hbound {x : ℝ} (hx : x ∈ Ioc l r) : f x/a ≤ hi/a := by
    have := hhi x (Ioc_subset_Icc_self (hS1 hx)); gcongr
  have iu : IntegrableOn (gainAt a f g θ T k) (Ioc l r) := by
    refine Integrable.mono' (integrable_const (hi/a)) hu ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (gainAt_nonneg hD ha hθ T k x)]
    exact (gainAt_le hD ha hθ hT hk x).trans (hbound hx)
  have iv : IntegrableOn (rateAt ω a f g) (Ioc l r) := by
    refine Integrable.mono' (integrable_const (hi/a)) hv ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (rateAt_nonneg hω ha (hf x (hS2 hx)))]
    exact (rateAt_le hω ha (hf x (hS2 hx))).trans (hbound hx)
  have hz : MeasurableSet {x | g x ≠ 0} := hgm (measurableSet_singleton (0:ℝ)).compl
  have hz' : MeasurableSet {x | g x = 0} := hgm (measurableSet_singleton (0:ℝ))
  let P : Set ℝ := {x ∈ G | g x = 0}
  let Q : Set ℝ := {x ∈ F | g x ≠ 0}
  have hP : MeasurableSet P := hG.inter hz'
  have hQ : MeasurableSet Q := hF.inter hz
  have hfin {S : Set ℝ} (h : S ⊆ Icc l r) : volume S ≠ ⊤ :=
    measure_ne_top_of_subset h (by simp)
  have hPs : P ⊆ Icc l r := fun x hx => hGs hx.1
  have hQs : Q ⊆ Icc l r := fun x hx => hGF ▸ .inr hx.1
  have hc0 : 0 ≤ hi/a := div_nonneg ((hD.nonneg 0).trans (hhi 0 ⟨le_rfl, zero_le_one⟩)) ha.le
  have iP : IntegrableOn (P.indicator fun _ => hi/a) (Ioc l r) :=
    (integrable_const _).indicator hP
  have iQ : IntegrableOn (Q.indicator fun _ => hi/a) (Ioc l r) :=
    (integrable_const _).indicator hQ
  have iW : IntegrableOn ({x | g x ≠ 0}.indicator
      fun x => |gainAt a f g θ T k x - rateAt ω a f g x|) (Ioc l r) :=
    (iu.sub iv).abs.indicator hz
  have e1 : ∫ x in G, gainAt a f g θ T k x =
      ∫ x in Ioc l r, G.indicator (gainAt a f g θ T k) x := by
    rw [setIntegral_indicator hG]
    refine setIntegral_congr_set ?_
    filter_upwards [Measure.ae_ne volume l] with x hx
    exact ⟨fun h => ⟨⟨(hGs h).1.lt_of_ne hx.symm, (hGs h).2⟩, h⟩, fun h => h.2⟩
  rw [e1, integral_Icc_eq_integral_Ioc, ← integral_sub (iu.indicator hG) iv]
  refine (abs_integral_le_integral_abs).trans ?_
  have hpt : ∀ x ∈ Ioc l r, |G.indicator (gainAt a f g θ T k) x - rateAt ω a f g x| ≤
      ({x | g x ≠ 0}.indicator (fun x => |gainAt a f g θ T k x - rateAt ω a f g x|) x +
        P.indicator (fun _ => hi/a) x) + Q.indicator (fun _ => hi/a) x := by
    intro x hx
    have u0 := gainAt_nonneg hD ha hθ T k x
    have u1 := (gainAt_le hD ha hθ hT hk x).trans (hbound hx)
    have v0 := rateAt_nonneg (g := g) hω ha (hf x (hS2 hx))
    have v1 := (rateAt_le (g := g) hω ha (hf x (hS2 hx))).trans (hbound hx)
    have p0 : 0 ≤ P.indicator (fun _ => hi/a) x := indicator_nonneg (fun _ _ => hc0) _
    have q0 : 0 ≤ Q.indicator (fun _ => hi/a) x := indicator_nonneg (fun _ _ => hc0) _
    by_cases hg : g x = 0
    · have hw : {x | g x ≠ 0}.indicator
          (fun x => |gainAt a f g θ T k x - rateAt ω a f g x|) x = 0 :=
        indicator_of_notMem (show x ∉ {x | g x ≠ 0} from fun h => h hg) _
      rw [hw, rateAt_zero ω a hg, sub_zero, zero_add]
      by_cases hGx : x ∈ G
      · rw [indicator_of_mem hGx, abs_of_nonneg u0,
          indicator_of_mem (show x ∈ P from ⟨hGx, hg⟩)]
        linarith
      · rw [indicator_of_notMem hGx, abs_zero]; positivity
    · rw [indicator_of_mem (show x ∈ {x | g x ≠ 0} from hg)]
      by_cases hGx : x ∈ G
      · rw [indicator_of_mem hGx]; linarith
      · have hFx : x ∈ F := ((hGF ▸ hS2 hx : x ∈ G ∪ F)).resolve_left hGx
        rw [indicator_of_notMem hGx, zero_sub, abs_neg, abs_of_nonneg v0,
          indicator_of_mem (show x ∈ Q from ⟨hFx, hg⟩)]
        linarith [abs_nonneg (gainAt a f g θ T k x - rateAt ω a f g x)]
  refine (setIntegral_mono_on ((iu.indicator hG).sub iv).abs ((iW.add iP).add iQ)
    measurableSet_Ioc hpt).trans ?_
  have hset {S : Set ℝ} (hS : MeasurableSet S) (h : S ⊆ Icc l r) :
      ∫ x in Ioc l r, S.indicator (fun _ => hi/a) x ≤ hi/a*volume.real S := by
    rw [setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right (hfin h)) hc0
  have e2 := integral_add (iW.add iP) iQ
  have e3 := integral_add iW iP
  simp only [Pi.add_apply] at e2 e3 ⊢
  rw [e2, e3, mul_add]
  linarith [hset hP hPs, hset hQ hQs]

/-- **Steep and flat pieces for one density.** The number c, the tilt η and the lengths T₀ are
chosen before the bound ς for the slopes. -/
theorem split_rate (h : H1Density f) (hω : IsTubeDensity ω) (hs : TiltScale) (ha : 0 < a)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hf : ∀ x ∈ Icc l r, 0 < f x) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    ∃ (c η : ℝ) (T₀ : ℕ), 0 < c ∧ 0 < η ∧ 0 < T₀ ∧ ∀ ς : ℝ, 0 < ς →
      ∃ (I : Finset (ℝ × ℝ)) (α : ℝ × ℝ → ℝ), Family I ∧ cover I = Icc l r ∧
        Atlas (deriv f) c ς (atlasOf (steepPieces I α c) α) ∧
        ∫ x in cover (flatPieces I α c), (f x * |deriv f x|)^(2/3:ℝ) ≤ ϱ ∧
        ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ η → ∀ T k : ℕ, T₀ ≤ T → T₀ ≤ k →
          |(∫ x in cover (steepPieces I α c), gainRate a θ T k (deriv f x) (f x)) -
            ∫ x in l..r, tubeRate ω a |deriv f x| (f x)| ≤ ϱ := by
  classical
  have hD := h.dens
  set g := (Ioc (0:ℝ) 1).indicator (deriv f) with hg
  have hgm : Measurable g := (measurable_deriv f).indicator measurableSet_Ioc
  have hgi : Integrable g := slope_integrable h
  have hsub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
  have hf' : ∀ x ∈ Icc l r, 0 < ext f x := fun x hx => by rw [ext_eq (hsub hx)]; exact hf x hx
  obtain ⟨hi, hhi⟩ := (isCompact_Icc.image hD.cont).bddAbove (s := ext f '' Icc (0:ℝ) 1)
  have hhi' (x) (hx : x ∈ Icc (0:ℝ) 1) : ext f x ≤ hi := hhi ⟨x, hx, rfl⟩
  have hi0 : 0 ≤ hi := (hD.nonneg 0).trans (hhi' 0 ⟨le_rfl, zero_le_one⟩)
  let ϱ' := ϱ/(4*(hi/a+1))
  have hϱ' : 0 < ϱ' := by positivity
  have hϱa : hi/a*(ϱ'+ϱ') ≤ ϱ/2 := by
    have h1 : ϱ'*(4*(hi/a+1)) = ϱ := by simp only [ϱ']; field_simp
    nlinarith
  have hϱϱ : ϱ' ≤ ϱ := div_le_self hϱ.le (by have : 0 ≤ hi/a := by positivity
                                             linarith)
  obtain ⟨c, hc, hsplit⟩ := exists_split hD hgm hgi hl hlr hr hϱ'
  obtain ⟨η, T₀, hη, hT₀, hmean⟩ := gain_mean_near hD hω hs ha measurableSet_Ioc
    (Ioc_subset_Ioc hl hr) (fun x hx => hf' x (Ioc_subset_Icc_self hx)) (half_pos hϱ)
  refine ⟨c, η, T₀, hc, hη, hT₀, fun ς hς => ?_⟩
  obtain ⟨I, α, hI, hcov, hdev, hz1, hz2, hrisk⟩ := hsplit ς hς
  have hcs {J : Finset (ℝ × ℝ)} (hJ : J ⊆ I) : cover J ⊆ Icc l r := by
    rw [← hcov]; intro x hx
    obtain ⟨p, hp, h2⟩ := mem_cover.mp hx
    exact mem_cover.mpr ⟨p, hJ hp, h2⟩
  have hst : cover (steepPieces I α c) ⊆ Icc l r := hcs (Finset.filter_subset _ _)
  have hfl : cover (flatPieces I α c) ⊆ Icc l r := hcs (Finset.filter_subset _ _)
  have hGF : cover (steepPieces I α c) ∪ cover (flatPieces I α c) = Icc l r := by
    refine subset_antisymm (union_subset hst hfl) fun x hx => ?_
    rw [← hcov] at hx
    obtain ⟨p, hp, h2⟩ := mem_cover.mp hx
    by_cases h3 : c ≤ |α p|
    · exact .inl (mem_cover.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h3⟩, h2⟩)
    · exact .inr (mem_cover.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, h3⟩, h2⟩)
  -- on [0,1] the extensions agree with f and f' except at zero
  have hcongr {S : Set ℝ} (hS : S ⊆ Icc l r) (hSm : MeasurableSet S) (Q : ℝ → ℝ → ℝ) :
      ∫ x in S, Q (g x) (ext f x) = ∫ x in S, Q (deriv f x) (f x) := by
    refine setIntegral_congr_ae hSm ?_
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx hxS
    have h1 := hsub (hS hxS)
    rw [ext_eq h1, hg, indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨h1.1.lt_of_ne hx.symm, h1.2⟩)]
  refine ⟨I, α, hI, hcov, ⟨fun e he => ?_, fun e he => ?_, ?_⟩, ?_, fun θ hθ hθη T k hT hk => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_atlasOf.mp he
    exact (hI.mem p (Finset.mem_filter.mp hp).1).2.1.le
  · obtain ⟨p, hp, rfl⟩ := mem_atlasOf.mp he
    exact (Finset.mem_filter.mp hp).2
  · rw [atlasOf, Finset.sum_map]
    refine le_trans ?_ hdev
    refine (Finset.sum_le_sum_of_subset_of_nonneg (s := steepPieces I α c)
      (f := fun p => ∫ x in p.1..p.2, |deriv f x - α p|)
      (Finset.filter_subset _ _) fun p hp _ => ?_).trans_eq ?_
    · exact intervalIntegral.integral_nonneg_of_forall (hI.mem p hp).2.1.le fun _ => abs_nonneg _
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hm := hI.mem p hp
      exact (slope_dev hm.1 hm.2.1.le hm.2.2 _).symm
  · rw [← hcongr hfl (cover_closed _).measurableSet
      fun u v => (v * |u|)^(2/3:ℝ)]
    exact hrisk.trans hϱϱ
  · have h1 := gain_compare hD hgm hω hs ha hl hr hf' hhi' (cover_closed _).measurableSet
      (cover_closed _).measurableSet hGF (hT₀.trans_le hT) (hT₀.trans_le hk) hθ
    have h2 := hmean θ hθ hθη T k hT hk
    have h3 : hi/a*(volume.real {x ∈ cover (steepPieces I α c) | g x = 0} +
        volume.real {x ∈ cover (flatPieces I α c) | g x ≠ 0}) ≤ hi/a*(ϱ'+ϱ') := by gcongr
    have e1 := hcongr hst
      (cover_closed _).measurableSet fun u v => gainRate a θ T k u v
    have e2 := hcongr subset_rfl measurableSet_Icc fun u v => tubeRate ω a |u| v
    rw [intervalIntegral.integral_of_le hlr.le, ← integral_Icc_eq_integral_Ioc, ← e1, ← e2]
    exact h1.trans (by linarith)

end OracleCount.SharpCount
