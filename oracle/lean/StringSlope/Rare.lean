module

public import StringSlope.Gaps
public import TautString.NoiseSmall
import Mathlib.Tactic

/-! # Runs of many faces are rare

The sample contains a run of length K in [u,v] if the faces of a convex minorant (s = 1) or of a
concave majorant (s = -1) between its observations in [u,v] contain K consecutive ones. If the
density were constant on [u,v] this would have probability at most `runBound n K`. A comparison of
densities gives the same for f if n ∫ (f-a)² ≤ aK/2 on [u,v], where a is the mean of f there. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot

variable {n K : ℕ} {f : ℝ → ℝ} {u v a s : ℝ}

/-! ### Products -/

theorem lintegral_prod_coord : ∀ {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ] {g : Fin n → ℝ → ℝ≥0∞},
    (∀ i, Measurable (g i)) → ∫⁻ x : Fin n → ℝ, ∏ i, g i (x i) ∂Measure.pi (fun _ => μ) =
      ∏ i, ∫⁻ t, g i t ∂μ
  | 0, _, _, _, _ => by simp
  | n+1, μ, _, g, hg => by
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    rw [← h1.lintegral_comp (f := fun x => ∏ i, g i (x i)) (Finset.measurable_fun_prod _
      fun i _ => (hg i).comp (measurable_pi_apply i))]
    have h2 (z : ℝ × (Fin n → ℝ)) :
        ∏ i, g i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm z i) =
          g 0 z.1 * ∏ i : Fin n, g i.succ (z.2 i) := by
      rw [Fin.prod_univ_succ]; rfl
    simp only [h2]
    rw [lintegral_prod_mul (f := g 0) (g := fun x : Fin n → ℝ => ∏ i, g i.succ (x i))
      (hg 0).aemeasurable (Finset.measurable_fun_prod _ fun i _ =>
        (hg i.succ).comp (measurable_pi_apply i)).aemeasurable,
      lintegral_prod_coord fun i => hg i.succ, Fin.prod_univ_succ]

theorem pi_density {g : ℝ → ℝ≥0∞} (hg : Measurable g) [SigmaFinite (volume.withDensity g)] (n : ℕ) :
    Measure.pi (fun _ : Fin n => volume.withDensity g) =
      (volume : Measure (Fin n → ℝ)).withDensity fun x => ∏ l, g (x l) := by
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (.univ_pi hS)]
  have h1 (x : Fin n → ℝ) : (univ.pi S).indicator (fun x => ∏ l, g (x l)) x =
      ∏ l, (S l).indicator g (x l) := by
    by_cases hx : x ∈ univ.pi S
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun l _ => (indicator_of_mem (hx l trivial) _).symm
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      obtain ⟨l, hl⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ l) (indicator_of_notMem hl _)).symm
  simp only [h1]
  rw [volume_pi, lintegral_prod_coord fun l => hg.indicator (hS l)]
  exact Finset.prod_congr rfl fun l _ => by
    rw [lintegral_indicator (hS l), withDensity_apply _ (hS l)]

/-! ### Every order of the sample -/

/-- The sample contains a run of length K in [u,v]. -/
def RunIn (s : ℝ) (K : ℕ) (u v : ℝ) (X : Fin n → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (p q : Fin n), p ≤ q ∧
    X ∘ σ ∈ region n (Icc u v) p q ∧ HasRun s K p q (X ∘ σ)

theorem region_measurable (p q : ℕ) : MeasurableSet (region n (Icc u v) p q) := by
  have e : region n (Icc u v) p q = (⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {y | y i < y j}) ∩
      ⋂ l : Fin n, {y | y l ∈ Icc u v ↔ p ≤ l.val ∧ l.val ≤ q} := by
    ext y; simp only [region, StrictMono, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter (.iInter fun l => ?_)
  exact (measurable_pi_apply l measurableSet_Icc).iff (.const _)

/-- The samples with order σ and the observations p, …, q in [u,v]. -/
def cell (u v : ℝ) (i : Equiv.Perm (Fin n) × Fin n × Fin n) : Set (Fin n → ℝ) :=
  {X | i.2.1 ≤ i.2.2 ∧ X ∘ i.1 ∈ region n (Icc u v) i.2.1 i.2.2}

theorem cell_measurable (i : Equiv.Perm (Fin n) × Fin n × Fin n) :
    MeasurableSet (cell u v i) :=
  (MeasurableSet.const _).inter
    ((volume_measurePreserving_pi_perm i.1).measurable (region_measurable _ _))

theorem cell_disjoint : Pairwise (Function.onFun Disjoint (cell (n := n) u v)) := by
  rintro ⟨σ, p, q⟩ ⟨σ', p', q'⟩ hne
  refine disjoint_left.mpr ?_
  rintro X ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  apply hne
  dsimp only at h1 h2 h3 h1' h2' h3'
  have e : σ = σ' := by
    have hm : StrictMono (σ'.trans σ.symm) := by
      intro i j hij
      by_contra! hle
      have h4 := h2.monotone hle
      simp only [Function.comp, Equiv.trans_apply, Equiv.apply_symm_apply] at h4
      exact absurd (h2' hij) (not_lt.mpr h4)
    have h7 := Subsingleton.elim (hm.orderIsoOfSurjective _ (Equiv.surjective _)) (OrderIso.refl _)
    ext j
    have h8 := congrArg (fun g : Fin n ≃o Fin n => g j) h7
    have h9 : σ.symm (σ' j) = j := h8
    rw [σ.symm_apply_eq.mp h9]
  subst e
  have e1 := (h3 p).mpr ⟨le_rfl, h1⟩
  have e2 := (h3 q).mpr ⟨h1, le_rfl⟩
  have e3 := (h3' p').mpr ⟨le_rfl, h1'⟩
  have e4 := (h3' q').mpr ⟨h1', le_rfl⟩
  have e5 := (h3' p).mp e1
  have e6 := (h3' q).mp e2
  have e7 := (h3 p').mp e3
  have e8 := (h3 q').mp e4
  rw [show p = p' from Fin.ext (by omega), show q = q' from Fin.ext (by omega)]

theorem runIn_eq (s : ℝ) (K : ℕ) (u v : ℝ) : {X : Fin n → ℝ | RunIn s K u v X} =
    ⋃ i : Equiv.Perm (Fin n) × Fin n × Fin n,
      cell u v i ∩ {X | HasRun s K i.2.1 i.2.2 (X ∘ i.1)} := by
  ext X
  simp only [RunIn, cell, mem_ofPred_eq, mem_iUnion, mem_inter_iff, Prod.exists]
  exact exists_congr fun σ => exists_congr fun p => exists_congr fun q => by tauto

theorem runIn_measurable (s : ℝ) (K : ℕ) (u v : ℝ) :
    MeasurableSet {X : Fin n → ℝ | RunIn s K u v X} := by
  rw [runIn_eq]
  exact .iUnion fun i => (cell_measurable i).inter
    ((volume_measurePreserving_pi_perm i.1).measurable (hasRun_measurable s K _ _))

/-- The bound for a density that is constant on [u,v]. -/
theorem run_const (hs : s ≠ 0) {g : ℝ → ℝ≥0∞} (hgm : Measurable g) {c : ℝ≥0∞}
    (hc : ∀ x ∈ Icc u v, g x = c) :
    ∫⁻ X in {X : Fin n → ℝ | RunIn s K u v X}, ∏ l, g (X l) ≤
      ENNReal.ofReal (runBound n K) * (∫⁻ t, g t) ^ n := by
  have hw : Measurable fun X : Fin n → ℝ => ∏ l, g (X l) :=
    Finset.measurable_fun_prod _ fun l _ => hgm.comp (measurable_pi_apply l)
  -- a change of the order
  have key (i : Equiv.Perm (Fin n) × Fin n × Fin n) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
      ∫⁻ X in (fun X : Fin n → ℝ => X ∘ i.1) ⁻¹' S, ∏ l, g (X l) = ∫⁻ y in S, ∏ l, g (y l) := by
    rw [← (volume_measurePreserving_pi_perm i.1).setLIntegral_comp_preimage hS hw]
    refine lintegral_congr fun X => ?_
    exact (Equiv.prod_comp i.1 fun l => g (X l)).symm
  have h1 (i : Equiv.Perm (Fin n) × Fin n × Fin n) :
      ∫⁻ X in cell u v i ∩ {X | HasRun s K i.2.1 i.2.2 (X ∘ i.1)}, ∏ l, g (X l) ≤
        ENNReal.ofReal (runBound n K) * ∫⁻ X in cell u v i, ∏ l, g (X l) := by
    by_cases hi : i.2.1 ≤ i.2.2
    · have e1 : cell u v i = (fun X : Fin n → ℝ => X ∘ i.1) ⁻¹'
          region n (Icc u v) i.2.1 i.2.2 := by
        ext X; simp [cell, hi]
      rw [show cell u v i ∩ {X | HasRun s K i.2.1 i.2.2 (X ∘ i.1)} =
          (fun X : Fin n → ℝ => X ∘ i.1) ⁻¹' (region n (Icc u v) i.2.1 i.2.2 ∩
            {y | HasRun s K i.2.1 i.2.2 y}) by rw [e1]; rfl, e1,
        key i ((region_measurable _ _).inter (hasRun_measurable s K _ _)),
        key i (region_measurable _ _)]
      exact run_region hs hgm hc _ _ (region_measurable _ _)
    · have e1 : cell u v i = ∅ := by ext X; simp [cell, hi]
      simp [e1]
  rw [runIn_eq]
  calc _ ≤ ∑' i, ∫⁻ X in cell u v i ∩ {X | HasRun s K i.2.1 i.2.2 (X ∘ i.1)}, ∏ l, g (X l) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' i, ENNReal.ofReal (runBound n K) * ∫⁻ X in cell u v i, ∏ l, g (X l) :=
        tsum_le_tsum h1
    _ = ENNReal.ofReal (runBound n K) * ∫⁻ X in ⋃ i, cell u v i, ∏ l, g (X l) := by
        rw [ENNReal.tsum_mul_left, lintegral_iUnion cell_measurable cell_disjoint]
    _ ≤ ENNReal.ofReal (runBound n K) * ∫⁻ X : Fin n → ℝ, ∏ l, g (X l) := by
        gcongr; exact Measure.restrict_le_self
    _ = _ := by
        rw [volume_pi, lintegral_prod_coord fun _ => hgm, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

/-! ### Comparison of densities -/

/-- **A window with K faces has a slope.** -/
theorem run_rare (h : H1Density f) (hs : s ≠ 0) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ha : 0 < a)
    (hm : ∫ x in u..v, f x = a * (v-u))
    (hK : n * ∫ x in u..v, (f x - a)^2 ≤ a * K / 2) :
    sampleLaw f n {X | RunIn s K u v X} ≤
      ENNReal.ofReal (Real.exp K * runBound n K + Real.exp (-(K/2))) := by
  have hprob := h.prob
  have hD := h.dens
  let F : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (ext f)
  have hFm : Measurable F := hD.cont.measurable.indicator measurableSet_Ioc
  have hF0 (x) : 0 ≤ F x := indicator_nonneg (fun x _ => hD.nonneg x) x
  let g (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (F x)
  have hgm : Measurable g := hFm.ennreal_ofReal
  have hlaw : densLaw f = volume.withDensity g := by
    rw [← h.law_ext, densLaw, ← withDensity_indicator measurableSet_Ioc]
    congr 1; funext x
    simp only [g, F, indicator_apply]; split_ifs <;> simp
  have hsf : SigmaFinite (volume.withDensity g) := by rw [← hlaw]; infer_instance
  let S : Set ℝ := Ioc u v
  have hS : MeasurableSet S := measurableSet_Ioc
  have hS1 : S ⊆ Ioc 0 1 := Ioc_subset_Ioc hu hv
  -- the density that is constant on the window, and the quotient
  let G (x : ℝ) : ℝ := if x ∈ Icc u v then a else F x
  let H (x : ℝ) : ℝ := if x ∈ Icc u v then F x ^ 2 / a else F x
  have hGm : Measurable G := Measurable.ite measurableSet_Icc measurable_const hFm
  have hHm : Measurable H := Measurable.ite measurableSet_Icc ((hFm.pow_const 2).div_const _) hFm
  have hG0 (x) : 0 ≤ G x := by simp only [G]; split_ifs; exacts [ha.le, hF0 x]
  have hH0 (x) : 0 ≤ H x := by
    simp only [H]; split_ifs; exacts [div_nonneg (sq_nonneg _) ha.le, hF0 x]
  have hGH (x) : F x ^ 2 = G x * H x := by
    simp only [G, H]; split_ifs
    · field_simp
    · ring
  have hFi : Integrable F := (hD.cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self :
    IntegrableOn (ext f) (Ioc 0 1)).integrable_indicator measurableSet_Ioc
  have hF1 : ∫ x, F x = 1 := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact hD.mass
  have hFS : ∀ x ∈ S, F x = f x := fun x hx => by
    simp only [F, indicator_of_mem (hS1 hx)]; exact ext_eq (Ioc_subset_Icc_self (hS1 hx))
  have hae : ∀ᵐ x : ℝ, x ≠ u := by simp [ae_iff, measure_singleton]
  have hIS : ∀ {x}, x ≠ u → (x ∈ Icc u v ↔ x ∈ S) := fun {x} hx =>
    ⟨fun h => ⟨h.1.lt_of_ne' hx, h.2⟩, fun h => ⟨h.1.le, h.2⟩⟩
  have hfi : IntervalIntegrable (ext f) volume u v := hD.cont.intervalIntegrable _ _
  have hfi2 : IntervalIntegrable (fun x => ext f x ^ 2) volume u v :=
    (hD.cont.pow 2).intervalIntegrable _ _
  have hcong (φ : ℝ → ℝ) : ∫ x in u..v, φ (f x) = ∫ x in u..v, φ (ext f x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le huv.le] at hx
      simp only [ext_eq (f := f) (show x ∈ Icc (0:ℝ) 1 from ⟨hu.trans hx.1, hx.2.trans hv⟩)]
  have hm' : ∫ x in u..v, ext f x = a * (v-u) := by rw [← hm]; exact (hcong id).symm
  -- their integrals
  have eG : ∀ᵐ x, G x = F x + S.indicator (fun x => a - ext f x) x := by
    filter_upwards [hae] with x hx
    by_cases hxS : x ∈ S
    · simp only [G, ite_eq_left ((hIS hx).mpr hxS), indicator_of_mem hxS, F,
        indicator_of_mem (hS1 hxS)]; ring
    · simp only [G, ite_eq_right (mt (hIS hx).mp hxS), indicator_of_notMem hxS]; ring
  have eH : ∀ᵐ x, H x = F x + S.indicator (fun x => ext f x ^ 2 / a - ext f x) x := by
    filter_upwards [hae] with x hx
    by_cases hxS : x ∈ S
    · simp only [H, ite_eq_left ((hIS hx).mpr hxS), indicator_of_mem hxS, F,
        indicator_of_mem (hS1 hxS)]; ring
    · simp only [H, ite_eq_right (mt (hIS hx).mp hxS), indicator_of_notMem hxS]; ring
  have i1 : IntervalIntegrable (fun x => a - ext f x) volume u v := intervalIntegrable_const.sub hfi
  have i2 : IntervalIntegrable (fun x => ext f x ^ 2 / a - ext f x) volume u v :=
    (hfi2.div_const a).sub hfi
  have j1 : Integrable (S.indicator fun x => a - ext f x) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mp i1).integrable_indicator hS
  have j2 : Integrable (S.indicator fun x => ext f x ^ 2 / a - ext f x) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).mp i2).integrable_indicator hS
  have hGi : Integrable G := (hFi.add j1).congr (eG.mono fun x hx => hx.symm)
  have hHi : Integrable H := (hFi.add j2).congr (eH.mono fun x hx => hx.symm)
  have IG : ∫ x, G x = 1 := by
    rw [integral_congr_ae eG, integral_add hFi j1, hF1, integral_indicator hS,
      ← intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_sub
      intervalIntegrable_const hfi, hm']
    simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have IH : ∫ x, H x = 1 + (∫ x in u..v, (f x - a)^2) / a := by
    rw [integral_congr_ae eH, integral_add hFi j2, hF1, integral_indicator hS,
      ← intervalIntegral.integral_of_le huv.le]
    congr 1
    rw [hcong fun y => (y-a)^2, ← intervalIntegral.integral_div]
    have e3 (x : ℝ) : (ext f x - a)^2 / a = (ext f x ^ 2 / a - ext f x) + (a - ext f x) := by
      field_simp; ring
    simp only [e3]
    rw [intervalIntegral.integral_add i2 i1, intervalIntegral.integral_sub
      intervalIntegrable_const hfi, hm']
    simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have LG : ∫⁻ x, ENNReal.ofReal (G x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0), IG, ENNReal.ofReal_one]
  have LH : ∫⁻ x, ENNReal.ofReal (H x) = ENNReal.ofReal (1 + (∫ x in u..v, (f x - a)^2) / a) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ hH0), IH]
  set χ := (∫ x in u..v, (f x - a)^2) / a
  have hχ0 : 0 ≤ χ := div_nonneg (intervalIntegral.integral_nonneg huv.le fun _ _ => sq_nonneg _) ha.le
  have hχ : n * χ ≤ K/2 := by
    simp only [χ]; rw [← mul_div_assoc, div_le_iff₀ ha]; linarith
  -- the pointwise comparison
  have hpt (X : Fin n → ℝ) : ∏ l, g (X l) ≤ ENNReal.ofReal (Real.exp K) *
      ∏ l, ENNReal.ofReal (G (X l)) + ENNReal.ofReal (Real.exp (-K)) *
        ∏ l, ENNReal.ofReal (H (X l)) := by
    simp only [g]
    rw [← ENNReal.ofReal_prod_of_nonneg fun l _ => hF0 _,
      ← ENNReal.ofReal_prod_of_nonneg fun l _ => hG0 _,
      ← ENNReal.ofReal_prod_of_nonneg fun l _ => hH0 _, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
        (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun l _ => hG0 _))
        (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun l _ => hH0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (∏ l, F (X l))^2 = (∏ l, G (X l)) * ∏ l, H (X l) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ => hGH _
    have h2 : 0 ≤ ∏ l, G (X l) := Finset.prod_nonneg fun l _ => hG0 _
    have h3 : 0 ≤ ∏ l, H (X l) := Finset.prod_nonneg fun l _ => hH0 _
    have h4 : Real.exp K * Real.exp (-K) = 1 := by rw [← Real.exp_add]; simp
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [h1]
    nlinarith [sq_nonneg (Real.exp K * (∏ l, G (X l)) - Real.exp (-K) * ∏ l, H (X l)),
      mul_nonneg h2 h3]
  have hE := runIn_measurable (n := n) s K u v
  have e0 : sampleLaw f n = Measure.pi fun _ : Fin n => densLaw f := by unfold sampleLaw iidLaw; rfl
  rw [e0, hlaw, pi_density hgm, withDensity_apply _ hE]
  have mG : Measurable fun X : Fin n → ℝ => ∏ l, ENNReal.ofReal (G (X l)) :=
    Finset.measurable_fun_prod _ fun l _ => hGm.ennreal_ofReal.comp (measurable_pi_apply l)
  have mH : Measurable fun X : Fin n → ℝ => ∏ l, ENNReal.ofReal (H (X l)) :=
    Finset.measurable_fun_prod _ fun l _ => hHm.ennreal_ofReal.comp (measurable_pi_apply l)
  have b1 := run_const (n := n) (K := K) hs hGm.ennreal_ofReal (u := u) (v := v)
    (c := ENNReal.ofReal a) fun x hx => by simp only [G, ite_eq_left hx]
  rw [LG, one_pow, mul_one] at b1
  have b2 : ∫⁻ X in {X : Fin n → ℝ | RunIn s K u v X}, ∏ l, ENNReal.ofReal (H (X l)) ≤
      ENNReal.ofReal (Real.exp (K/2)) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [volume_pi, lintegral_prod_coord fun _ => hHm.ennreal_ofReal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, LH, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1+χ)^n ≤ (Real.exp χ)^n := by gcongr; linarith [Real.add_one_le_exp χ]
      _ = Real.exp (n*χ) := by rw [← Real.exp_natCast_mul]
      _ ≤ _ := Real.exp_le_exp.mpr hχ
  calc _ ≤ ∫⁻ X in {X : Fin n → ℝ | RunIn s K u v X}, (ENNReal.ofReal (Real.exp K) *
        ∏ l, ENNReal.ofReal (G (X l)) + ENNReal.ofReal (Real.exp (-K)) *
          ∏ l, ENNReal.ofReal (H (X l))) := lintegral_mono hpt
    _ ≤ ENNReal.ofReal (Real.exp K) * ENNReal.ofReal (runBound n K) +
        ENNReal.ofReal (Real.exp (-K)) * ENNReal.ofReal (Real.exp (K/2)) := by
      rw [lintegral_add_left (mG.const_mul _), lintegral_const_mul _ mG, lintegral_const_mul _ mH]
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ENNReal.ofReal_add
          (mul_nonneg (Real.exp_pos _).le (runBound_nonneg _ _)) (Real.exp_pos _).le]
      congr 3; ring

end OracleCount.StringSlope
