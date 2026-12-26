module

public import CantorBins.SmoothBump
public import CantorBins.SmoothStable
public import TameBins.ExampleCriteria
import Mathlib.Tactic

/-!
# One stage: finitely many bumps on [0,1]

`dens u` is the density `1 + u` on [0,1]. In a stage (`Fine`) the function `u` is a multiple of a
bump in each of finitely many disjoint gaps, and 0 elsewhere. The stages are in the class of the gap
law (`Fine.shape`). Their flat intervals are the intervals between the gaps (`Fine.short`,
`Fine.flat`).
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace CantorBins.Bumps
open TameBins

variable {u : ℝ → ℝ} {κ : ℝ} {G : Finset (ℝ × ℝ)} {J J' : ℝ × ℝ} {x y : ℝ}

/-- The density `1 + u` on [0,1]. -/
def dens (u : ℝ → ℝ) : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x => 1 + u x

theorem dens_eq (h : x ∈ Icc (0 : ℝ) 1) : dens u x = 1 + u x := indicator_of_mem h _

theorem dens_zero (h : x ∉ Icc (0 : ℝ) 1) : dens u x = 0 := indicator_of_notMem h _

theorem dens_integral (hu : Continuous u) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    prim (dens u) x = x + ∫ t in (0 : ℝ)..x, u t := by
  have e : prim (dens u) x = ∫ t in (0 : ℝ)..x, (1 + u t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le h0] at ht; exact dens_eq ⟨ht.1, ht.2.trans h1⟩
  rw [e, intervalIntegral.integral_add intervalIntegrable_const (hu.intervalIntegrable _ _)]
  simp

/-- **A small `u` with integral 0 gives a density with a small slope.** -/
theorem nice_dens (hu : ContDiff ℝ ∞ u) (h0 : ∫ t in (0 : ℝ)..1, u t = 0)
    (h1 : ∀ x, |u x| ≤ 1 / 100) (h2 : ∀ x, |deriv u x| ≤ 1 / 100) : Nice (dens u) := by
  have hc : Continuous fun x => 1 + u x := continuous_const.add hu.continuous
  have hi : Integrable (dens u) :=
    (integrable_indicator_iff measurableSet_Icc).2
      (hc.continuousOn.integrableOn_compact isCompact_Icc)
  refine ⟨⟨hc.measurable.indicator measurableSet_Icc, fun x => ?_, hi, ?_⟩,
    ⟨isClosed_Icc, ordConnected_Icc, fun x => dens_zero⟩, hi, fun x hx y hy => ?_⟩
  · exact indicator_nonneg (fun x _ => by linarith [(abs_le.1 (h1 x)).1]) x
  · have k := dens_integral hu.continuous zero_le_one le_rfl
    rw [h0, add_zero, prim, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at k
    rw [← k, setIntegral_eq_integral_of_forall_compl_eq_zero fun x => dens_zero]
  · rw [dens_eq hx, dens_eq hy, add_sub_add_left_eq_sub]
    exact convex_univ.norm_image_sub_le_of_norm_deriv_le (f := u)
      (fun x _ => (hu.differentiable (by simp)) x) (fun x _ => h2 x) (mem_univ y) (mem_univ x)

/-- The gap `J`, with its left end and its length. -/
def gap (J : ℝ × ℝ) : Set ℝ := Icc J.1 (J.1 + J.2)

/-- The bump in the gap `J`. -/
def bumpAt (J : ℝ × ℝ) (x : ℝ) : ℝ := bump ((x - J.1) / J.2)

/-- One stage. -/
structure Fine (κ : ℝ) (G : Finset (ℝ × ℝ)) (u : ℝ → ℝ) : Prop where
  inside : ∀ J ∈ G, 0 < J.1 ∧ 0 < J.2 ∧ J.1 + J.2 < 1
  apart : ∀ J ∈ G, ∀ J' ∈ G, J ≠ J' → Disjoint (gap J) (gap J')
  smooth : ContDiff ℝ ∞ u
  off : ∀ x, (∀ J ∈ G, x ∉ gap J) → u x = 0
  on : ∀ J ∈ G, ∃ β : ℝ, β ≠ 0 ∧ ∀ x ∈ gap J, u x = β * bumpAt J x
  level : ∀ x ∈ Icc (0 : ℝ) 1, (∀ J ∈ G, x ∉ gap J) → ∫ t in (0 : ℝ)..x, u t = 0
  size : ∀ x, |u x| ≤ κ
  slope : ∀ x, |deriv u x| ≤ κ
  width : ∑ J ∈ G, J.2 ≤ κ

theorem Fine.nice (h : Fine κ G u) (hκ : κ ≤ 1 / 100) : Nice (dens u) :=
  nice_dens h.smooth (h.level 1 (by simp) fun J hJ hx => (h.inside J hJ).2.2.not_ge hx.2)
    (fun x => (h.size x).trans hκ) fun x => (h.slope x).trans hκ

theorem isClosed_gaps (G : Finset (ℝ × ℝ)) : IsClosed (⋃ J ∈ G, gap J) :=
  G.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc

/-- Off the gaps the density is 1 nearby. -/
theorem Fine.eventually_one (h : Fine κ G u) (hx : x ∈ Ioo (0 : ℝ) 1) (hG : ∀ J ∈ G, x ∉ gap J) :
    ∀ᶠ y in 𝓝 x, dens u y = 1 := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2, (isClosed_gaps G).isOpen_compl.mem_nhds
    (by simpa using hG)] with y hy hyG
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hyG
  rw [dens_eq (Ioo_subset_Icc_self hy), h.off y fun J hJ => hyG J hJ, add_zero]

/-- The derivatives in a gap. -/
theorem Fine.bent (h : Fine κ G u) : ∃ C : Finset ℝ, ∀ J ∈ G, ∀ x ∈ Ioo J.1 (J.1 + J.2),
    x ∉ C → deriv (dens u) x ≠ 0 ∧ deriv (deriv (dens u)) x ≠ 0 := by
  classical
  obtain ⟨C, hC⟩ := bump_bent
  refine ⟨G.biUnion fun J => C.image fun c => J.1 + J.2 * c, fun J hJ x hx hxC => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.inside J hJ
  obtain ⟨β, hβ, hu⟩ := h.on J hJ
  have hI : (x - J.1) / J.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hx.1) h2, (div_lt_one h2).2 (by linarith [hx.2])⟩
  obtain ⟨d1, d2⟩ := hC _ hI fun hc => hxC (Finset.mem_biUnion.2 ⟨J, hJ, Finset.mem_image.2
    ⟨_, hc, by field_simp; ring⟩⟩)
  have near : ∀ y ∈ Ioo J.1 (J.1 + J.2), dens u =ᶠ[𝓝 y] fun y => 1 + β * bump ((y - J.1) / J.2) :=
    fun y hy => Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz => by
      rw [dens_eq ⟨by linarith [hz.1], by linarith [hz.2]⟩, hu z (Ioo_subset_Icc_self hz)]; rfl
  have lin (y : ℝ) : HasDerivAt (fun y => (y - J.1) / J.2) (1 / J.2) y :=
    ((hasDerivAt_id y).sub_const _).div_const _
  have e1 (y : ℝ) (hy : y ∈ Ioo J.1 (J.1 + J.2)) :
      deriv (dens u) y = β * (deriv bump ((y - J.1) / J.2) * (1 / J.2)) := by
    rw [(near y hy).deriv_eq]
    have hb := ((bump_smooth.differentiable (by simp)) ((y - J.1) / J.2)).hasDerivAt
    exact ((HasDerivAt.comp y hb (lin y)).const_mul β |>.const_add 1).deriv
  have hw : 1 / J.2 ≠ 0 := one_div_ne_zero h2.ne'
  refine ⟨by rw [e1 x hx]; exact mul_ne_zero hβ (mul_ne_zero d1 hw), ?_⟩
  have near2 : deriv (dens u) =ᶠ[𝓝 x] fun y => β * (deriv bump ((y - J.1) / J.2) * (1 / J.2)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) e1
  have hb := (((contDiff_infty_iff_deriv.1 bump_smooth).2.differentiable (by simp))
    ((x - J.1) / J.2)).hasDerivAt
  have hd : deriv (fun y => β * (deriv bump ((y - J.1) / J.2) * (1 / J.2))) x = _ :=
    (((HasDerivAt.comp x hb (lin x)).mul_const (1 / J.2)).const_mul β).deriv
  rw [near2.deriv_eq, hd]
  exact mul_ne_zero hβ (mul_ne_zero (mul_ne_zero d2 hw) hw)

/-- **The stages are in the class of the gap law.** -/
theorem Fine.shape (h : Fine κ G u) (hκ : κ ≤ 1 / 100) : Shape (dens u) ∧ GapEnds (dens u) := by
  classical
  obtain ⟨C, hC⟩ := h.bent
  have pos (x : ℝ) : 0 < 1 + u x := by linarith [(abs_le.1 ((h.size x).trans hκ)).1]
  have hs : ContDiff ℝ ∞ fun x => 1 + u x := contDiff_const.add h.smooth
  have out {l : Filter ℝ} (hl : ∀ᶠ x in l, x ∉ Icc (0 : ℝ) 1) : ∀ᶠ x in l, dens u x = 0 :=
    hl.mono fun x hx => dens_zero hx
  have far {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) {S : Set ℝ} (hS : S ∈ l) (ho : IsOpen S)
      (h1 : ∀ x ∈ S, x ∉ Icc (0 : ℝ) 1) : GoodEnd (dens u) l fun x => |x| := by
    have hd : ∀ x ∈ S, deriv (dens u) x = 0 := fun x hx => by
      have : dens u =ᶠ[𝓝 x] fun _ => 0 := Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy =>
        dens_zero (h1 y hy)
      rw [this.deriv_eq, deriv_const]
    refine .of_order (.inl ⟨hl, rfl⟩) zero_ne_one ?_ ⟨S, hS, ?_⟩
    · exact tendsto_const_nhds.congr' (Filter.eventually_of_mem hS fun x hx => by
        simp [order, hd x hx])
    · exact integrableOn_zero.congr_fun (fun x hx => by simp [hd x hx]) ho.measurableSet
  have side (z : ℝ) : GoodEnd (dens u) (𝓝[>] z) (fun x => |x - z|) ∧
      GoodEnd (dens u) (𝓝[<] z) fun x => |x - z| := by
    have hz : ContDiffAt ℝ 1 (fun x => 1 + u x) z := (hs.of_le (by simp)).contDiffAt
    constructor
    · by_cases k : 0 ≤ z ∧ z < 1
      · refine .of_eq (.inl rfl) ?_ hz (pos z)
        filter_upwards [Ioo_mem_nhdsGT k.2] with x hx
        exact dens_eq ⟨k.1.trans hx.1.le, hx.2.le⟩
      · refine .of_const (c := 0) (.inl rfl) (out ?_)
        rcases lt_or_ge z 0 with k1 | k1
        · filter_upwards [Ioo_mem_nhdsGT k1] with x hx hx' using hx.2.not_ge hx'.1
        · have k2 : 1 ≤ z := not_lt.1 fun k2 => k ⟨k1, k2⟩
          filter_upwards [self_mem_nhdsWithin] with x hx hx'
          exact (k2.trans_lt hx).not_ge hx'.2
    · by_cases k : 0 < z ∧ z ≤ 1
      · refine .of_eq (.inr rfl) ?_ hz (pos z)
        filter_upwards [Ioo_mem_nhdsLT k.1] with x hx
        exact dens_eq ⟨hx.1.le, hx.2.le.trans k.2⟩
      · refine .of_const (c := 0) (.inr rfl) (out ?_)
        rcases le_or_gt z 0 with k1 | k1
        · filter_upwards [self_mem_nhdsWithin] with x hx hx'
          exact (lt_of_lt_of_le hx k1).not_ge hx'.1
        · have k2 : 1 < z := not_le.1 fun k2 => k ⟨k1, k2⟩
          filter_upwards [Ioo_mem_nhdsLT k2] with x hx hx' using hx.1.not_ge hx'.2
  have := inClass (h.nice hκ).density
    ({0, 1} ∪ C ∪ (G.image Prod.fst ∪ G.image fun J => J.1 + J.2)) (fun x hx => ?_)
    (far (.inl rfl) (Ioi_mem_atTop 1) isOpen_Ioi fun x hx hx' => hx'.2.not_gt hx)
    (far (.inr rfl) (Iio_mem_atBot 0) isOpen_Iio fun x hx hx' => hx'.1.not_gt hx) fun z _ => side z
  · exact ⟨this.1, this.2.2⟩
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, not_or,
      not_exists, not_and] at hx
    obtain ⟨⟨⟨x0, x1⟩, xC⟩, xa, xb⟩ := hx
    by_cases hI : x ∈ Ioo (0 : ℝ) 1
    · by_cases hG : ∀ J ∈ G, x ∉ gap J
      · exact .inl ⟨1, h.eventually_one hI hG⟩
      · push Not at hG
        obtain ⟨J, hJ, hxJ⟩ := hG
        have hxJ : x ∈ Ioo J.1 (J.1 + J.2) :=
          ⟨lt_of_le_of_ne hxJ.1 fun e => xa J hJ e, lt_of_le_of_ne hxJ.2 fun e => xb J hJ e.symm⟩
        obtain ⟨d1, d2⟩ := hC J hJ x hxJ xC
        have e : dens u =ᶠ[𝓝 x] fun x => 1 + u x :=
          Filter.eventually_of_mem (Ioo_mem_nhds hI.1 hI.2) fun y hy =>
            dens_eq (Ioo_subset_Icc_self hy)
        exact .inr ⟨by rw [e.eq_of_nhds]; exact pos x,
          ((hs.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt).congr_of_eventuallyEq e,
          d1, .inl d2⟩
    · refine .inl ⟨0, out ?_⟩
      have : x ∉ Icc (0 : ℝ) 1 := fun hx => hI ⟨lt_of_le_of_ne hx.1 (Ne.symm x0),
        lt_of_le_of_ne hx.2 x1⟩
      exact isClosed_Icc.isOpen_compl.mem_nhds this

/-! ### Flat intervals -/

/-- The density is not constant near a gap, even up to finitely many points. -/
theorem Fine.not_const (h : Fine κ G u) (hJ : J ∈ G)
    (hI : (Ioo x y ∩ Ioo J.1 (J.1 + J.2)).Nonempty) (c : ℝ) :
    {z ∈ Ioo x y | dens u z ≠ c}.Infinite := by
  intro hE
  obtain ⟨C, hC⟩ := h.bent
  have ho : IsOpen (Ioo x y ∩ Ioo J.1 (J.1 + J.2)) := isOpen_Ioo.inter isOpen_Ioo
  obtain ⟨w, hw⟩ := hI
  obtain ⟨z, hz, hzE⟩ := ((infinite_of_mem_nhds w (ho.mem_nhds hw)).sdiff
    (hE.union C.finite_toSet)).nonempty
  refine (hC J hJ z hz.2 fun k => hzE (.inr k)).1 ?_
  have : dens u =ᶠ[𝓝 z] fun _ => c := by
    filter_upwards [ho.mem_nhds hz, hE.isClosed.isOpen_compl.mem_nhds fun k => hzE (.inl k)]
      with v hv hvE
    by_contra hne
    exact hvE ⟨hv.1, hne⟩
  rw [this.deriv_eq, deriv_const]

/-- A flat interval does not meet a gap. -/
theorem Fine.short (h : Fine κ G u) {S : Set ℝ} (hS : IsFlat (dens u) S) (hx : x ∈ S) (hy : y ∈ S)
    (hJ : J ∈ G) : ¬ (Ioo x y ∩ Ioo J.1 (J.1 + J.2)).Nonempty := fun hI => by
  obtain ⟨c, -, hc⟩ := hS.const
  exact h.not_const hJ hI c (hc.subset fun z hz =>
    ⟨hS.interval.out hx hy (Ioo_subset_Icc_self hz.1), hz.2⟩)

/-- Each point off the gaps is in a flat interval. -/
theorem Fine.flat (h : Fine κ G u) (hx : x ∈ Ioo (0 : ℝ) 1) (hG : ∀ J ∈ G, x ∉ gap J) :
    ∃ S, IsFlat (dens u) S ∧ x ∈ S := by
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 (h.eventually_one hx hG)
  refine ⟨Ioo a b, ⟨isOpen_Ioo, ⟨x, hab⟩, ordConnected_Ioo, 1, one_pos, ?_⟩, hab⟩
  rw [show {z ∈ Ioo a b | dens u z ≠ 1} = ∅ from
    eq_empty_of_forall_notMem fun z hz => hz.2 (hs hz.1)]
  exact finite_empty

theorem law_le (hN : Nice (dens u)) (hu : ∀ x, |u x| ≤ 1 / 100) {S : Set ℝ} (hS : MeasurableSet S) :
    (law (dens u)).real S ≤ 2 * volume.real (S ∩ Icc 0 1) := by
  have h1 : (law (dens u)).real S = ∫ x in S, dens u x := hN.density.real_eq hS
  rw [h1, dens, setIntegral_indicator measurableSet_Icc]
  have hfin : volume (S ∩ Icc (0 : ℝ) 1) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (by simp)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const hfin fun x _ => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(abs_le.1 (hu x)).1, (abs_le.1 (hu x)).2]

/-- **Many short flat intervals.** If each interval of length `ℓ` meets a gap, the sum of the roots
of the probabilities of the flat intervals is at least `1 / (4 √ℓ)`. -/
theorem Fine.roots (h : Fine κ G u) (hκ : κ ≤ 1 / 100) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hd : ∀ x y, 0 ≤ x → y ≤ 1 → ℓ ≤ y - x → ∃ J ∈ G, (Ioo x y ∩ Ioo J.1 (J.1 + J.2)).Nonempty)
    {K : ℕ} {F : Fin K → Set ℝ} (hF : Flats (dens u) F) :
    1 / (4 * √ℓ) ≤ ∑ k, √((law (dens u)).real (F k)) := by
  have hN := h.nice hκ
  have hu x := (h.size x).trans hκ
  have hP := hN.density.prob
  -- each one is short
  have small (k) : (law (dens u)).real (F k) ≤ 2 * ℓ := by
    refine (law_le hN hu (hF.flat k).isOpen.measurableSet).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hℓ.le ?_) zero_le_two)
    refine (Real.volume_le_diam _).trans (Metric.ediam_le fun x hx y hy => ?_)
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra! hlt
    rcases lt_abs.1 hlt with k1 | k1
    · obtain ⟨J, hJ, hI⟩ := hd y x hy.2.1 hx.2.2 k1.le
      exact h.short (hF.flat k) hy.1 hx.1 hJ hI
    · obtain ⟨J, hJ, hI⟩ := hd x y hx.2.1 hy.2.2 (by linarith)
      exact h.short (hF.flat k) hx.1 hy.1 hJ hI
  -- together they have more than half of the mass
  have total : 1 / 2 ≤ ∑ k, (law (dens u)).real (F k) := by
    have cover : (univ : Set ℝ) ⊆ (⋃ k, F k) ∪ ((⋃ J ∈ G, gap J) ∪ (Ioo 0 1)ᶜ) := fun x _ => by
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · by_cases hG : ∀ J ∈ G, x ∉ gap J
        · obtain ⟨S, hS, hxS⟩ := h.flat hx hG
          obtain ⟨k, hk, -⟩ := hF.all S hS
          exact .inl (mem_iUnion.2 ⟨k, hk hxS⟩)
        · push Not at hG
          exact .inr (.inl (by simpa using hG))
      · exact .inr (.inr hx)
    have h1 := measureReal_mono (μ := law (dens u)) cover
    rw [probReal_univ] at h1
    have h2 := (h1.trans (measureReal_union_le _ _)).trans (add_le_add
      (measureReal_iUnion_fintype_le _) (measureReal_union_le _ _))
    have h3 : (law (dens u)).real (⋃ J ∈ G, gap J) ≤ 2 * κ := by
      refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun J hJ => ?_).trans
        ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left h.width zero_le_two)))
      refine (law_le hN hu measurableSet_Icc).trans (mul_le_mul_of_nonneg_left
        ((measureReal_mono inter_subset_left (by simp)).trans_eq ?_) zero_le_two)
      rw [Real.volume_real_Icc_of_le (by linarith [(h.inside J hJ).2.1])]; ring
    have h4 : (law (dens u)).real (Ioo 0 1)ᶜ ≤ 0 := by
      refine (law_le hN hu measurableSet_Ioo.compl).trans (le_of_eq ?_)
      have e : (Ioo (0 : ℝ) 1)ᶜ ∩ Icc 0 1 ⊆ {0, 1} := fun x hx => by
        by_contra hne
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
        exact hx.1 ⟨lt_of_le_of_ne hx.2.1 (Ne.symm hne.1), lt_of_le_of_ne hx.2.2 hne.2⟩
      rw [measureReal_def, measure_mono_null e ((Set.toFinite _).measure_zero _)]; simp
    linarith
  have key (k) : (law (dens u)).real (F k) ≤ √((law (dens u)).real (F k)) * √(2 * ℓ) := by
    conv_lhs => rw [← Real.mul_self_sqrt (measureReal_nonneg (μ := law (dens u)) (s := F k))]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (small k)) (Real.sqrt_nonneg _)
  have h5 := total.trans (Finset.sum_le_sum fun k _ => key k)
  rw [← Finset.sum_mul] at h5
  have h6 : √(2 * ℓ) ≤ 2 * √ℓ := by
    rw [Real.sqrt_mul zero_le_two]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
      (Real.sqrt_nonneg _)
  have h7 : 0 ≤ ∑ k, √((law (dens u)).real (F k)) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have := Real.sqrt_pos.2 hℓ
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end CantorBins.Bumps
