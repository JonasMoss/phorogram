module

public import TameBins.FlatDev
public import TameBins.FlatMove
import Mathlib.Tactic

/-!
# The ends of a maximal flat interval

`edges`: at each end of a maximal flat interval of a density of the class, either the domain ends, or
the distribution function is not affine near this point. `ae_setup`, `ae_nice`: the conditions on
the sample that hold almost surely.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open FreeCuts (Knot below upto)
open OracleCount (iidLaw uniformLaw uniform_ae)

variable {f : ℝ → ℝ} {D : Set ℝ} {lo hi c x α β : ℝ}

/-- If the distribution function has no bend in an interval, then `f` is constant there, up to
points where it is not continuous. -/
theorem no_bend (hf : Integrable f) (h : lo < hi) (H : ∀ x₁ x₂ x₃, lo ≤ x₁ → x₁ < x₂ → x₂ < x₃ →
    x₃ ≤ hi → (x₃ - x₁) * (∫ x in x₁..x₂, f x) - (x₂ - x₁) * (∫ x in x₁..x₃, f x) = 0) : ∃ s : ℝ,
    (∀ y z, lo ≤ y → y < z → z ≤ hi → ∫ x in y..z, f x = s * (z - y)) ∧
      ∀ y ∈ Ioo lo hi, ContinuousAt f y → f y = s := by
  have hi' (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable
  have h0 : 0 < hi - lo := sub_pos.2 h
  let s := (∫ x in lo..hi, f x) / (hi - lo)
  have h1 : ∀ y, lo < y → y ≤ hi → ∫ x in lo..y, f x = s * (y - lo) := by
    intro y hy hy'
    simp only [s]
    rcases hy'.eq_or_lt with rfl | hy'
    · field_simp
    · have := H lo y hi le_rfl hy hy' le_rfl
      field_simp; linarith
  have h2 : ∀ y z, lo ≤ y → y < z → z ≤ hi → ∫ x in y..z, f x = s * (z - y) := by
    intro y z hy hyz hz
    have e := intervalIntegral.integral_add_adjacent_intervals (hi' lo y) (hi' y z)
    rw [h1 z (hy.trans_lt hyz) hz] at e
    rcases hy.eq_or_lt with rfl | hy
    · rw [intervalIntegral.integral_same] at e; linarith
    · rw [h1 y hy (hyz.le.trans hz)] at e; linarith
  refine ⟨s, h2, fun y hy hc => ?_⟩
  have d1 := intervalIntegral.integral_hasDerivAt_right (hi' lo y)
    (hf.aestronglyMeasurable.stronglyMeasurableAtFilter) hc
  have d2 : HasDerivAt (fun z => ∫ x in lo..z, f x) s y := by
    have d3 : HasDerivAt (fun z => s * (z - lo)) s y := by
      simpa using ((hasDerivAt_id y).sub_const lo).const_mul s
    refine d3.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using h1 z hz.1 hz.2.le
  exact d1.unique d2

/-- The domain contains the closure of a flat interval. -/
theorem flat_sub (hD : IsClosed D) (hs : ∀ x, x ∉ D → f x = 0) (h : α < β) (hc : 0 < c)
    (hfin : {x ∈ Ioo α β | f x ≠ c}.Finite) : Icc α β ⊆ D := by
  rw [← closure_Ioo h.ne]
  refine closure_minimal (fun x hx => ?_) hD
  by_contra hxD
  have h1 : Dᶜ ∩ Ioo α β ∈ 𝓝 x := inter_mem (hD.isOpen_compl.mem_nhds hxD) (Ioo_mem_nhds hx.1 hx.2)
  refine (infinite_of_mem_nhds x h1) (hfin.subset fun y hy => ⟨hy.2, ?_⟩)
  rw [hs y hy.1]; exact hc.ne

variable {K : ℕ} {J : Fin K → Set ℝ} {k : Fin K}

/-- A flat interval that contains a maximal one is equal to it. -/
theorem Flats.eq_of_sub (hJ : Flats f J) {S : Set ℝ} (hS : IsFlat f S) (h : J k ⊆ S) : S ⊆ J k := by
  obtain ⟨k', h1, -⟩ := hJ.all S hS
  obtain ⟨j, -, h3⟩ := hJ.all (J k) (hJ.flat k)
  have := h3 k' (h.trans h1)
  have := h3 k subset_rfl
  simp_all

/-- Close to a point, on both sides, `f` is continuous. -/
theorem near_cont (hf : Shape f) (x : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    (∀ y ∈ Ioo (x - δ) x, ContinuousAt f y) ∧ ∀ y ∈ Ioo x (x + δ), ContinuousAt f y := by
  obtain ⟨Z, hZ⟩ := hf.pieces
  have h1 : (((Z : Set ℝ) \ {x})ᶜ) ∈ 𝓝 x :=
    ((Z.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  have key (a b : ℝ) (hab : a < b) (h : ∀ z ∈ Z, z ∉ Ioo a b) : ∀ y ∈ Ioo a b, ContinuousAt f y := by
    intro y hy
    have hm := Ioo_mem_nhds hy.1 hy.2
    rcases hZ a b hab h with h | ⟨c, -, h⟩ | h
    · exact continuousAt_const.congr (mem_of_superset hm fun z hz => (h z hz).symm)
    · exact continuousAt_const.congr (mem_of_superset hm fun z hz => (h z hz).symm)
    · exact h.smooth.continuousOn.continuousAt hm
  refine ⟨δ, hδ, key _ _ (by linarith) fun z hz hz' => ?_, key _ _ (by linarith) fun z hz hz' => ?_⟩
  · refine h2 (Metric.mem_ball.2 (?_ : dist z x < δ)) ⟨hz, hz'.2.ne⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz'.1, hz'.2]
  · refine h2 (Metric.mem_ball.2 (?_ : dist z x < δ)) ⟨hz, hz'.1.ne'⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz'.1, hz'.2]

/-- If there is no bend in `[lo,hi]`, which contains a part of the flat interval, then the union is
flat. -/
theorem flat_union (hf : Integrable f) (h : lo < hi) (hαβ : α < β) (hc : 0 < c)
    (hfin : {x ∈ Ioo α β | f x ≠ c}.Finite) (hcont : ∀ y ∈ Ioo lo hi, y ∉ Icc α β → ContinuousAt f y)
    (h1 : lo < β) (h2 : α < hi)
    (H : ∀ x₁ x₂ x₃, lo ≤ x₁ → x₁ < x₂ → x₂ < x₃ → x₃ ≤ hi →
      (x₃ - x₁) * (∫ x in x₁..x₂, f x) - (x₂ - x₁) * (∫ x in x₁..x₃, f x) = 0) :
    IsFlat f (Ioo (min lo α) (max hi β)) := by
  obtain ⟨s, s1, s2⟩ := no_bend hf h H
  have hs : s = c := by
    have hm : max lo α < min hi β := max_lt (lt_min h h1) (lt_min h2 hαβ)
    have e := s1 _ _ (le_max_left _ _) hm (min_le_left _ _)
    have e' : ∫ x in max lo α..min hi β, f x = ∫ x in max lo α..min hi β, c := by
      refine intervalIntegral.integral_congr_ae ?_
      have := hfin.measure_zero volume
      filter_upwards [compl_mem_ae_iff.2 this, Measure.ae_ne volume (min hi β)] with x hx hx' hxI
      rw [uIoc_of_le hm.le] at hxI
      by_contra hne
      exact hx ⟨⟨(le_max_right _ _).trans_lt hxI.1,
        (lt_of_le_of_ne hxI.2 hx').trans_le (min_le_right _ _)⟩, hne⟩
    rw [e', intervalIntegral.integral_const, smul_eq_mul, mul_comm] at e
    exact (mul_right_cancel₀ (sub_pos.2 hm).ne' e).symm
  refine ⟨isOpen_Ioo, nonempty_Ioo.2 ((min_le_right _ _).trans_lt (hαβ.trans_le (le_max_right _ _))),
    ordConnected_Ioo, c, hc, (hfin.union (toFinite {α, β, lo, hi})).subset ?_⟩
  rintro x ⟨⟨x1, x2⟩, x3⟩
  by_cases hx : x ∈ ({α, β, lo, hi} : Set ℝ)
  · exact .inr hx
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨n1, n2, n3, n4⟩ := hx
  by_cases hI : x ∈ Icc α β
  · exact .inl ⟨⟨lt_of_le_of_ne hI.1 (Ne.symm n1), lt_of_le_of_ne hI.2 n2⟩, x3⟩
  refine absurd ?_ x3
  have hx : x ∈ Ioo lo hi := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hI
    rcases min_lt_iff.1 x1 with x1 | x1 <;> rcases lt_max_iff.1 x2 with x2 | x2
    · exact ⟨x1, x2⟩
    · exact ⟨x1, (hI.resolve_right (not_lt.2 x2.le)).trans h2⟩
    · exact ⟨h1.trans (hI.resolve_left (not_lt.2 x1.le)), x2⟩
    · exact absurd hI (not_or.2 ⟨not_lt.2 x1.le, not_lt.2 x2.le⟩)
  rw [s2 x hx (hcont x hx hI), hs]

/-- **The ends of a maximal flat interval.** -/
theorem edges (hf : Shape f) (hD : IsDomain f D) (hJ : Flats f J) (k : Fin K) :
    Edge f D (sInf (J k)) ∧ Edge f D (sSup (J k)) := by
  obtain ⟨-, -, hlt, hE, -⟩ := (hJ.flat k).shape hf.density
  obtain ⟨c, hc, hfin⟩ := (hJ.flat k).const
  set α := sInf (J k)
  set β := sSup (J k)
  have hfin' : {x ∈ Ioo α β | f x ≠ c}.Finite := by rw [← hE]; exact hfin
  have hsub := flat_sub hD.closed hD.support hlt hc hfin'
  have hint := hf.density.integrable
  -- no bend gives a larger flat interval
  have main {lo hi x : ℝ} (hx : lo < x ∧ x < hi) (hx' : x = α ∧ hi < β ∨ x = β ∧ α < lo)
      (hsubD : Icc lo hi ⊆ D) (hcont : ∀ y ∈ Ioo lo hi, y ∉ Icc α β → ContinuousAt f y) :
      ∃ x₁ x₂ x₃ κ : ℝ, 0 < κ ∧ Bend f D lo hi x₁ x₂ x₃ κ := by
    by_contra hno
    have H : ∀ x₁ x₂ x₃, lo ≤ x₁ → x₁ < x₂ → x₂ < x₃ → x₃ ≤ hi →
        (x₃ - x₁) * (∫ x in x₁..x₂, f x) - (x₂ - x₁) * (∫ x in x₁..x₃, f x) = 0 := by
      intro x₁ x₂ x₃ h1 h2 h3 h4
      by_contra h5
      exact hno ⟨x₁, x₂, x₃, _, abs_pos.2 h5, h1, h2, h3, h4,
        hsubD ⟨h1, by linarith⟩, hsubD ⟨by linarith, by linarith⟩, hsubD ⟨by linarith, h4⟩, le_rfl⟩
    have a1 : lo < β := by rcases hx' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith [hx.1]
    have a2 : α < hi := by rcases hx' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith [hx.2]
    have hF := flat_union hint (hx.1.trans hx.2) hlt hc hfin' hcont a1 a2 H
    have h1 : J k ⊆ Ioo (min lo α) (max hi β) := by
      rw [hE]; exact Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _)
    have h2 := Flats.eq_of_sub hJ hF h1
    have h3 := h2.trans_eq hE
    rw [Ioo_subset_Ioo_iff ((min_le_right _ _).trans_lt (hlt.trans_le (le_max_right _ _)))] at h3
    rcases hx' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd (h3.1.trans (min_le_left _ _)) (not_le.2 hx.1)
    · exact absurd ((le_max_left _ _).trans h3.2) (not_le.2 hx.2)
  have wide {lo hi x δ : ℝ} (h1 : x - δ ≤ lo) (h2 : hi ≤ x + δ)
      (h : ∃ x₁ x₂ x₃ κ : ℝ, 0 < κ ∧ Bend f D lo hi x₁ x₂ x₃ κ) :
      ∃ x₁ x₂ x₃ κ : ℝ, 0 < κ ∧ Bend f D (x - δ) (x + δ) x₁ x₂ x₃ κ := by
    obtain ⟨x₁, x₂, x₃, κ, hκ, h⟩ := h
    exact ⟨x₁, x₂, x₃, κ, hκ, h1.trans h.lo, h.lt₁, h.lt₂, h.hi.trans h2, h.mem₁, h.mem₂, h.mem₃, h.bend⟩
  constructor
  · by_cases hm : ∃ y ∈ D, y < α
    swap
    · push Not at hm
      exact .inl ⟨hsub ⟨le_rfl, hlt.le⟩, hm⟩
    obtain ⟨y, hyD, hy⟩ := hm
    refine .inr (.inr fun δ hδ => ?_)
    obtain ⟨ρ, hρ, c1, -⟩ := near_cont hf α
    have b1 : max (max y (α - δ)) (α - ρ) < α := max_lt (max_lt hy (by linarith)) (by linarith)
    have b2 : α < min (α + δ) ((α + β)/2) := lt_min (by linarith) (by linarith)
    refine wide ((le_max_right _ _).trans (le_max_left _ _)) (min_le_left _ _)
      (main ⟨b1, b2⟩ (.inl ⟨rfl, (min_le_right _ _).trans_lt (by linarith)⟩)
        (fun z hz => hD.interval.out hyD (hsub ⟨hlt.le, le_rfl⟩)
          ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hz.1, ?_⟩) fun z hz hzI => ?_)
    · have := hz.2.trans (min_le_right _ _); linarith
    · refine c1 z ⟨(le_max_right _ _).trans_lt hz.1, not_le.1 fun h => hzI ⟨h, ?_⟩⟩
      have := hz.2.trans_le (min_le_right _ _); linarith
  · by_cases hm : ∃ y ∈ D, β < y
    swap
    · push Not at hm
      exact .inr (.inl ⟨hsub ⟨hlt.le, le_rfl⟩, hm⟩)
    obtain ⟨y, hyD, hy⟩ := hm
    refine .inr (.inr fun δ hδ => ?_)
    obtain ⟨ρ, hρ, -, c1⟩ := near_cont hf β
    have b1 : β < min (min y (β + δ)) (β + ρ) := lt_min (lt_min hy (by linarith)) (by linarith)
    have b2 : max (β - δ) ((α + β)/2) < β := max_lt (by linarith) (by linarith)
    refine wide (le_max_left _ _) ((min_le_left _ _).trans (min_le_right _ _))
      (main ⟨b2, b1⟩ (.inr ⟨rfl, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩)
        (fun z hz => hD.interval.out (hsub ⟨le_rfl, hlt.le⟩) hyD
          ⟨?_, hz.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩) fun z hz hzI => ?_)
    · have := (le_max_right _ _).trans hz.1; linarith
    · refine c1 z ⟨not_le.1 fun h => hzI ⟨?_, h⟩, hz.2.trans_le (min_le_right _ _)⟩
      have := (le_max_right _ _).trans_lt hz.1; linarith

/-! ### What holds almost surely -/

theorem samples_ne (hf : Density f) (n : ℕ) (x : ℝ) : ∀ᵐ X ∂samples f n, ∀ i, X i ≠ x := by
  have := hf.prob
  refine ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => law f) i).ae
    (p := fun y => y ≠ x) ?_
  exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume _)

theorem upto_eq {n : ℕ} {X : Fin n → ℝ} (h : ∀ i, X i ≠ x) : upto X x = below X x := by
  rw [upto_ncard, below_ncard]
  congr 1; ext i
  exact ⟨fun h1 => lt_of_le_of_ne h1 (h i), fun h1 => (le_of_lt h1 : X i ≤ x)⟩

theorem ae_setup (hf : Density f) (hD : IsDomain f D) {S : Set ℝ} (h : IsFlat f S) (n : ℕ) :
    ∃ c, ∀ᵐ X ∂samples f n, Setup f n D X (sInf S) (sSup S) c := by
  obtain ⟨-, -, hlt, hE, -⟩ := h.shape hf
  obtain ⟨c, hc, hfin⟩ := h.const
  have hfin' : {x ∈ Ioo (sInf S) (sSup S) | f x ≠ c}.Finite := by rw [← hE]; exact hfin
  refine ⟨c, ?_⟩
  filter_upwards [samples_ne hf n (sInf S), samples_ne hf n (sSup S)] with X h1 h2
  refine ⟨hlt, ?_, upto_eq h1, upto_eq h2, flat_sub hD.closed hD.support hlt hc hfin'⟩
  filter_upwards [compl_mem_ae_iff.2 (hfin'.measure_zero volume)] with x hx hxI
  by_contra hne
  exact hx ⟨hxI, hne⟩

theorem ae_nice (k : ℕ) : ∀ᵐ Y ∂iidLaw uniformLaw k, Nice Y := by
  filter_upwards [ae_inj k, uniform_ae k, ae_no_three k] with Y h1 h2 h3
  refine ⟨h1, fun i => ⟨lt_of_le_of_ne (h2.1 i).1 fun h => h2.2 i 0 (Nat.zero_le _) ?_, (h2.1 i).2⟩,
    fun c d hd => onGrid_le h1 h3 hd⟩
  rw [← h]; simp

end TameBins.FlatPiece
