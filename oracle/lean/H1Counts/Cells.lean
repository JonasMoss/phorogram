module

public import H1Counts.Tree
public import H1Counts.Compete

/-! Preimages of dyadic probability windows. The infimum of f on a cell may
vanish. Either f is at most twice the infimum, or the variation of f on the
cell is comparable to its maximum. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f g h : ℝ → ℝ} {e k d n : ℕ} {T x : ℝ} {X : Fin n → ℝ} {P : Bins} {allowed : ℝ → Prop}

def cellSet (f : ℝ → ℝ) (e k : ℕ) : Set ℝ :=
  Ioc 0 1 ∩ prim f ⁻¹' Ioc (left e k) (right e k)

def cellMin (f : ℝ → ℝ) (e k : ℕ) : ℝ := sInf (f '' cellSet f e k)

def cellInt (f h : ℝ → ℝ) (e k : ℕ) : ℝ := ∫ x in cellSet f e k, h x

theorem cellSet_meas (hf : Continuous f) (e k : ℕ) : MeasurableSet (cellSet f e k) :=
  measurableSet_Ioc.inter ((prim_cont hf).measurable measurableSet_Ioc)

theorem left_child (e k : ℕ) : left (e+1) (2*k) = left e k := by
  unfold left; rw [width_succ e]; push_cast; ring

theorem right_child (e k : ℕ) : right (e+1) (2*k+1) = right e k := by
  unfold right left; rw [width_succ e]; push_cast; ring

theorem cellSet_split (f : ℝ → ℝ) (e k : ℕ) :
    cellSet f e k = cellSet f (e+1) (2*k) ∪ cellSet f (e+1) (2*k+1) := by
  have h1 : Ioc (left e k) (right e k) = Ioc (left (e+1) (2*k)) (right (e+1) (2*k)) ∪
      Ioc (left (e+1) (2*k+1)) (right (e+1) (2*k+1)) := by
    rw [show left (e+1) (2*k+1) = right (e+1) (2*k) from rfl,
      Ioc_union_Ioc_eq_Ioc (left_lt_right _ _).le (left_lt_right (e+1) (2*k+1)).le,
      left_child, right_child]
  unfold cellSet; rw [h1, preimage_union, inter_union_distrib_left]

theorem cellInt_split (hf : Continuous f) (hh : IntegrableOn h (Ioc 0 1)) (e k : ℕ) :
    cellInt f h e k = cellInt f h (e+1) (2*k) + cellInt f h (e+1) (2*k+1) := by
  unfold cellInt
  rw [cellSet_split]
  have hi (i : ℕ) : IntegrableOn h (cellSet f (e+1) i) := hh.mono_set inter_subset_left
  refine setIntegral_union ?_ (cellSet_meas hf _ _) (hi _) (hi _)
  refine disjoint_left.mpr fun x hx hy => ?_
  exact (hy.2.1.trans_le hx.2.2).ne rfl

theorem cellInt_nonneg (hf : Continuous f) (hh : ∀ x, 0 ≤ h x) (e k : ℕ) : 0 ≤ cellInt f h e k :=
  setIntegral_nonneg (cellSet_meas hf e k) fun x _ => hh x

theorem cellInt_total (hf : Continuous f) (hh : IntegrableOn h (Ioc 0 1)) (h0 : ∀ x, 0 ≤ h x)
    (d : ℕ) : ∑ k ∈ Finset.range (2^d), cellInt f h d k ≤ ∫ x in (0:ℝ)..1, h x := by
  induction d with
  | zero =>
    rw [intervalIntegral.integral_of_le zero_le_one, pow_zero, Finset.sum_range_one]
    exact setIntegral_mono_set hh (Filter.Eventually.of_forall h0)
      (Filter.Eventually.of_forall inter_subset_left)
  | succ d ih =>
    rw [pow_succ', sum_pairs]
    simpa only [← cellInt_split hf hh] using ih

theorem Dens.width_eq (hD : Dens f g) (hk : k < 2^e) : width e = ∫ x in cellSet f e k, f x := by
  have hm := (prim_cont hD.cont).measurable
  have h1 : densLaw f (prim f ⁻¹' Ioc (left e k) (right e k)) = ENNReal.ofReal (width e) := by
    rw [← Measure.map_apply hm measurableSet_Ioc, hD.map, uniformTime,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left
      (Ioc_subset_Ioc (left_nonneg _ _) (right_le hk)), Real.volume_Ioc, right_sub_left]
  rw [densLaw, withDensity_apply _ (hm measurableSet_Ioc), Measure.restrict_restrict
    (hm measurableSet_Ioc), inter_comm] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hD.nonneg)
    hD.cont.aestronglyMeasurable]
  unfold cellSet
  rw [h1, ENNReal.toReal_ofReal (width_pos e).le]

theorem Dens.cell_nonempty (hD : Dens f g) (hk : k < 2^e) : (cellSet f e k).Nonempty := by
  by_contra hn
  have := hD.width_eq hk
  rw [not_nonempty_iff_eq_empty.mp hn, setIntegral_empty] at this
  exact (width_pos e).ne' this

theorem Dens.cellMin_nonneg (hD : Dens f g) (e k : ℕ) : 0 ≤ cellMin f e k :=
  Real.sInf_nonneg (by rintro _ ⟨x, -, rfl⟩; exact hD.nonneg x)

theorem Dens.cellMin_le (hD : Dens f g) (hx : x ∈ cellSet f e k) : cellMin f e k ≤ f x :=
  csInf_le ⟨0, by rintro _ ⟨x, -, rfl⟩; exact hD.nonneg x⟩ ⟨x, hx, rfl⟩

theorem Dens.cellMin_child (hD : Dens f g) (hk : k < 2^e) :
    cellMin f e k ≤ cellMin f (e+1) (2*k) ∧ cellMin f e k ≤ cellMin f (e+1) (2*k+1) := by
  have h1 : 2*k < 2^(e+1) := by rw [pow_succ]; omega
  have h2 : 2*k+1 < 2^(e+1) := by rw [pow_succ]; omega
  have hs := cellSet_split f e k
  constructor
  · refine le_csInf ((hD.cell_nonempty h1).image f) ?_
    rintro _ ⟨x, hx, rfl⟩; exact hD.cellMin_le (by rw [hs]; exact .inl hx)
  · refine le_csInf ((hD.cell_nonempty h2).image f) ?_
    rintro _ ⟨x, hx, rfl⟩; exact hD.cellMin_le (by rw [hs]; exact .inr hx)

theorem cell_finite (f : ℝ → ℝ) (e k : ℕ) : volume (cellSet f e k) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_left (by simp)

/-- f varies by at most a factor two on the cell. -/
def Tame (f : ℝ → ℝ) (e k : ℕ) : Prop := ∀ x ∈ cellSet f e k, f x ≤ 2*cellMin f e k

theorem Dens.width_le (hD : Dens f g) (hk : k < 2^e) {M : ℝ} (hM : ∀ x ∈ cellSet f e k, f x ≤ M) :
    width e ≤ M*cellInt f (fun _ => 1) e k := by
  rw [hD.width_eq hk, cellInt, ← integral_const_mul]
  refine setIntegral_mono_on ?_ (integrableOn_const (cell_finite f e k)) (cellSet_meas hD.cont e k)
    fun x hx => by simpa using hM x hx
  exact (hD.cont.integrableOn_Icc (a := 0) (b := 1)).mono_set
    (inter_subset_left.trans Ioc_subset_Icc_self)

theorem Dens.wild (hD : Dens f g) (hk : k < 2^e) (ht : ¬ Tame f e k) :
    width e ≤ 2*cellInt f (fun x => |g x|) e k * cellInt f (fun _ => 1) e k := by
  let V := cellInt f (fun x => |g x|) e k
  have hgi : IntegrableOn (fun x => |g x|) (cellSet f e k) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hD.int 0 1).abs).mono_set
      inter_subset_left
  have hosc {x y : ℝ} (hx : x ∈ cellSet f e k) (hy : y ∈ cellSet f e k) : f y - f x ≤ V := by
    have hsub : uIoc x y ⊆ cellSet f e k := by
      intro z hz
      rcases le_total x y with hxy | hxy
      · rw [uIoc_of_le hxy] at hz
        exact ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, hx.2.1.trans_le (hD.mono hz.1.le),
          (hD.mono hz.2).trans hy.2.2⟩
      · rw [uIoc_of_ge hxy] at hz
        exact ⟨⟨hy.1.1.trans hz.1, hz.2.trans hx.1.2⟩, hy.2.1.trans_le (hD.mono hz.1.le),
          (hD.mono hz.2).trans hx.2.2⟩
    rw [hD.ftc]
    refine (le_abs_self _).trans ((intervalIntegral.norm_integral_le_integral_norm_uIoc
      (f := g) (μ := volume)).trans ?_)
    exact setIntegral_mono_set hgi (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hlow {c : ℝ} (hc : ∀ x ∈ cellSet f e k, c ≤ f x) : c ≤ cellMin f e k :=
    le_csInf ((hD.cell_nonempty hk).image f) (by rintro _ ⟨x, hx, rfl⟩; exact hc x hx)
  unfold Tame at ht
  push Not at ht
  obtain ⟨y, hy, hy'⟩ := ht
  have h1 := hlow (c := f y - V) fun x hx => by linarith [hosc hx hy]
  refine hD.width_le hk fun z hz => ?_
  have h2 := hlow (c := f z - V) fun x hx => by linarith [hosc hx hz]
  change f z ≤ 2*V
  linarith

/-- A cell with positive infimum is an interval. -/
theorem Dens.cell_spot (hD : Dens f g) (hk : k < 2^e) (hp : 0 < cellMin f e k) :
    ∃ hi A B, Spot f (cellMin f e k) hi A B ∧ prim f A = left e k ∧ prim f B = right e k ∧
      cellSet f e k = Ioc A B := by
  have hF := prim_cont hD.cont
  have h0 : prim f 0 = 0 := prim_zero
  have h1 : prim f 1 = 1 := hD.prim_one
  have hlr := left_lt_right e k
  have hl0 := left_nonneg e k
  have hr1 := right_le hk
  obtain ⟨B, hB, hBe⟩ := intermediate_value_Icc zero_le_one hF.continuousOn
    (show right e k ∈ Icc (prim f 0) (prim f 1) by rw [h0, h1]; exact ⟨hl0.trans hlr.le, hr1⟩)
  obtain ⟨A₁, hA₁, hA₁e⟩ := intermediate_value_Icc zero_le_one hF.continuousOn
    (show left e k ∈ Icc (prim f 0) (prim f 1) by rw [h0, h1]; exact ⟨hl0, hlr.le.trans hr1⟩)
  obtain ⟨A, hA⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hF)).exists_isGreatest
    (s := Icc (0:ℝ) 1 ∩ prim f ⁻¹' {left e k}) ⟨A₁, hA₁, hA₁e⟩
  have hAe : prim f A = left e k := hA.1.2
  have hAB : A < B := lt_of_not_ge fun hle => by
    have := hD.mono hle; rw [hAe, hBe] at this; exact hlr.not_ge this
  have hset : cellSet f e k = Ioc A B := by
    ext z
    constructor
    · intro hz
      constructor
      · refine lt_of_not_ge fun hle => ?_
        have := hD.mono hle; rw [hAe] at this; exact hz.2.1.not_ge this
      · refine le_of_not_gt fun hlt => ?_
        have := hD.prim_lt hlt (.inr (hp.trans_le (hD.cellMin_le hz)))
        rw [hBe] at this; exact hz.2.2.not_gt this
    · intro hz
      have hz1 : z ∈ Ioc (0:ℝ) 1 := ⟨hA.1.1.1.trans_lt hz.1, hz.2.trans hB.2⟩
      refine ⟨hz1, lt_of_le_of_ne ?_ fun he => ?_, ?_⟩
      · rw [← hAe]; exact hD.mono hz.1.le
      · exact hz.1.not_ge (hA.2 ⟨Ioc_subset_Icc_self hz1, he.symm⟩)
      · rw [← hBe]; exact hD.mono hz.2
  have hlow : ∀ x ∈ Icc A B, cellMin f e k ≤ f x := by
    rw [← closure_Ioc hAB.ne]
    exact closure_minimal (fun x hx => hD.cellMin_le (by rw [hset]; exact hx))
      (isClosed_le continuous_const hD.cont)
  obtain ⟨hi, hh⟩ := (isCompact_Icc.image hD.cont).bddAbove (s := f '' Icc A B)
  exact ⟨hi, A, B, ⟨hA.1.1.1, hAB, hB.2, hp, hlow, fun x hx => hh ⟨x, hx, rfl⟩⟩, hAe, hBe, hset⟩

end OracleCount
