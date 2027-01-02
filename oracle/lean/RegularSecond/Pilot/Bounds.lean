module
public import RegularSecond.LineSpline.Ident
public import RegularSecond.Select.Unit
public import RegularSecond.Spline.Av

/-! # Intrinsic H¹ on the three domains

The pilot may have a nonzero boundary trace. Every anchored integer grid
respects the boundary, and the error bound uses only the interior slope. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Pilot
open LineSpline

variable {Ω : Set ℝ} {f v e w : ℝ → ℝ} {A : ℝ} {m : ℕ}

def Domain (Ω : Set ℝ) := Ω = Icc 0 1 ∨ Ω ∈ lineDomains

/-- Weakly differentiable functions, represented by their absolutely
continuous version inside Ω and by zero elsewhere. -/
structure Sobolev (Ω : Set ℝ) (e w : ℝ → ℝ) : Prop where
  off : ∀ x ∉ Ω, e x = 0
  sq : MemLp e 2 volume
  slope : MemLp w 2 (volume.restrict Ω)
  ftc : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≤ y → e y - e x = ∫ t in Ioc x y, w t

def normOn (Ω : Set ℝ) (w : ℝ → ℝ) := √(∫ t in Ω, w t ^ 2)

theorem Sobolev.sub (H : Sobolev Ω e w) (G : Sobolev Ω f v) (hΩ : Domain Ω) :
    Sobolev Ω (fun x => e x - f x) (fun x => w x - v x) where
  off x hx := by rw [H.off x hx,G.off x hx,sub_zero]
  sq := H.sq.sub G.sq
  slope := H.slope.sub G.slope
  ftc x hx y hy hxy := by
    have hs : Ioc x y ⊆ Ω := by
      rcases hΩ with rfl | rfl | rfl
      · exact fun z hz => ⟨hx.1.trans hz.1.le,hz.2.trans hy.2⟩
      · exact subset_univ _
      · exact fun z hz => le_trans hx hz.1.le
    have : IsFiniteMeasure (volume.restrict (Ioc x y)) :=
      ⟨by simp⟩
    have hi {u d} (h : Sobolev Ω u d) : IntegrableOn d (Ioc x y) :=
      (h.slope.mono_measure (Measure.restrict_mono hs le_rfl)).integrable one_le_two
    rw [integral_sub (hi H) (hi G), ← H.ftc x hx y hy hxy, ← G.ftc x hx y hy hxy]
    ring

theorem unit_sobolev (hf : UnitH1 f v) : Sobolev (Icc 0 1) f v := by
  refine ⟨hf.outside,hf.memLp,hf.slope,fun x hx y hy hxy => ?_⟩
  rw [hf.ftc x hx,hf.ftc y hy,add_sub_add_left_eq_sub,
    intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hy.1]
  have hi : IntegrableOn v (Ioc 0 y) :=
    IntegrableOn.mono_set (hf.slope.integrable one_le_two) (fun z hz => ⟨hz.1.le,hz.2.trans hy.2⟩)
  have hu : Ioc (0:ℝ) x ∪ Ioc x y = Ioc 0 y := Ioc_union_Ioc_eq_Ioc hx.1 hxy
  have ha : IntegrableOn v (Ioc 0 x) := hi.mono_set (Ioc_subset_Ioc_right hxy)
  have hb : IntegrableOn v (Ioc x y) := hi.mono_set (Ioc_subset_Ioc_left hx.1)
  rw [← hu, setIntegral_union (by exact Set.disjoint_left.mpr fun z hx hy => hy.1.not_ge hx.2)
    measurableSet_Ioc ha hb,add_sub_cancel_left]

theorem line_sobolev (hf : LineH1 Ω f v) : Sobolev Ω f v :=
  ⟨fun x hx => (hf.outside x hx).1,hf.sq,hf.slope.restrict _,
    fun x hx y hy hxy => (hf.ftc x hx y hy).trans (intervalIntegral.integral_of_le hxy)⟩

private theorem Domain.meas (h : Domain Ω) : MeasurableSet Ω := by
  rcases h with rfl | rfl | rfl
  exacts [measurableSet_Icc,.univ,measurableSet_Ici]

private theorem Domain.side (h : Domain Ω) (hm : 0 < m)
    {j : ℤ} {x y : ℝ} (hx : x ∈ cell (1 / m) 0 j) (hy : y ∈ cell (1 / m) 0 j)
    (hx0 : x ≠ 0) (hs : x ∈ Ω) : y ∈ Ω := by
  rcases h with rfl | rfl | rfl
  · have h0 : x ∈ Ioi (0:ℝ) := lt_of_le_of_ne hs.1 (Ne.symm hx0)
    have h1 : 0 < y := IsDom.side (.inr rfl) (by positivity) hx hy h0
    have h2 : (0:ℝ) < m := by positivity
    have hj : (j:ℝ) < m := by
      have h3 := hx.1
      rw [zero_add,mul_one_div,div_lt_iff₀ h2] at h3
      nlinarith [hs.2]
    have h4 : j < m := by exact_mod_cast hj
    refine ⟨h1.le,hy.2.trans ?_⟩
    rw [zero_add,mul_one_div,div_le_iff₀ h2,one_mul]
    exact_mod_cast (by omega : j+1 ≤ (m:ℤ))
  · exact mem_univ _
  · have h0 : x ∈ Ioi (0:ℝ) := lt_of_le_of_ne hs (Ne.symm hx0)
    exact le_of_lt (show 0 < y from IsDom.side (.inr rfl) (by positivity) hx hy h0)

/-- The two estimates needed for the refinement argument. -/
structure Osc (e : ℝ → ℝ) (A : ℝ) : Prop where
  sq : MemLp e 2 volume
  nonneg : 0 ≤ A
  norm : ∀ m : ℕ, 0 < m → √(∫ x, dev e (1/m) x ^ 2) ≤ A / m
  sup : ∀ m : ℕ, 0 < m → ∀ x : ℝ, x ≠ 0 → |dev e (1/m) x| ≤ A / √m

private theorem Sobolev.dev_cell (H : Sobolev Ω e w) (hΩ : Domain Ω) (hm : 0 < m)
    {x : ℝ} (hx : x ≠ 0) :
    dev e (1/m) x ^ 2 ≤ (1/(m:ℝ)) * ∫ t in cell (1/m) 0 (bin (1/m) 0 x),
      (Ω.indicator w t)^2 := by
  let h := 1/(m:ℝ)
  have hh : 0 < h := by unfold h; positivity
  let j := bin h 0 x
  have hw : MemLp (Ω.indicator w) 2 volume := (memLp_indicator_iff_restrict hΩ.meas.nullMeasurableSet).mpr H.slope
  have hpos : 0 ≤ h * ∫ t in cell h 0 j, (Ω.indicator w t)^2 :=
    mul_nonneg hh.le (integral_nonneg fun _ => sq_nonneg _)
  have hx' : x ∈ cell h 0 j := mem_bin hh x
  by_cases hs : x ∈ Ω
  · have sub (y) (hy : y ∈ cell h 0 j) := hΩ.side hm hx' hy hx hs
    have pair {a b : ℝ} (ha : a ∈ cell h 0 j) (hb : b ∈ cell h 0 j) (hab : a ≤ b) :
        (e b - e a)^2 ≤ h * ∫ t in cell h 0 j, (Ω.indicator w t)^2 := by
      have he : ∫ t in Ioc a b, w t = ∫ t in Ioc a b, Ω.indicator w t :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht =>
          (indicator_of_mem (sub t (cell_sub ha hb ht)) _).symm
      rw [H.ftc a (sub a ha) b (sub b hb) hab,he]
      refine (sq_setInt_le measure_Ioc_lt_top.ne (hw.restrict _)).trans
        (mul_le_mul ?_ ?_ (integral_nonneg fun _ => sq_nonneg _) hh.le)
      · rw [← volume_cell (a := 0) hh j]
        exact measureReal_mono (cell_sub ha hb) (volume_cell_ne_top j)
      · exact setIntegral_mono_set hw.integrable_sq.integrableOn
          (.of_forall fun _ => sq_nonneg _) (cell_sub ha hb).eventuallySubset
    rw [← sq_abs,← sq_sqrt hpos]
    refine pow_le_pow_left₀ (abs_nonneg _) (dev_le hh H.sq fun y hy => abs_le_sqrt ?_) 2
    rcases le_total y x with h1|h1
    · exact pair hy hx' h1
    · rw [← neg_sq,neg_sub]; exact pair hx' hy h1
  · have hz : mass e h 0 j = 0 := by
      rw [mass,setIntegral_congr_ae (g := fun _ => 0) (measurableSet_cell _ _ _) ?_,integral_zero]
      filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff]] with y hy hy'
      exact H.off y fun hyO => hs (hΩ.side hm hy' hx' hy hyO)
    change (e x - mass e h 0 j / h)^2 ≤ _
    rw [H.off x hs,hz,zero_div,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    exact hpos

theorem Sobolev.osc (H : Sobolev Ω e w) (hΩ : Domain Ω) : Osc e (normOn Ω w) := by
  have hw : MemLp (Ω.indicator w) 2 volume := (memLp_indicator_iff_restrict hΩ.meas.nullMeasurableSet).mpr H.slope
  have eq : normOn Ω w = √(∫ t, (Ω.indicator w t)^2) := by
    have he (t) : (Ω.indicator w t)^2 = Ω.indicator (fun x => w x ^ 2) t := by
      by_cases ht : t ∈ Ω <;> simp [ht]
    simp_rw [normOn,he,integral_indicator hΩ.meas]
  rw [eq]
  refine ⟨H.sq,sqrt_nonneg _,fun m hm => ?_,fun m hm x hx => ?_⟩
  · let h := 1/(m:ℝ)
    have hh : 0 < h := by unfold h; positivity
    have h1 : (∫ x, dev e h x ^ 2) ≤ h ^ 2 * ∫ t, (Ω.indicator w t)^2 := by
      rw [← integral_avg (a := 0) hh hw.integrable_sq,← integral_const_mul]
      refine integral_mono_ae (dev_memLp hh H.sq).integrable_sq
        ((integrable_avg hh hw.integrable_sq).const_mul _) ?_
      filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
      refine (H.dev_cell hΩ hm hx).trans_eq ?_
      change h * mass (fun t => (Ω.indicator w t)^2) h 0 (bin h 0 x) = h^2 * (mass (fun t => (Ω.indicator w t)^2) h 0 (bin h 0 x) / h)
      field_simp
    refine (sqrt_le_sqrt h1).trans_eq ?_
    rw [sqrt_mul (by positivity),sqrt_sq hh.le,show h = 1/(m:ℝ) from rfl]
    ring
  · have h1 := (H.dev_cell hΩ hm hx).trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hw.integrable_sq (.of_forall fun _ => sq_nonneg _)) (by positivity))
    refine (abs_le_sqrt h1).trans_eq ?_
    rw [one_div_mul_eq_div,Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _)]

end OracleCount.RegularSecond.Pilot
