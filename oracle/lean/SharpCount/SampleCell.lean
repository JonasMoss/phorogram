module

public import SharpCount.SampleEvent
public import SharpCount.UnitWindow

/-! # The three unit statements in one cell of the sample

The cell has length h in probability time and the fitted curve has energy at most one on it. If the
Poisson path of the cell has a property of Lemma 5, then the same holds for the histogram, with the
factor √(nh). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T a h p x β δ : ℝ}

/-- The up-crossings with observation in I that are not β-robust: the empirical count passes the
fitted count by at most β, or falls short of it by at most β just before. -/
def weakUps (β : ℝ) (X : Fin n → ℝ) (B : Bins) (I : Set ℝ) : ℕ :=
  Set.ncard {i : Fin n | X i ∈ I ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0 ∧
    (-β ≤ gap X B (X i) ∨ gap X B (X i) + 1 ≤ β)}

theorem weakUps_le (β : ℝ) (X : Fin n → ℝ) (B : Bins) (I : Set ℝ) :
    weakUps β X B I ≤ ups X B I :=
  Set.ncard_le_ncard (fun _ hi => ⟨hi.1, hi.2.1⟩) (Set.toFinite _)

theorem weakUps_mono (X : Fin n → ℝ) (B : Bins) {I J : Set ℝ} (h : I ⊆ J) {β β' : ℝ}
    (hβ : β ≤ β') : weakUps β X B I ≤ weakUps β' X B J :=
  Set.ncard_le_ncard (fun _ hi => ⟨h hi.1, hi.2.1,
    hi.2.2.imp (fun h => by linarith) fun h => by linarith⟩) (Set.toFinite _)

theorem weakUps_union (β : ℝ) (X : Fin n → ℝ) (B : Bins) (I J : Set ℝ) :
    weakUps β X B (I ∪ J) ≤ weakUps β X B I + weakUps β X B J := by
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rintro i ⟨h1 | h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

/-! ### The three properties of a path -/

/-- Up-crossings are close to tube mass. -/
def TubeGood (a δ ε : ℝ) (τ : Finset ℝ) : Prop := ∀ u, HasEnergyOn u 0 1 1 →
  |ε * unitUps ε 0 τ u univ - ∫ s in (0:ℝ)..1, tri a (preState ε τ s - u s)| ≤ δ

/-- Few up-crossings are not β-robust. -/
def RobustGood (β δ ε : ℝ) (τ : Finset ℝ) : Prop := ∀ u, HasEnergyOn u 0 1 1 →
  ε * ((unitUps ε 0 τ u univ : ℝ) - unitUps ε β τ u univ) ≤ δ

/-- Few up-crossings lie in D. -/
def SmallGood (D : Set ℝ) (δ ε : ℝ) (τ : Finset ℝ) : Prop := ∀ u, HasEnergyOn u 0 1 1 →
  ε * (unitUps ε 0 τ u D : ℝ) ≤ δ

/-- Up-crossings of the cell, in a set of window times. -/
theorem cell_ups (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hh : 0 < h) (hnh : 1 ≤ (n:ℝ)*h)
    {u : ℝ → ℝ} (hgap : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x → prim f x ∈ Ioc p (p+h) →
      preState (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) ((prim f x-p)/h) -
        u ((prim f x-p)/h) = gap X B x/√((n:ℝ)*h)) (D : Set ℝ) :
    ups X B {x | prim f x ∈ Ioc p (p+h) ∧ (prim f x-p)/h ∈ D} =
      unitUps (1/√((n:ℝ)*h)) 0 (windowJumps p h (times f X)) u D := by
  have hs : 0 < √((n:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  have h1 := cell_ncard hr hpos hh hnh hgap fun t y => t ∈ D ∧ y ∈ Ioc (-1:ℝ) 0
  unfold ups unitUps
  simp only [mem_ofPred_eq, and_assoc] at h1 ⊢
  rw [h1]
  congr 1
  ext t
  simp only [mem_ofPred_eq, true_or, and_true, mem_Ioc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · rw [← sub_pos, ← sub_pos (b := -(1/√((n:ℝ)*h)))]
    constructor <;> intro h2
    · have := div_pos h2 hs; field_simp at this ⊢; linarith
    · have := mul_pos hs h2; field_simp at this ⊢; linarith
  · exact mul_nonpos_iff.trans ⟨fun h => h.elim And.right fun h => (hs.not_ge h.1).elim,
      fun h => .inl ⟨hs.le, h⟩⟩

theorem cell_small (hD : Dens f g) (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hB : FreePartition B) (hh : 0 < h) (hnh : 1 ≤ (n:ℝ)*h) {D : Set ℝ}
    (hu : HasEnergyOn (timeCurve f X B T) p (p+h) 1)
    (hG : SmallGood D δ (1/√((n:ℝ)*h)) (windowJumps p h (times f X))) :
    (ups X B {x | prim f x ∈ Ioc p (p+h) ∧ (prim f x-p)/h ∈ D} : ℝ) ≤ √((n:ℝ)*h)*δ := by
  obtain ⟨u, hu1, hgap⟩ := window_gap hD hr hT hn hB hh hnh hu
  have hs : 0 < √((n:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  rw [cell_ups hr hpos hh hnh hgap D]
  have := mul_le_mul_of_nonneg_left (hG u hu1) hs.le
  rwa [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at this

theorem cell_robust (hD : Dens f g) (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hB : FreePartition B) (hh : 0 < h) (hnh : 1 ≤ (n:ℝ)*h) (hβ : 0 < β)
    (hu : HasEnergyOn (timeCurve f X B T) p (p+h) 1)
    (hG : RobustGood β δ (1/√((n:ℝ)*h)) (windowJumps p h (times f X))) :
    (weakUps β X B (prim f ⁻¹' Ioc p (p+h)) : ℝ) ≤ √((n:ℝ)*h)*δ := by
  classical
  obtain ⟨u, hu1, hgap⟩ := window_gap hD hr hT hn hB hh hnh hu
  have hs : 0 < √((n:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  have hG := mul_le_mul_of_nonneg_left (hG u hu1) hs.le
  rw [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at hG
  refine le_trans ?_ hG
  let ε := 1/√((n:ℝ)*h)
  let τ := windowJumps p h (times f X)
  let y (t : ℝ) := preState ε τ t - u t
  have he : 0 < ε := by unfold ε; positivity
  have hse : √((n:ℝ)*h)*ε = 1 := by unfold ε; field_simp
  let U := {t | t ∈ τ ∧ t ∈ (univ : Set ℝ) ∧ y t ∈ Ioc (-ε) 0 ∧
    ((0:ℝ) = 0 ∨ (y t < -0*ε ∧ 0*ε < preState ε τ t + ε - u t))}
  let W := {t | t ∈ τ ∧ t ∈ (univ : Set ℝ) ∧ y t ∈ Ioc (-ε) 0 ∧
    (β = 0 ∨ (y t < -β*ε ∧ β*ε < preState ε τ t + ε - u t))}
  have hU : U.Finite := τ.finite_toSet.subset fun t ht => ht.1
  have hWU : W ⊆ U := fun t ht => ⟨ht.1, ht.2.1, ht.2.2.1, .inl rfl⟩
  have h1 : weakUps β X B (prim f ⁻¹' Ioc p (p+h)) ≤ (U \ W).ncard := by
    have h2 := cell_ncard hr hpos hh hnh hgap fun _ y => y ∈ Ioc (-1:ℝ) 0 ∧ (-β ≤ y ∨ y + 1 ≤ β)
    refine le_trans (le_of_eq h2) (Set.ncard_le_ncard ?_ (hU.subset sdiff_subset))
    rintro t ⟨h3, h4, h5⟩
    have h4 : √((n:ℝ)*h)*y t ∈ Ioc (-1:ℝ) 0 := h4
    have h5 : -β ≤ √((n:ℝ)*h)*y t ∨ √((n:ℝ)*h)*y t + 1 ≤ β := h5
    have h6 : y t = ε*(√((n:ℝ)*h)*y t) := by rw [← mul_assoc, mul_comm ε, hse, one_mul]
    refine ⟨⟨h3, mem_univ _, ⟨?_, ?_⟩, .inl rfl⟩, fun h7 => ?_⟩
    · rw [h6]; nlinarith [h4.1]
    · rw [h6]; exact mul_nonpos_of_nonneg_of_nonpos he.le h4.2
    · rcases h7.2.2.2 with h8 | ⟨h8, h9⟩
      · exact hβ.ne' h8
      · have h9 : β*ε < y t + ε := by unfold y; linarith
        rw [h6] at h8 h9
        rcases h5 with h5 | h5 <;> nlinarith
  have h2 := Set.ncard_sdiff_add_ncard_of_subset hWU hU
  have h3 : (weakUps β X B (prim f ⁻¹' Ioc p (p+h)) : ℝ) + W.ncard ≤ U.ncard := by
    exact_mod_cast (Nat.add_le_add_right h1 _).trans h2.le
  exact le_sub_iff_add_le.mpr h3

/-! ### Tube mass of a cell -/

/-- Tube mass of the cell in window coordinates. -/
theorem cell_tube_eq (hD : Dens f g) (ha : 0 < a) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hp : 0 ≤ p) (hh : 0 < h) (hph : p+h ≤ 1) {u : ℝ → ℝ}
    (hgap : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x → prim f x ∈ Ioc p (p+h) →
      preState (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) ((prim f x-p)/h) -
        u ((prim f x-p)/h) = gap X B x/√((n:ℝ)*h))
    (hu : Measurable u) :
    tubeTime a T f X B (Ioc p (p+h)) = √((n:ℝ)*h) * ∫ s in (0:ℝ)..1, tri (a/√(T*h))
      (preState (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) s - u s) := by
  let c := √(T*h)
  have hTh : 0 < T*h := by positivity
  have hc : 0 < c := Real.sqrt_pos.mpr hTh
  have hcc : c*c = T*h := Real.mul_self_sqrt hTh.le
  have hs : √((n:ℝ)*h) = T*c := by
    rw [hn, show T^3*h = T^2*(T*h) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le]
  let y (s : ℝ) := preState (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) s - u s
  have hy : Measurable y := (measurable_preState _ _).sub hu
  let ψ (t : ℝ) := T^2*tri a (c*y ((t-p)/h))
  have htri := (continuous_tri a).measurable
  have hψ : Measurable ψ := (htri.comp ((hy.comp (by fun_prop)).const_mul c)).const_mul _
  have hS : MeasurableSet (prim f ⁻¹' Ioc p (p+h)) :=
    (prim_cont hD.cont).measurable measurableSet_Ioc
  have h1 : tubeTime a T f X B (Ioc p (p+h)) =
      ∫ x in prim f ⁻¹' Ioc p (p+h), T^2*tri a (gap X B x/T) ∂densLaw f := by
    rw [tubeTime, measureReal_def, tubeMeasure, withDensity_apply _ hS,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (tri_ge_zero ha _))]
    exact ((htri.comp ((measurable_gap X B).div_const T)).const_mul _).aestronglyMeasurable
  have hae : ∀ᵐ x ∂densLaw f, x ∈ Icc (0:ℝ) 1 ∧ 0 < f x := by
    have h3 : ∀ᵐ x ∂densLaw f, x ∈ Ioc (0:ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
    have h4 : ∀ᵐ x ∂densLaw f, 0 < f x := by
      rw [densLaw, ae_withDensity_iff (hD.cont.measurable.ennreal_ofReal)]
      exact Eventually.of_forall fun x hx => by simpa using hx
    filter_upwards [h3, h4] with x h3 h4 using ⟨Ioc_subset_Icc_self h3, h4⟩
  have h2 : (∫ x in prim f ⁻¹' Ioc p (p+h), T^2*tri a (gap X B x/T) ∂densLaw f) =
      ∫ x in prim f ⁻¹' Ioc p (p+h), ψ (prim f x) ∂densLaw f := by
    refine setIntegral_congr_ae hS ?_
    filter_upwards [hae] with x hx hm
    have h3 := hgap x hx.1 hx.2 hm
    have h4 : gap X B x/T = c*y ((prim f x-p)/h) := by
      unfold y; rw [h3, hs]; field_simp
    simp only [ψ, h4]
  rw [h1, h2, ← setIntegral_map measurableSet_Ioc hψ.aestronglyMeasurable
    (prim_cont hD.cont).aemeasurable, hD.map, uniformTime,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc hp hph),
    ← intervalIntegral.integral_of_le (by linarith)]
  have h5 := intervalIntegral.integral_comp_div_sub (a := p) (b := p+h)
    (fun s => T^2*tri a (c*y s)) hh.ne' (p/h)
  have h6 : (fun t => T^2*tri a (c*y (t/h-p/h))) = ψ := by
    funext t; simp only [ψ, sub_div]
  rw [h6, show p/h-p/h = 0 by ring, show (p+h)/h-p/h = 1 by field_simp; ring, smul_eq_mul] at h5
  rw [h5, intervalIntegral.integral_const_mul]
  simp only [tri_scale hc, intervalIntegral.integral_div]
  change _ = √((n:ℝ)*h)*∫ s in (0:ℝ)..1, tri (a/c) (y s)
  rw [hs]
  field_simp
  rw [show c^2 = h*T by rw [sq, hcc]; ring]

/-- Up-crossings against tube mass in one cell. -/
theorem cell_tube (hD : Dens f g) (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (ha : 0 < a)
    (hT : 0 < T) (hn : (n:ℝ) = T^3) (hB : FreePartition B) (hp : 0 ≤ p) (hh : 0 < h)
    (hph : p+h ≤ 1) (hnh : 1 ≤ (n:ℝ)*h)
    (hu : HasEnergyOn (timeCurve f X B T) p (p+h) 1)
    (hG : TubeGood (a/√(T*h)) δ (1/√((n:ℝ)*h)) (windowJumps p h (times f X))) :
    |upsTime f X B (Ioc p (p+h)) - tubeTime a T f X B (Ioc p (p+h))| ≤ √((n:ℝ)*h)*δ := by
  obtain ⟨u₀, hu0, hgap0⟩ := window_gap hD hr hT hn hB hh hnh hu
  let u (t : ℝ) := u₀ (max 0 (min t 1))
  have huu {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : u t = u₀ t := by
    unfold u; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hu1 : HasEnergyOn u 0 1 1 := hu0.congr_on fun t ht => huu ht
  have hm : Measurable u :=
    (hu0.continuousOn.comp_continuous (by fun_prop) clip_mem).measurable
  have hgap : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x → prim f x ∈ Ioc p (p+h) →
      preState (1/√((n:ℝ)*h)) (windowJumps p h (times f X)) ((prim f x-p)/h) -
        u ((prim f x-p)/h) = gap X B x/√((n:ℝ)*h) := fun x hx hf hxp => by
    rw [← hgap0 x hx hf hxp, huu ⟨div_nonneg (by linarith [hxp.1]) hh.le,
      (div_le_one hh).mpr (by linarith [hxp.2])⟩]
  have hs : 0 < √((n:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  have h1 := cell_ncard hr hpos hh hnh hgap fun _ y => y ∈ Ioc (-1:ℝ) 0
  have h2 : upsTime f X B (Ioc p (p+h)) =
      unitUps (1/√((n:ℝ)*h)) 0 (windowJumps p h (times f X)) u univ := by
    rw [← cell_ups hr hpos hh hnh hgap univ, upsTime]
    simp only [mem_univ, and_true]
    rfl
  rw [h2, cell_tube_eq hD ha hT hn hp hh hph hgap hm]
  have h3 := mul_le_mul_of_nonneg_left (hG u hu1) hs.le
  rwa [← abs_of_pos hs, ← abs_mul, mul_sub, ← mul_assoc, abs_of_pos hs,
    mul_one_div_cancel hs.ne', one_mul] at h3

end OracleCount.SharpCount
