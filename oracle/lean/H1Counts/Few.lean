module

public import H1Counts.ConstTest
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Simultaneously for all small curves, few robust crossings occur in a
prescribed set of small measure. The constants do not depend on the set. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount

theorem HasEnergyOn.reflect {u : ℝ → ℝ} {E : ℝ} (hu : HasEnergyOn u 0 1 E) (c : ℝ) :
    HasEnergyOn (fun t => c - u (1-t)) 0 1 E := by
  refine ⟨hu.nonneg, ?_⟩
  intro ι _ s t h
  have h' : DisjointIntervals 0 1 (fun i => 1 - t i) (fun i => 1 - s i) :=
    ⟨fun i => by linarith [h.right i], fun i => by linarith [h.lt i],
      fun i => by linarith [h.left i], fun i j hij => by
        rcases h.sep hij with h | h
        · right; linarith
        · left; linarith⟩
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) (hu.bound h')
  congr 1 <;> ring

private lemma fine_scale {θ : ℝ} (ht : 0 < θ) :
    ∃ l : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, C * width (J+l) = width J ∧
      ∀ ε : ℝ, width J ≤ 2*ε → width (J+l) ≤ θ*ε/4 := by
  obtain ⟨l,hl⟩ : ∃ l : ℕ, width l < θ/8 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually_lt_const (show 0 < θ/8 by positivity)).exists
  refine ⟨l, 1 / width l, (le_div_iff₀ (width_pos _)).mpr ?_, fun J => ?_⟩
  · rw [one_mul]
    exact (width_anti.antitone (Nat.zero_le l)).trans_eq (by simp [width])
  rw [show width (J+l) = width J * width l by rw [width,width,width,pow_add]]
  constructor
  · have := width_pos l
    field_simp
  · intro ε he
    linarith only [mul_le_mul_of_nonneg_left hl.le (width_pos J).le,
      mul_le_mul_of_nonneg_right he ht.le]

private lemma exp_small (A : ℝ) {ν : ℝ} (hν : 0 < ν) : ∃ y : ℝ, 1 ≤ y ∧ A * exp (-y) ≤ ν := by
  have h : Tendsto (fun y : ℝ => A * exp (-y)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero).const_mul A
  obtain ⟨y, h1, h2⟩ := ((eventually_ge_atTop (1:ℝ)).and (h.eventually (Iio_mem_nhds hν))).exists
  exact ⟨y, h1, le_of_lt h2⟩

private lemma nearest {z w Y : ℝ} (hw : 0 < w) (hz : |z| ≤ Y) :
    ∃ a : ℤ, |z - (a:ℝ) * w / 8| ≤ w/2 ∧ |a| ≤ (⌈8*Y/w + 1⌉₊ : ℕ) := by
  let a := round (z * 8 / w)
  have h1 := abs_sub_round (z * 8 / w)
  refine ⟨a, ?_, ?_⟩
  · have he : z - (a:ℝ) * w / 8 = (z * 8 / w - a) * (w/8) := by field_simp
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < w/8)]
    nlinarith
  · have h2 : |(a:ℝ)| ≤ 8*Y/w + 1 := by
      have h3 : |z * 8 / w| ≤ 8*Y/w := by
        rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0:ℝ) < 8)]
        exact div_le_div_of_nonneg_right (by linarith) hw.le
      have h4 := abs_sub_abs_le_abs_sub (a:ℝ) (z*8/w)
      rw [abs_sub_comm] at h4
      linarith
    have := h2.trans (Nat.le_ceil _)
    exact_mod_cast this

universe w

/-- The number of robust crossings inside D is at most κ/ε. -/
theorem few_crossings {β κ ν : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1/2) (hκ : 0 < κ) (hν : 0 < ν) :
    ∃ η δ ε₀ : ℝ, 0 < η ∧ 0 < δ ∧ 0 < ε₀ ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ε : ℝ} {τ : Ω → Finset ℝ}, MeshLaws P ε τ → ε < ε₀ →
    ∀ D : Set ℝ, MeasurableSet D → Weight (ind D) → volume.real (D ∩ Ico 0 1) ≤ δ →
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ ν ∧
      ∀ w ∈ G, ∀ u, HasEnergyOn u 0 1 (η^2) → (∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ η) →
        (((crossings ε β (τ w) u).filter (· ∈ D)).card : ℝ) ≤ κ / ε := by
  have hκ5 : 0 < κ/5 := by positivity
  obtain ⟨y, hy, hy'⟩ := exp_small 48 (half_pos hν)
  have hB : 1 ≤ tubeFactor * y^12 :=
    one_le_mul_of_one_le_of_one_le tubeFactor_ge (one_le_pow₀ hy)
  obtain ⟨l, C, hC, hscale⟩ := fine_scale hβ
  obtain ⟨m, hm⟩ := weighted_shift l hC hy hB hκ5
  have hwm := width_pos m
  let K := ⌈8*(8*y)/width m + 1⌉₊
  obtain ⟨x, hx1, hx⟩ := exp_small (2 + 2 + (2*K+1)*2) (half_pos hν)
  have hx0 := zero_lt_one.trans_le hx1
  obtain ⟨δ, hδ, ε₁, hε₁, hbd⟩ := boundary_small hx0 hκ5
  refine ⟨min (width m/2) 1, δ, min (width m/2) ε₁, by positivity, hδ, by positivity, ?_⟩
  intro Ω _ P _ ε τ h hsmall D hD hW hDδ
  obtain ⟨he₀, he₁⟩ := lt_min_iff.mp hsmall
  have he := h.positive
  obtain ⟨J, hJ, hJ'⟩ := covering_radius he h.small
  have hj : m < J+l := by
    have : m < J := by
      by_contra! hn
      linarith only [width_anti.antitone hn, hJ', he₀]
    omega
  obtain ⟨hc, hs⟩ := hscale J
  have hb : |-(β*ε/2)| ≤ C*width (J+l) := by
    rw [abs_neg, abs_of_pos (by positivity), hc]
    nlinarith
  have hεC : ε ≤ C * width (J+l) := hc.symm ▸ hJ
  obtain ⟨G₀, hg₀, hp₀, σ, hσ, hσ'⟩ := h.reverse
  have hW' : Weight (fun t => ind D (1-t)) := hW.reflect
  let D' := (fun t : ℝ => 1 - t) ⁻¹' D
  have hDD : ind D' = fun t => ind D (1-t) := by
    funext t; simp only [ind, D', indicator, mem_preimage, Pi.one_apply]
  have hD' : MeasurableSet D' := (by fun_prop : Measurable (fun t : ℝ => 1 - t)) hD
  have hDδ' : volume.real (D' ∩ Ico 0 1) ≤ δ := by
    refine le_trans (le_of_eq ?_) hDδ
    have h1 : D' ∩ Ico 0 1 = (fun t : ℝ => 1 - t) ⁻¹' (D ∩ Ioc 0 1) := by
      ext t; simp only [D', mem_inter_iff, mem_preimage, mem_Ico, mem_Ioc]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨a, by linarith, by linarith⟩
      · rintro ⟨a, b, c⟩; exact ⟨a, by linarith, by linarith⟩
    rw [h1, measureReal_def, (Measure.measurePreserving_sub_left volume (1:ℝ)).measure_preimage
      (hD.inter measurableSet_Ioc).nullMeasurableSet, measureReal_def]
    congr 1
    exact measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEqSet.refl _ D) Ico_ae_eq_Ioc.symm)
  have hWD' : Weight (ind D') := by rw [hDD]; exact hW'
  obtain ⟨T₁, t1, p1, q1⟩ := h.tube_event hy
  obtain ⟨T₂, t2, p2, q2⟩ := hσ.tube_event hy
  obtain ⟨W₁, t3, p3, q3⟩ := weighted_event h hW hy hC (g := terminalSign (J+l) (-(β*ε/2)))
    (fun _ => fewBreaks_sign _)
  obtain ⟨W₂, t4, p4, q4⟩ := weighted_event hσ hWD' hy hC (g := terminalSign (J+l) (-(β*ε/2)))
    (fun _ => fewBreaks_sign _)
  obtain ⟨S₀, t5, p5, q5⟩ := ind_test h hW hD hδ hDδ hx0
  obtain ⟨S₁, t6, p6, q6⟩ := sign_tests h hW hD hδ hDδ hx0 m 0
  obtain ⟨S₂, t7, p7, q7⟩ := sign_tests hσ hWD' hD' hδ hDδ' hx0 m K
  refine ⟨((((((G₀ ∩ T₁) ∩ T₂) ∩ W₁) ∩ W₂) ∩ S₀) ∩ S₁) ∩ S₂,
    ((((((hg₀.inter t1).inter t2).inter t3).inter t4).inter t5).inter t6).inter t7, ?_, ?_⟩
  · have hp0 : P.real G₀ᶜ = 0 := by simp [measureReal_def, hp₀]
    simp only [compl_inter]
    have u1 := measureReal_union_le (μ := P) (((((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) ∪ W₂ᶜ) ∪ S₀ᶜ ∪ S₁ᶜ) S₂ᶜ
    have u2 := measureReal_union_le (μ := P) (((((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) ∪ W₂ᶜ) ∪ S₀ᶜ) S₁ᶜ
    have u3 := measureReal_union_le (μ := P) ((((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) ∪ W₂ᶜ) S₀ᶜ
    have u4 := measureReal_union_le (μ := P) (((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) ∪ W₁ᶜ) W₂ᶜ
    have u5 := measureReal_union_le (μ := P) ((G₀ᶜ ∪ T₁ᶜ) ∪ T₂ᶜ) W₁ᶜ
    have u6 := measureReal_union_le (μ := P) (G₀ᶜ ∪ T₁ᶜ) T₂ᶜ
    have u7 := measureReal_union_le (μ := P) G₀ᶜ T₁ᶜ
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at p6
    linarith
  · rintro w ⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ u hu ha
    have hη1 : min (width m/2) 1 ≤ 1 := min_le_right _ _
    have hη2 : min (width m/2) 1 ≤ width m/2 := min_le_left _ _
    have hη0 : 0 ≤ min (width m/2) 1 := by positivity
    have hu1 := hu.mono le_rfl le_rfl (pow_le_one₀ hη0 hη1)
    obtain ⟨hτ, e1⟩ := q3 w g3
    obtain ⟨hτ', e2⟩ := q4 w g4
    let Z := preState ε (τ w)
    let U := fun t => Z 1 - u (1-t)
    have hU : HasEnergyOn U 0 1 1 := hu1.reflect _
    have hZ1 : |Z 1| ≤ 8*y := e1.windows.global hy h.small (preState_zero hτ) (right_mem_Icc.mpr zero_le_one)
    obtain ⟨a, ha1, ha2⟩ := nearest hwm hZ1
    obtain ⟨v, hv⟩ := exists_rounded hu1 (J+l)
    obtain ⟨v', hv'⟩ := exists_rounded hU (J+l)
    have r1 := hm m le_rfl J _ ε (τ w) Z (ind D) hj h.small hεC hb hW hτ (preState_zero hτ)
      (measurable_preState _ _) e1 (timePeak_le_of_tubeMass hB hJ (q1 w g1)) u hu1 0
      (by intro t ht; simpa using (ha t ht).trans (hη2.trans (by linarith))) v hv
    have r2 := hm m le_rfl J _ ε (σ w) _ (ind D') hj h.small hεC hb hWD' hτ' (preState_zero hτ')
      (measurable_preState _ _) e2 (timePeak_le_of_tubeMass hB hJ (q2 w g2)) U hU a
      (by
        intro t ht
        have h1 := (ha (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans hη2
        have h2 : U t - (a:ℝ) * width m / 8 = (Z 1 - (a:ℝ) * width m / 8) - u (1-t) := by
          simp only [U]; ring
        rw [h2]
        exact (abs_sub _ _).trans (by linarith)) v' hv'
    have b0 := (q5 w g5).trans (hbd ε he he₁)
    have b1 := (q6 w g6 0 (by simp)).trans (hbd ε he he₁)
    have b2 := (q7 w g7 a ha2).trans (hbd ε he he₁)
    rw [hσ' w g0] at r2 b2
    simp only [hDD] at r2 b2
    have hmr : Measurable (fun x : ℝ => if -(β*ε/2) < x then (1:ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const
    have hbr : ∀ x : ℝ, (if -(β*ε/2) < x then (1:ℝ) else 0) ∈ Icc (0:ℝ) 1 := by
      intro x; split <;> simp
    have key := crossings_in_le (D := D) he hβ hβ' hτ hW
      (fun t ht => (hv.approx t ht).trans (hs ε hJ'))
      (fun t ht => (hv'.approx t ht).trans (hs ε hJ'))
      (hv.rule_integrable hu1 hmr hbr (measurable_preState _ _))
      (hv'.rule_integrable hU hmr hbr (measurable_preState _ _))
    rw [le_div_iff₀ he, mul_comm]
    refine key.trans ?_
    rw [abs_lt] at r1 r2
    rw [abs_le] at b0 b1 b2
    change (-(κ/5) < realization ε (τ w) (fun t => ind D t * if -(β*ε/2) < preState ε (τ w) t - v t
      then 1 else 0) - _ ∧ _) at r1
    linarith [r1.1, r2.1, b0.2, b1.1, b2.1]

end OracleCount
