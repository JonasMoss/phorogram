module

public import MenuSharp.NoiseSup
public import MenuSharp.Return
public import MenuSharp.Argmax
public import SharpCount.TwoBlocksModel
import Mathlib.Tactic

/-! # The event that a far point comes close to a high point

The walk g is seen from its cell e, to the left and to the right. Both sides stay under a line for L
steps (`Side`), and one of them comes back after J₁ or more steps, or the noise is large at a far
place (`FarEv`). `far_inner` is the bound for fixed noise. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The walk s from y stays nonnegative, and it comes back. -/
def Back (μ y a c : ℝ) (L J₁ n : ℕ) : Set (ℕ → ℝ) :=
  {s | s ∈ Up μ y L ∧ ∃ i, J₁ ≤ i ∧ i ≤ n ∧
    y + PhiFinite.drift μ s i ≤ (a + 2*y) + 2*(i:ℝ)^(3/8:ℝ) + c*i}

/-- The noise is large at a place that is at least J₁ cells away. -/
def BadNoise (h e J₁ n : ℕ) (ν : ℕ → ℝ) : Prop :=
  ∃ i ∈ Finset.Icc J₁ n, ∃ x ∈ Finset.range h,
    (i:ℝ)^(3/8:ℝ) < ν (h*(e-i)+x) ∨ (i:ℝ)^(3/8:ℝ) < ν (h*(e+i)+x)

/-- The start of both sides. -/
def rise (y₀ : ℝ) (e t : ℕ) (g ν : ℕ → ℝ) : ℝ := y₀ + (|g e| + |ν t|)

/-- The steps on the right of the cell e. -/
def fwd (e : ℕ) (g : ℕ → ℝ) (l : ℕ) : ℝ := -g (e+1+l)

/-- The event. -/
def FarEv (y₀ a c μ : ℝ) (h L J₁ n e t : ℕ) (g ν : ℕ → ℝ) : Prop :=
  back e g ∈ Up μ (rise y₀ e t g ν) L ∧ fwd e g ∈ Up μ (rise y₀ e t g ν) L ∧
    (back e g ∈ Back μ (rise y₀ e t g ν) a c L J₁ n ∨
      fwd e g ∈ Back μ (rise y₀ e t g ν) a c L J₁ n ∨ BadNoise h e J₁ n ν)

variable {y₀ a c μ : ℝ} {h L J₁ n e t : ℕ}

theorem back_measurable' (μ y a c : ℝ) (L J₁ n : ℕ) : MeasurableSet (Back μ y a c L J₁ n) := by
  have e : Back μ y a c L J₁ n = Up μ y L ∩ ⋃ i ∈ Finset.Icc J₁ n,
      {s | y + PhiFinite.drift μ s i ≤ (a + 2*y) + 2*(i:ℝ)^(3/8:ℝ) + c*i} := by
    ext s
    simp only [Back, mem_ofPred_eq, mem_inter_iff, mem_iUnion, Finset.mem_Icc, exists_prop, and_assoc]
  rw [e]
  refine (Up_meas μ y L).inter (Finset.measurableSet_biUnion _ fun i _ => ?_)
  exact measurableSet_le (((psum_measurable i).const_add _).const_add _) measurable_const

theorem bad_measurable (h e J₁ n : ℕ) : MeasurableSet {ν : ℕ → ℝ | BadNoise h e J₁ n ν} := by
  have e1 : {ν : ℕ → ℝ | BadNoise h e J₁ n ν} = ⋃ i ∈ Finset.Icc J₁ n, ⋃ x ∈ Finset.range h,
      ({ν | (i:ℝ)^(3/8:ℝ) < ν (h*(e-i)+x)} ∪ {ν | (i:ℝ)^(3/8:ℝ) < ν (h*(e+i)+x)}) := by
    ext ν; simp only [BadNoise, mem_ofPred_eq, mem_iUnion, mem_union, exists_prop]
  rw [e1]
  exact Finset.measurableSet_biUnion _ fun i _ => Finset.measurableSet_biUnion _ fun x _ =>
    (measurableSet_lt measurable_const (measurable_pi_apply _)).union
      (measurableSet_lt measurable_const (measurable_pi_apply _))

theorem fwd_measurable (e : ℕ) : Measurable (fwd e) :=
  measurable_pi_iff.2 fun _ => (measurable_pi_apply _).neg

theorem fwd_law (e : ℕ) : gaussLaw.map (fwd e) = gaussLaw := by
  have h1 : fwd e = (fun g l => -g l) ∘ fun g l => g (e+1+l) := rfl
  have m1 : Measurable fun (g : ℕ → ℝ) l => -g l :=
    measurable_pi_iff.2 fun l => (measurable_pi_apply l).neg
  have m2 : Measurable fun (g : ℕ → ℝ) l => g (e+1+l) :=
    measurable_pi_iff.2 fun l => measurable_pi_apply _
  rw [h1, ← Measure.map_map m1 m2, gaussLaw_shift, SharpCount.gaussLaw_neg]

theorem rise_measurable (y₀ : ℝ) (e t : ℕ) :
    Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => rise y₀ e t q.1 q.2 := by
  have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => |q.1 e| :=
    continuous_abs.measurable.comp ((measurable_pi_apply e).comp measurable_fst)
  have h2 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => |q.2 t| :=
    continuous_abs.measurable.comp ((measurable_pi_apply t).comp measurable_snd)
  exact (h1.add h2).const_add _

/-- Joint measurability of a side event. -/
theorem side_meas {α : Type*} [MeasurableSpace α] {Y : α → ℝ} {s : α → ℕ → ℝ} (hY : Measurable Y)
    (hs : Measurable s) (μ a c : ℝ) (L J₁ n : ℕ) :
    MeasurableSet {q | s q ∈ Up μ (Y q) L} ∧ MeasurableSet {q | s q ∈ Back μ (Y q) a c L J₁ n} := by
  have hd (i : ℕ) : Measurable fun q => Y q + PhiFinite.drift μ (s q) i :=
    hY.add (((psum_measurable i).comp hs).const_add _)
  have h1 : MeasurableSet {q | s q ∈ Up μ (Y q) L} := by
    have e : {q | s q ∈ Up μ (Y q) L} = ⋂ j ∈ Finset.Icc 1 L,
        {q | 0 ≤ Y q + PhiFinite.drift μ (s q) j} := by
      ext q; simp only [Up, mem_ofPred_eq, mem_iInter]
    rw [e]
    exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le measurable_const (hd j)
  refine ⟨h1, ?_⟩
  have e : {q | s q ∈ Back μ (Y q) a c L J₁ n} = {q | s q ∈ Up μ (Y q) L} ∩
      ⋃ i ∈ Finset.Icc J₁ n, {q | Y q + PhiFinite.drift μ (s q) i ≤
        (a + 2*Y q) + 2*(i:ℝ)^(3/8:ℝ) + c*i} := by
    ext q
    simp only [Back, mem_ofPred_eq, mem_inter_iff, mem_iUnion, Finset.mem_Icc, exists_prop, and_assoc]
  rw [e]
  exact h1.inter (Finset.measurableSet_biUnion _ fun i _ => measurableSet_le (hd i)
    ((((hY.const_mul 2).const_add _).add_const _).add_const _))

theorem farEv_measurable (y₀ a c μ : ℝ) (h L J₁ n e t : ℕ) :
    MeasurableSet {q : (ℕ → ℝ) × (ℕ → ℝ) | FarEv y₀ a c μ h L J₁ n e t q.1 q.2} := by
  have hY := rise_measurable y₀ e t
  have hb : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => back e q.1 :=
    (back_measurable e).comp measurable_fst
  have hf : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => fwd e q.1 :=
    (fwd_measurable e).comp measurable_fst
  obtain ⟨a1, a2⟩ := side_meas hY hb μ a c L J₁ n
  obtain ⟨b1, b2⟩ := side_meas hY hf μ a c L J₁ n
  exact a1.inter (b1.inter (a2.union (b2.union (measurable_snd (bad_measurable h e J₁ n)))))

/-- The walk is split at the cell e: first the cell, then the right side, then the left side. -/
theorem split_three (e : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂gaussLaw = ∫⁻ u, ∫⁻ v, ∫⁻ g,
      F (PriceLimit.glue e (g, PriceLimit.glue 1 (u, v))) ∂gaussLaw ∂gaussLaw ∂gaussLaw := by
  have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => F (PriceLimit.glue e (q.1, q.2)) :=
    hF.comp (PriceLimit.glue_measurable e)
  have h2 : Measurable fun h => ∫⁻ g, F (PriceLimit.glue e (g, h)) ∂gaussLaw :=
    h1.lintegral_prod_left'
  rw [glue_mean hF e, swap_mean (F := fun g h => F (PriceLimit.glue e (g, h))) h1, glue_mean h2 1]

/-- The indicator of the event, for a walk that is put together at the cell e. -/
theorem far_point (hL : L ≤ e) (hn : 4*n ≤ L) (u v g ν : ℕ → ℝ) :
    {g | FarEv y₀ a c μ h L J₁ n e t g ν}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)
      (PriceLimit.glue e (g, PriceLimit.glue 1 (u, v))) ≤
        (Back μ (y₀+(|u 0|+|ν t|)) a c L J₁ n).indicator 1 (back e g) *
          (Up μ (y₀+(|u 0|+|ν t|)) L).indicator 1 (fun l => -v l) +
        (Up μ (y₀+(|u 0|+|ν t|)) L).indicator 1 (back e g) *
          ((Back μ (y₀+(|u 0|+|ν t|)) a c L J₁ n).indicator 1 (fun l => -v l) +
          (Up μ (y₀+(|u 0|+|ν t|)) L).indicator 1 (fun l => -v l) *
            {ν | BadNoise h e J₁ n ν}.indicator 1 ν) := by
  set y := y₀+(|u 0|+|ν t|) with hy
  set G := PriceLimit.glue e (g, PriceLimit.glue 1 (u, v)) with hG
  by_cases hF : FarEv y₀ a c μ h L J₁ n e t G ν
  swap
  · rw [indicator_of_notMem (by exact hF)]; exact zero_le
  have g0 : G e = u 0 := by simp [hG, PriceLimit.glue]
  have g1 : rise y₀ e t G ν = y := by rw [rise, g0]
  have g2 : fwd e G = fun l => -v l := by
    funext l
    have q1 : ¬ e+1+l < e := by omega
    have q2 : ¬ e+1+l-e < 1 := by omega
    have q3 : e+1+l-e-1 = l := by omega
    simp only [fwd, hG, PriceLimit.glue, q1, q2, q3, ite_false]
  have g3 (j : ℕ) (hj : j ≤ L) : PhiFinite.drift μ (back e G) j = PhiFinite.drift μ (back e g) j := by
    unfold PhiFinite.drift
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    have h3 : SharpCount.Mesh.refl e l < e := by
      rw [SharpCount.Mesh.refl, ite_eq_left (by omega)]; omega
    simp [back, hG, PriceLimit.glue, h3]
  have hF' : G ∈ {g | FarEv y₀ a c μ h L J₁ n e t g ν} := hF
  obtain ⟨f1, f2, f3⟩ := hF
  rw [g1] at f1 f2 f3
  rw [g2] at f2 f3
  have f1' : back e g ∈ Up μ y L :=
    mem_Up.2 fun j h3 h4 => by rw [← g3 j h4]; exact mem_Up.1 f1 j h3 h4
  rw [indicator_of_mem hF', indicator_of_mem f1', indicator_of_mem f2]
  simp only [Pi.one_apply, mul_one, one_mul]
  rcases f3 with h3 | h3 | h3
  · have h4 : back e g ∈ Back μ y a c L J₁ n := by
      obtain ⟨-, i, i1, i2, i3⟩ := h3
      exact ⟨f1', i, i1, i2, by rw [← g3 i (by omega)]; exact i3⟩
    rw [indicator_of_mem h4]; exact le_self_add
  · rw [indicator_of_mem h3]
    exact le_add_left le_self_add
  · rw [indicator_of_mem (show ν ∈ {ν | BadNoise h e J₁ n ν} from h3)]
    exact le_add_left (le_add_left le_rfl)

/-- The three independent parts. -/
theorem far_parts {S B : Set (ℕ → ℝ)} (mS : MeasurableSet S) (mB : MeasurableSet B) (e : ℕ)
    (χ : ℝ≥0∞) : ∫⁻ v, ∫⁻ g, (B.indicator 1 (back e g) * S.indicator 1 (fun l => -v l) +
        S.indicator 1 (back e g) * (B.indicator 1 (fun l => -v l) +
          S.indicator 1 (fun l => -v l) * χ)) ∂gaussLaw ∂gaussLaw =
      gaussLaw B * gaussLaw S + gaussLaw S * (gaussLaw B + gaussLaw S * χ) := by
  have mneg : Measurable fun (g : ℕ → ℝ) l => -g l :=
    measurable_pi_iff.2 fun l => (measurable_pi_apply l).neg
  have lawB (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
      ∫⁻ g, A.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (back e g) ∂gaussLaw = gaussLaw A := by
    rw [← lintegral_map (measurable_one.indicator hA) (back_measurable e), back_law,
      lintegral_indicator_one hA]
  have lawF (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
      ∫⁻ v, A.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (fun l => -v l) ∂gaussLaw = gaussLaw A := by
    rw [← lintegral_map (measurable_one.indicator hA) mneg, SharpCount.gaussLaw_neg,
      lintegral_indicator_one hA]
  have mb (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) : Measurable fun g =>
      A.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (back e g) :=
    (measurable_one.indicator hA).comp (back_measurable e)
  have mf (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) : Measurable fun v : ℕ → ℝ =>
      A.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (fun l => -v l) :=
    (measurable_one.indicator hA).comp mneg
  have i1 (v : ℕ → ℝ) : ∫⁻ g, (B.indicator 1 (back e g) * S.indicator 1 (fun l => -v l) +
      S.indicator 1 (back e g) * (B.indicator 1 (fun l => -v l) +
        S.indicator 1 (fun l => -v l) * χ)) ∂gaussLaw =
      gaussLaw B * S.indicator 1 (fun l => -v l) + gaussLaw S * (B.indicator 1 (fun l => -v l) +
        S.indicator 1 (fun l => -v l) * χ) := by
    rw [lintegral_add_left ((mb B mB).mul_const _), lintegral_mul_const _ (mb B mB),
      lintegral_mul_const _ (mb S mS), lawB B mB, lawB S mS]
  simp only [i1]
  have n1 : ∫⁻ v, (B.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (fun l => -v l) +
      S.indicator 1 (fun l => -v l) * χ) ∂gaussLaw = gaussLaw B + gaussLaw S * χ := by
    rw [lintegral_add_left (mf B mB), lintegral_mul_const _ (mf S mS), lawF S mS, lawF B mB]
  have n2 : Measurable fun v : ℕ → ℝ => B.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (fun l => -v l) +
      S.indicator 1 (fun l => -v l) * χ := (mf B mB).add ((mf S mS).mul_const _)
  rw [lintegral_add_left ((mf S mS).const_mul _), lintegral_const_mul _ (mf S mS),
    lintegral_const_mul _ n2, n1, lawF S mS]

/-- The numbers. -/
theorem far_numbers {K₁ K₂ E y : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hJ : 1 ≤ J₁) (hL : 1 ≤ L)
    (ha : 0 ≤ a) (hy0 : 0 ≤ y) (hE : 0 ≤ E) {pS pB χ : ℝ≥0∞} (hχ : χ ≤ 1)
    (hS : pS ≤ ENNReal.ofReal (K₁*(1+y)/√L))
    (hB : pB ≤ ENNReal.ofReal (K₂*(1+y)/√L * ((1+(a+2*y))/√J₁ + 2*(J₁:ℝ)^(-(1/8):ℝ) + E))) :
    pB * pS + pS * (pB + pS * χ) ≤
      ENNReal.ofReal ((8*K₁*K₂+K₁^2)/L*(1+a+y)^4*((J₁:ℝ)^(-(1/8):ℝ) + E)) +
        ENNReal.ofReal ((8*K₁*K₂+K₁^2)/L*(J₁:ℝ)^(1/4:ℝ)) * χ := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hJ0 : (0:ℝ) < J₁ := by exact_mod_cast hJ
  have hsL := Real.sqrt_pos.2 hL0
  set j8 := (J₁:ℝ)^(-(1/8):ℝ) with hj8
  have j0 : 0 < j8 := Real.rpow_pos_of_pos hJ0 _
  have j1 : 1/√(J₁:ℝ) ≤ j8 := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hJ0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hJ) (by norm_num)
  set w := 1+a+y with hw
  have hw1 : 1 ≤ w := by linarith
  have hyw : 1+y ≤ w := by linarith
  have rho : (1+(a+2*y))/√J₁ + 2*j8 + E ≤ 4*w*(j8+E) := by
    have h3 : (1+(a+2*y))/√J₁ ≤ 2*w*j8 := by
      calc (1+(a+2*y))/√J₁ = (1+(a+2*y))*(1/√J₁) := by ring
        _ ≤ 2*w*j8 := by gcongr; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hw1) j0.le, mul_nonneg (sub_nonneg.2 hw1) hE]
  have hsq : √(L:ℝ)*√L = L := Real.mul_self_sqrt hL0.le
  have c1 : pB * pS ≤ ENNReal.ofReal (4*K₁*K₂/L*w^3*(j8+E)) := by
    refine (mul_le_mul' hB hS).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ K₂*w/√L * (4*w*(j8+E)) * (K₁*w/√L) := by gcongr
      _ = 4*K₁*K₂/(√L*√L)*w^3*(j8+E) := by field_simp
      _ = _ := by rw [hsq]
  have j4 : 0 < (J₁:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hJ0 _
  have c2 : pS * pS * χ ≤ ENNReal.ofReal (K₁^2/L*w^4*j8) +
      ENNReal.ofReal ((8*K₁*K₂+K₁^2)/L*(J₁:ℝ)^(1/4:ℝ)) * χ := by
    have h3 : pS * pS ≤ ENNReal.ofReal (K₁^2/L*w^2) := by
      refine (mul_le_mul' hS hS).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ (K₁*w/√L)*(K₁*w/√L) := by gcongr
        _ = K₁^2/(√L*√L)*w^2 := by field_simp
        _ = _ := by rw [hsq]
    have h4 : w^2 ≤ w^4*j8 + (J₁:ℝ)^(1/4:ℝ) := by
      have h5 : 1 ≤ j8*(J₁:ℝ)^(1/4:ℝ) := by
        rw [hj8, ← Real.rpow_add hJ0]
        exact Real.one_le_rpow (by exact_mod_cast hJ) (by norm_num)
      set b := (J₁:ℝ)^(1/4:ℝ)
      rcases le_total (w^2) b with h6 | h6
      · have : 0 ≤ w^4*j8 := by positivity
        linarith
      · have h7 : 1 ≤ w^2*j8 := by
          calc 1 ≤ j8*b := h5
            _ ≤ j8*w^2 := by gcongr
            _ = _ := mul_comm _ _
        have : w^2*1 ≤ w^2*(w^2*j8) := by gcongr
        nlinarith
    have h7 : ENNReal.ofReal (K₁^2/L*w^2) ≤ ENNReal.ofReal (K₁^2/L*w^4*j8) +
        ENNReal.ofReal ((8*K₁*K₂+K₁^2)/L*(J₁:ℝ)^(1/4:ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h8 : K₁^2/L ≤ (8*K₁*K₂+K₁^2)/L := by gcongr; nlinarith [mul_pos hK₁ hK₂]
      have h9 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ K₁^2/(L:ℝ))
      have h10 := mul_le_mul_of_nonneg_right h8 j4.le
      linarith
    refine (mul_le_mul' (h3.trans h7) le_rfl).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_of_le_one_right' hχ) le_rfl
  have c3 : pS * pB ≤ ENNReal.ofReal (4*K₁*K₂/L*w^3*(j8+E)) := by rw [mul_comm]; exact c1
  rw [mul_add, ← mul_assoc, ← add_assoc]
  refine (add_le_add (add_le_add c1 c3) c2).trans ?_
  rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have k1 : w^3 ≤ w^4 := pow_le_pow_right₀ hw1 (by norm_num)
  calc _ ≤ 4*K₁*K₂/L*w^4*(j8+E) + 4*K₁*K₂/L*w^4*(j8+E) + K₁^2/L*w^4*(j8+E) := by
        gcongr; linarith
    _ = _ := by ring

/-- **The bound for a fixed noise.** -/
theorem far_inner : ∃ K : ℝ, 0 < K ∧ ∀ (y₀ a c μ : ℝ) (h L J₁ n e t : ℕ) (ν : ℕ → ℝ), 0 ≤ y₀ →
    0 ≤ a → 0 ≤ c → 1 ≤ J₁ → 1 ≤ L → 4*n ≤ L → L ≤ e → |μ| * √L ≤ 1 →
    ∫⁻ g, {g | FarEv y₀ a c μ h L J₁ n e t g ν}.indicator 1 g ∂gaussLaw ≤ ∫⁻ u,
      (ENNReal.ofReal (K/L*(1+a+(y₀+(|u 0|+|ν t|)))^4 * ((J₁:ℝ)^(-(1/8):ℝ) + c*√n)) +
        ENNReal.ofReal (K/L*(J₁:ℝ)^(1/4:ℝ)) * {ν | BadNoise h e J₁ n ν}.indicator 1 ν) ∂gaussLaw := by
  obtain ⟨K₁, hK₁, h1⟩ := stay_side
  obtain ⟨K₂, hK₂, h2⟩ := stay_return
  refine ⟨8*K₁*K₂ + K₁^2, by positivity, fun y₀ a c μ h L J₁ n e t ν hy₀ ha hc hJ hL hn hLe hμ => ?_⟩
  have mF : Measurable fun g => {g | FarEv y₀ a c μ h L J₁ n e t g ν}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g :=
    measurable_one.indicator (measurable_prodMk_right (farEv_measurable y₀ a c μ h L J₁ n e t))
  rw [split_three e mF]
  refine lintegral_mono fun u => ?_
  have hy0 : 0 ≤ y₀+(|u 0|+|ν t|) := by positivity
  refine (lintegral_mono fun v => lintegral_mono fun g => far_point hLe hn u v g ν).trans ?_
  rw [far_parts (Up_meas _ _ _) (back_measurable' _ _ _ _ _ _ _)]
  refine far_numbers hK₁ hK₂ hJ hL ha hy0 (by positivity)
    (indicator_le_self' (fun _ _ => zero_le) ν) ?_ ?_
  · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (h1 L μ _ hL hμ hy0)
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (h2 L J₁ n μ _ (a+2*(y₀+(|u 0|+|ν t|))) 2 c hJ hn hμ hy0
      (by positivity) (by norm_num) hc)

end OracleCount.MenuSharp
