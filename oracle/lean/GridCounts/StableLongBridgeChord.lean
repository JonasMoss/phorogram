module
public import GridCounts.StableLongBridgeVisit
public import GridCounts.StableSlideHit
public import GridCounts.StableSiteFiber
import Mathlib.Tactic

/-! # A predicted crossing edge forces a visit with high probability

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At a near contact through b, condition on the trace through b and from c
onward. A split within the next N mesh steps of an exterior optimal edge
forces every full optimizer into the deleted cell, even in a tie.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a b c A B L u r η : ℝ} {S : Set ℝ} {N : ℕ}

def longBridgeCross (S : Set ℝ) (L a c A B : ℝ) (W : ℝ → ℝ) :=
  ∃ x j, Route (S \ Set.Ioo a c) 0 L x j ∧
    BestPath (S \ Set.Ioo a c) (fee W id 0) x j ∧
    ∃ i < j, x i = A ∧ x (i+1) = B

theorem longBridgeCross.hit {z : ℝ} {p : Path × Path} (hf : (S ∩ Icc 0 L).Finite)
    (hab : a ≤ b) (hbc : b < c)
    (hx : longBridgeCross S L a c A B (outsideTrace b c p))
    (hz : z ∈ S) (h₁ : A < z) (h₂ : z < B)
    (ht : |linePath p z - linePath p 0 - splitChord (outsideTrace b c p) z A B| <
      splitRadius z A B) : slideHit S L a c 0 p := by
  obtain ⟨x,j,hx,hb,i,hi,rfl,rfl⟩ := hx
  let T := S \ Set.Ioo a c
  have he (t) (ht : t ∈ T ∩ Icc 0 L) :
      outsideTrace b c p t = linePath p t - linePath p 0 := by
    rcases le_or_gt t a with h|h
    · exact outsideTrace_of_le ht.2.1 (h.trans hab) c p
    exact outsideTrace_of_ge hbc (le_of_not_gt fun h' => ht.1.2 ⟨h,h'⟩) p
  have hb' : BestPath T (fee (linePath p) id 0) x j :=
    hx.best_height_shift (W:=outsideTrace b c p) (c:=linePath p 0)
      (fun t ht => by rw [he t ht,sub_add_cancel]) hb
  intro y k hy
  by_contra hno
  have hr : BestPath S (fee (linePath p) id 0) x j := by
    refine ⟨fun n hn => (hx.mem n hn).1,hx.inc,?_⟩
    intro w m hw₀ hwm hm hinc
    have hw : Route S 0 L w m := ⟨hw₀.trans hx.left,hwm.trans hx.right,hm,hinc⟩
    refine (hb'.best y k (hy.1.left.trans hx.left.symm) (hy.1.right.trans hx.right.symm)
      (fun n hn => ⟨hy.1.mem n hn,fun hk => hno ⟨n,hn,hk⟩⟩) hy.1.inc).trans ?_
    have hcost := hy.2
    rw [add_zero] at hcost
    exact hcost.trans ((hw.minimum (P:=fun _ _ => True) trivial hf _).2
      (mem_routeCosts.mpr ⟨w,m,hw,trivial,rfl⟩))
  have ht' := hr.split_exterior hi hz h₁ h₂
  unfold splitChord at ht ht'
  rw [he _ (hx.site hi.le),he _ (hx.site hi),sub_sub_sub_cancel_right] at ht
  exact ht.not_ge (by convert ht' using 2; ring)

theorem longBridge_weight_sum (hu : 0 < u) (hr : 0 ≤ r) (hη : 0 < η)
    (hn : 0 < N) (hc : √(2*π*u) ≤ 2*η*r*√N) :
    1 ≤ η*(∑ i ∈ range N, longBridgeWeight r ((i+1:ℝ)*u)) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have h : (N:ℝ)*longBridgeWeight r (N*u) ≤
      ∑ i ∈ range N, longBridgeWeight r ((i+1:ℝ)*u) := by
    rw [show (N:ℝ)*longBridgeWeight r (N*u) = ∑ _i ∈ range N, longBridgeWeight r (N*u) by simp]
    refine sum_le_sum fun i hi => ?_
    have h₁ : (i:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hi
    unfold longBridgeWeight
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hη.le)
  unfold longBridgeWeight
  rw [show 2*π*((N:ℝ)*u) = 2*π*u*N by ring,sqrt_mul (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc (sqrt_nonneg (N:ℝ)),
    congrArg (fun s : ℝ => 2*η*r*s) (sq_sqrt hn'.le)]

theorem longBridge_drift {v d : ℝ} (W : ℝ → ℝ) (hbc : b < c) (hu : 0 < u)
    (hr : 0 ≤ r) (hη : 0 < η) (hv : u ≤ v) (hv' : v ≤ c-b) (hv'' : v ≤ d)
    (h₁ : (|splitChord W b A B - W b| + r)^2 ≤ η/4*u)
    (h₂ : (splitChord W c A B - W c)^2*d ≤ η/4*(c-b)^2) :
    (|splitChord W (b+v) A B - splitChord W (b+v) b c|+r)^2 ≤ η*v := by
  let t := v/(c-b)
  let X := splitChord W b A B - W b
  let Y := splitChord W c A B - W c
  have h := sub_pos.mpr hbc
  have hv₀ := hu.trans_le hv
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one h).mpr hv'
  have he : splitChord W (b+v) A B - splitChord W (b+v) b c = (1-t)*X+t*Y := by
    unfold X Y t splitChord
    rw [add_sub_cancel_left]
    simp only [div_eq_mul_inv]
    field_simp
    ring
  have h₃ : |(1-t)*X+t*Y| + r ≤ (|X|+r) + t*|Y| := by
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht]
    linarith only [mul_nonneg ht (abs_nonneg X)]
  have h₄ : (t*|Y|)^2 ≤ η/4*v := by
    rw [mul_pow,sq_abs]
    have hy : Y^2*v ≤ η/4*(c-b)^2 :=
      (mul_le_mul_of_nonneg_left hv'' (sq_nonneg _)).trans h₂
    unfold t
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hy hv₀.le]
  have h₅ : (|X|+r)^2 ≤ η/4*v := h₁.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [he]
  refine (pow_le_pow_left₀ (by positivity) h₃ 2).trans ?_
  linarith only [h₄,h₅,sq_nonneg ((|X|+r)-t*|Y|)]

theorem longBridge_chord_visit (hf : (S ∩ Icc 0 L).Finite)
    (hab : a ≤ b) (hb : 0 ≤ b) (hbc : b < c) (hu : 0 < u) (hr : 0 ≤ r)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hn : 0 < N) (hN : (N:ℝ)*u ≤ η*(c-b))
    (hc : √(2*π*u) ≤ 2*η*r*√N) (hl : A < b) (hu' : c ≤ B)
    (hz : ∀ i : ℕ, i < N → b+(i+1:ℝ)*u ∈ S ∧ r < splitRadius (b+(i+1:ℝ)*u) A B)
    {E : Set (ℝ → ℝ)} (he : MeasurableSet E)
    (hx : ∀ W ∈ E, longBridgeCross S L a c A B W)
    (h₁ : ∀ W ∈ E, (|splitChord W b A B - W b| + r)^2 ≤ η/4*u)
    (h₂ : ∀ W ∈ E, (splitChord W c A B - W c)^2*(N*u) ≤ η/4*(c-b)^2) :
    let U := outsideTrace b c ⁻¹' E
    let V := {p | slideHit S L a c 0 p}
    lineLaw.real (U \ V) ≤ 8*η*lineLaw.real (U ∩ V) := by
  let f (i : ℕ) (W : ℝ → ℝ) := splitChord W (b+(i+1:ℝ)*u) A B
  have hm (i) : Measurable (f i) := by unfold f splitChord; fun_prop
  have hk (i : ℕ) (hi : i < N) : (i+1:ℝ)*u ≤ N*u := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hu.le
  have ht : N*u < c-b := hN.trans_lt
    (mul_lt_of_lt_one_left (sub_pos.mpr hbc) (by linarith only [hη']))
  have hv := longBridge_visit hb hu hr he hm hη hη' hN
    (fun i hi W hw => longBridge_drift W hbc hu hr hη
      (le_mul_of_one_le_left hu.le (by simp)) ((hk i hi).trans ht.le)
      (hk i hi) (h₁ W hw) (h₂ W hw)) (longBridge_weight_sum hu hr hη hn hc)
  intro U V
  let T := ⋃ i ∈ range N, longBridgeTrials b c u r f i
  have hsub : U ∩ T ⊆ U ∩ V := by
    intro p hp
    obtain ⟨i,hi,hh⟩ := Set.mem_iUnion₂.mp hp.2
    obtain ⟨hs,hr'⟩ := hz i (mem_range.mp hi)
    exact ⟨hp.1,(hx _ hp.1).hit hf hab hbc hs (hl.trans (lt_add_of_pos_right _ (by positivity)))
      (by linarith only [hk i (mem_range.mp hi),ht,hu']) (lt_of_le_of_lt hh hr')⟩
  exact (measureReal_mono (show U \ V ⊆ U \ T from
    fun _ h => ⟨h.1,fun h' => h.2 (hsub ⟨h.1,h'⟩).2⟩)).trans
      (hv.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)))

end OracleCount.GridCone
