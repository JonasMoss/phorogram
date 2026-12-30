module
public import GridCounts.StableLongBridgeSlice
import Mathlib.Tactic

/-! # A narrow hit after a predicted near contact

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Observe the path through b and after c. Count hits among the next N sites
of a strip about any exterior prediction with controlled drift. The lower
occupancy bound and the upper bound after a first hit have matching sums.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def longBridgeTrials (b c u r : ℝ) (f : ℕ → (ℝ → ℝ) → ℝ) (i : ℕ) :=
  longBridgeStrip b c (b+(i+1:ℝ)*u) r (f i)

variable {b c u r η : ℝ} {E : Set (ℝ → ℝ)} {f : ℕ → (ℝ → ℝ) → ℝ} {N : ℕ}

private theorem first_known (hb : 0 ≤ b) (hu : 0 < u) (he : MeasurableSet E)
    (hf : ∀ i, Measurable (f i)) (r : ℝ) (i : ℕ) :
    let a := b+(i+1:ℝ)*u
    let X (W : ℝ → ℝ) (v : ℝ) := W (if v ≤ b then max 0 v else max c v)
    let F := longBridgeFirst (outsideTrace b c ⁻¹' E) (longBridgeTrials b c u r f) i
    a < c → ∃ Q : Set (ℝ → ℝ), MeasurableSet Q ∧
      F = outsideTrace a c ⁻¹' Q ∧ ∀ p, X (outsideTrace a c p) = outsideTrace b c p := by
  intro a X F hac
  have hba : b ≤ a := le_add_of_nonneg_right (by positivity)
  have hX : Measurable X := Measurable.of_eval fun v => measurable_pi_apply _
  have hx (p) : X (outsideTrace a c p) = outsideTrace b c p := by
    funext v
    unfold X
    split
    · rename_i hv
      rw [outsideTrace_of_le (le_max_left _ _) (max_le (hb.trans hba) (hv.trans hba))]
      simp [outsideTrace,hv]
    rename_i hv
    rw [outsideTrace_of_ge hac (le_max_left _ _)]
    simp [outsideTrace,hv]
  let H (k : ℕ) := {W : ℝ → ℝ | |W (b+(k+1:ℝ)*u) - f k (X W)| ≤ r}
  have hm (k) : MeasurableSet (H k) := by
    unfold H
    exact measurableSet_le (by fun_prop) measurable_const
  have hs (p) (k : ℕ) (hk : k ≤ i) :
      outsideTrace a c p ∈ H k ↔ p ∈ longBridgeTrials b c u r f k := by
    have h₀ : 0 ≤ b+(k+1:ℝ)*u := by positivity
    have h₁ : b+(k+1:ℝ)*u ≤ a := by unfold a; gcongr
    simp only [H,Set.mem_ofPred_eq,hx,outsideTrace_of_le h₀ h₁,
      longBridgeTrials,longBridgeStrip]
  refine ⟨longBridgeFirst (X ⁻¹' E) H i,measurableSet_longBridgeFirst (he.preimage hX)
    (fun k _ => hm k) i i.lt_succ_self,?_,hx⟩
  ext p
  simp only [F,longBridgeFirst,Set.mem_preimage,Set.mem_sdiff,Set.mem_inter_iff,hx,
    hs p i le_rfl,Set.mem_iUnion]
  have heq : (∃ k, ∃ _ : k ∈ range i, outsideTrace a c p ∈ H k) ↔
      ∃ k, ∃ _ : k ∈ range i, p ∈ longBridgeTrials b c u r f k :=
    exists_congr fun k => exists_congr fun hk => hs p k (mem_range.mp hk).le
  rw [heq]

private theorem trials_upper (hb : 0 ≤ b) (hu : 0 < u) (hr : 0 ≤ r)
    (he : MeasurableSet E) (hf : ∀ i, Measurable (f i))
    (hη : 0 < η) (hη' : η < 1) (hN : (N:ℝ)*u ≤ η*(c-b))
    (i j : ℕ) (hj : j < N) (hij : i < j) :
    let F := longBridgeFirst (outsideTrace b c ⁻¹' E) (longBridgeTrials b c u r f) i
    lineLaw.real (F ∩ longBridgeTrials b c u r f j) ≤ lineLaw.real F *
      ((1-η)⁻¹ * longBridgeWeight r ((((j-i-1:ℕ):ℝ)+1) * u)) := by
  intro F
  let a := b+(i+1:ℝ)*u
  let z := b+(j+1:ℝ)*u
  have hba : b < a := lt_add_of_pos_right _ (by positivity)
  have haz : a < z := by unfold a z; gcongr
  have hz : z-b ≤ η*(c-b) := by
    have h : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
    unfold z
    rw [add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_right h hu.le).trans hN
  have hbc := pos_of_mul_pos_right ((sub_pos.mpr (hba.trans haz)).trans_le hz) hη.le
  have hzc : z < c := by linarith only [hz,mul_lt_of_lt_one_left hbc hη']
  let X (W : ℝ → ℝ) (v : ℝ) := W (if v ≤ b then max 0 v else max c v)
  have hX : Measurable X := Measurable.of_eval fun v => measurable_pi_apply _
  obtain ⟨Q,hQ,hF,hx⟩ := first_known (c:=c) hb hu he hf r i (haz.trans hzc)
  have h₁ : z-a ≤ η*(c-a) := by
    linarith only [hz,mul_le_of_le_one_left (sub_nonneg.mpr hba.le) hη'.le]
  have heq : z-a = (((j-i-1:ℕ):ℝ)+1)*u := by
    unfold z a
    rw [Nat.cast_sub (by omega),Nat.cast_sub hij.le,Nat.cast_one]
    ring
  have h₂ := longBridge_slice_upper (hb.trans hba.le) haz hzc hQ ((hf j).comp hX) hr hη' hη.le h₁
  have hh : longBridgeTrials b c u r f j = longBridgeStrip a c z r (f j ∘ X) := by
    ext p
    have hxp : X (outsideTrace a c p) = outsideTrace b c p := hx p
    simp only [longBridgeTrials,longBridgeStrip,Set.mem_ofPred_eq,Function.comp_apply,hxp,z]
  rw [heq] at h₂
  unfold F
  rw [hF,hh]
  exact h₂

private theorem visit_ratio {A B S : ℝ} (hb : 0 ≤ B) (hη : 0 < η)
    (hη' : η ≤ 1/2) (hS : 1 ≤ η*S)
    (h : A * ((1-η)*S) ≤ B * (1 + (1-η)⁻¹*S)) :
    A ≤ (1+8*η)*B := by
  have hs := pos_of_mul_pos_right (zero_lt_one.trans_le hS) hη.le
  have hm : 0 < 1-η := by linarith
  have h₁ : (1-η)⁻¹ ≤ 1+2*η := by
    rw [← one_div,div_le_iff₀ hm]
    nlinarith only [mul_le_mul_of_nonneg_left hη' hη.le]
  have h₂ : 1 + (1-η)⁻¹*S ≤ (1+8*η)*((1-η)*S) := by
    linarith only [hS,mul_le_mul_of_nonneg_right h₁ hs.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη' hη.le) hs.le]
  refine le_of_mul_le_mul_right (h.trans ((mul_le_mul_of_nonneg_left h₂ hb).trans_eq ?_))
    (mul_pos hm hs)
  ring

theorem longBridge_visit (hb : 0 ≤ b) (hu : 0 < u) (hr : 0 ≤ r)
    (he : MeasurableSet E) (hf : ∀ i, Measurable (f i))
    (hη : 0 < η) (hη' : η ≤ 1/2) (hN : (N:ℝ)*u ≤ η*(c-b))
    (hd : ∀ i < N, ∀ W ∈ E,
      (|f i W-splitChord W (b+(i+1:ℝ)*u) b c|+r)^2 ≤ η*((i+1:ℝ)*u))
    (hS : 1 ≤ η*(∑ i ∈ range N, longBridgeWeight r ((i+1:ℝ)*u))) :
    let U := outsideTrace b c ⁻¹' E
    let V := ⋃ i ∈ range N, longBridgeTrials b c u r f i
    lineLaw.real (U \ V) ≤ 8*η*lineLaw.real (U ∩ V) := by
  intro U V
  let w (i : ℕ) := longBridgeWeight r ((i+1:ℝ)*u)
  have hη₁ : η < 1 := by linarith
  have hm (i : ℕ) (_ : i < N) : MeasurableSet (longBridgeTrials b c u r f i) :=
    measurableSet_longBridgeStrip (hf i) _ _ _ _
  have h₁ (i : ℕ) (hi : i < N) : lineLaw.real U * ((1-η)*w i) ≤
      lineLaw.real (U ∩ longBridgeTrials b c u r f i) := by
    let z := b+(i+1:ℝ)*u
    have hz : b < z := lt_add_of_pos_right _ (by positivity)
    have h : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
    have heq : z-b = (i+1:ℝ)*u := by simp [z]
    have ht : z-b ≤ η*(c-b) := heq.trans_le ((mul_le_mul_of_nonneg_right h hu.le).trans hN)
    have hbc := pos_of_mul_pos_right ((sub_pos.mpr hz).trans_le ht) hη.le
    have ht' : 2*(z-b) ≤ c-b := by linarith only [ht,mul_le_mul_of_nonneg_right hη' hbc.le]
    have hzc : z < c := by linarith
    have h₂ := longBridge_slice_lower hb hz hzc he (hf i) hr hη₁.le ht'
      (fun W hW => by rw [heq]; exact hd i hi W hW)
    rw [heq] at h₂
    exact h₂
  have h₂ := longBridgeFirst_sum (U:=fun i => (1-η)⁻¹*w i)
    (he.preimage (measurable_outsideTrace b c)) hm
    (fun i _ => by unfold w longBridgeWeight; have := sub_pos.mpr hη₁; positivity) h₁
    (fun i _ j hj hij => trials_upper hb hu hr he hf hη hη₁ hN i j hj hij)
  rw [← mul_sum,← mul_sum] at h₂
  have h₃ := visit_ratio measureReal_nonneg hη hη' hS h₂
  have hv : MeasurableSet V := MeasurableSet.biUnion (range N).countable_toSet
    fun i hi => hm i (mem_range.mp hi)
  have h₄ : lineLaw.real (U \ V) + lineLaw.real (U ∩ V) = lineLaw.real U :=
    measureReal_sdiff_add_inter hv
  change lineLaw.real U ≤ (1+8*η)*lineLaw.real (U ∩ V) at h₃
  linarith only [h₃,h₄]

end OracleCount.GridCone
