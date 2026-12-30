module
public import GridCounts.StableLongBridgeChord
public import GridCounts.StableSignedHit
public import GridCounts.StableTollGeometry
import Mathlib.Tactic

/-! # A profitable split of an exterior optimum at signed price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Pay for the extra bin within the split saving. The conditional visit
estimate is unchanged because the price affects only the split test.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a b c A B L u r η v : ℝ} {S : Set ℝ} {N : ℕ}

theorem Route.best_height_shift_signed {l : ℝ} {W W' : ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ} (hx : Route S l r x j)
    (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) :
    BestPath S (fee W id v) x j → BestPath S (fee W' id v) x j := by
  have hh (a) (ha : a ∈ S ∩ Icc l r) (b) (hb : b ∈ S ∩ Icc l r) (_ : a < b) :
      fee W' id v a b = fee W id v a b := by
    simp only [fee,energy,he _ ha,he _ hb,add_sub_add_right_eq_sub]
  intro hb
  refine ⟨hx.mem,hx.inc,?_⟩
  intro y m h₀ h₁ hm hi
  have hy : Route S l r y m := ⟨h₀.trans hx.left,h₁.trans hx.right,hm,hi⟩
  rw [hx.cost_eq hh,hy.cost_eq hh]
  exact hb.best _ _ h₀ h₁ hm hi

def signedCross (S : Set ℝ) (L a c A B v : ℝ) (W : ℝ → ℝ) :=
  ∃ x j, Route (S \ Set.Ioo a c) 0 L x j ∧
    BestPath (S \ Set.Ioo a c) (fee W id v) x j ∧
    ∃ i < j, x i = A ∧ x (i+1) = B

theorem signedCross.hit {z : ℝ} {p : Path × Path}
    (hab : a ≤ b) (hbc : b < c)
    (hx : signedCross S L a c A B v (outsideTrace b c p))
    (hz : z ∈ S) (h₁ : A < z) (h₂ : z < B)
    (hv : v + (B-A)/((z-A)*(B-z)) * (r^2 - (splitRadius z A B)^2) < 0)
    (ht : |linePath p z - linePath p 0 - splitChord (outsideTrace b c p) z A B| ≤
      r) : signedHit S L a c v p := by
  obtain ⟨x,j,hx,hb,i,hi,rfl,rfl⟩ := hx
  let T := S \ Set.Ioo a c
  have he (t) (ht : t ∈ T ∩ Icc 0 L) :
      outsideTrace b c p t = linePath p t - linePath p 0 := by
    rcases le_or_gt t a with h|h
    · exact outsideTrace_of_le ht.2.1 (h.trans hab) c p
    exact outsideTrace_of_ge hbc (le_of_not_gt fun h' => ht.1.2 ⟨h,h'⟩) p
  have hb' : BestPath T (fee (linePath p) id v) x j :=
    hx.best_height_shift_signed (W:=outsideTrace b c p) (c:=linePath p 0)
      (fun t ht => by rw [he t ht,sub_add_cancel]) hb
  intro y k hy hbest
  by_contra hno
  have hr : BestPath S (fee (linePath p) id v) x j := by
    refine ⟨fun n hn => (hx.mem n hn).1,hx.inc,?_⟩
    intro w m hw₀ hwm hm hinc
    exact (hb'.best y k (hy.left.trans hx.left.symm) (hy.right.trans hx.right.symm)
      (fun n hn => ⟨hy.mem n hn,fun hk => hno ⟨n,hn,hk⟩⟩) hy.inc).trans
      (hbest.best w m (hw₀.trans (hx.left.trans hy.left.symm))
        (hwm.trans (hx.right.trans hy.right.symm)) hm hinc)
  have hc := hr.two (Nat.lt_succ_self i) hi hz h₁ h₂
  rw [pathCost_single,tollSplit_fee _ _ h₁ h₂] at hc
  have h₃ : |linePath p z - splitChord (linePath p) z (x i) (x (i+1))| ≤ r := by
    unfold splitChord at ht ⊢
    rw [he _ (hx.site hi.le),he _ (hx.site hi),sub_sub_sub_cancel_right] at ht
    convert ht using 2
    ring
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs] at h₄
  have h₅ := mul_le_mul_of_nonneg_left (sub_le_sub h₄ (le_refl ((splitRadius z (x i) (x (i+1)))^2)))
    (div_pos (sub_pos.mpr (h₁.trans h₂)) (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))).le
  unfold tollSplit at hc
  linarith only [h₅,hv,hc]

theorem signed_chord_visit (_hf : (S ∩ Icc 0 L).Finite)
    (hab : a ≤ b) (hb : 0 ≤ b) (hbc : b < c) (hu : 0 < u) (hr : 0 ≤ r)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hn : 0 < N) (hN : (N:ℝ)*u ≤ η*(c-b))
    (hc : √(2*π*u) ≤ 2*η*r*√N) (hl : A < b) (hu' : c ≤ B)
    (hz : ∀ i : ℕ, i < N → b+(i+1:ℝ)*u ∈ S ∧ r < splitRadius (b+(i+1:ℝ)*u) A B ∧
      v + (B-A)/((b+(i+1:ℝ)*u-A)*(B-(b+(i+1:ℝ)*u))) *
        (r^2 - (splitRadius (b+(i+1:ℝ)*u) A B)^2) < 0)
    {E : Set (ℝ → ℝ)} (he : MeasurableSet E)
    (hx : ∀ W ∈ E, signedCross S L a c A B v W)
    (h₁ : ∀ W ∈ E, (|splitChord W b A B - W b| + r)^2 ≤ η/4*u)
    (h₂ : ∀ W ∈ E, (splitChord W c A B - W c)^2*(N*u) ≤ η/4*(c-b)^2) :
    let U := outsideTrace b c ⁻¹' E
    let V := {p | signedHit S L a c v p}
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
    obtain ⟨hs,_,hprice⟩ := hz i (mem_range.mp hi)
    exact ⟨hp.1,(hx _ hp.1).hit hab hbc hs (hl.trans (lt_add_of_pos_right _ (by positivity)))
      (by linarith only [hk i (mem_range.mp hi),ht,hu']) hprice hh⟩
  exact (measureReal_mono (show U \ V ⊆ U \ T from
    fun _ h => ⟨h.1,fun h' => h.2 (hsub ⟨h.1,h'⟩).2⟩)).trans
      (hv.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)))

end OracleCount.GridCone
