module
public import GridCounts.StableSlideKnot
public import GridCounts.StableReturnCount
import Mathlib.Tactic

/-! # Charging endpoint slides between two returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Splice the rival segment into the optimum. If the marked knot is on
the optimum, the unchanged prefix and suffix stay outside its slide
window. If it is on the rival, the splice keeps the whole marked
triple. Only segments with large local excess require a separate charge.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def slideOpt (D h L : ℝ) (v : ℕ → (ℝ → ℝ) → ℤ) (w : Path × Path)
    (H s : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range j).filter fun i => i+2 ≤ j ∧ slideEligible D h L v w x i ∧
    slideClear h L (x (i+1)) y m ∧
    ∃ a f c d, returnPair (linePath w) H s x j y m a f c d ∧ a ≤ i ∧ i < f ∧ f+1-a ≤ M

def slideAlt (D h L : ℝ) (v : ℕ → (ℝ → ℝ) → ℤ) (w : Path × Path)
    (H s : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+2 ≤ m ∧ slideEligible D h L v w y i ∧
    slideClear h L (y (i+1)) x j ∧
    ∃ a f c d, returnPair (linePath w) H s x j y m a f c d ∧ c ≤ i ∧ i+2 ≤ d ∧ d-c ≤ M

variable {S : Set ℝ} {r D h L H s γ : ℝ} {w : Path × Path} {x y : ℕ → ℝ} {j m : ℕ}

private theorem slideClear.splice {v : ℕ → (ℝ → ℝ) → ℤ} {i a f c d : ℕ} {z : ℕ → ℝ}
    (clear : slideClear h L (x (i+1)) y m) (he : slideEligible D h L v w x i)
    (hx : Route S 0 r x j) (hD : L ≤ D) (hai : a ≤ i) (hif : i < f) (hf : f < j)
    (hc : c ≤ d) (hd : d ≤ m)
    (hzy : ∀ t ≤ d-c, z (a+1+t) = y (c+t)) (hzl : ∀ t ≤ a, z t = x t)
    (hzr : ∀ t ≤ j-(f+1), z (a+(d-c+2)+t) = x (f+1+t)) :
    slideClear h L (x (i+1)) z (a+(d-c+2)+(j-(f+1))) := by
  intro t ht hmem
  by_cases hl : t ≤ a
  · rw [hzl t hl] at hmem
    have hle := hx.mono.monotoneOn (by omega : t ≤ j) (by omega : i ≤ j) (hl.trans hai)
    linarith only [hle,he.1,hmem.1]
  by_cases hr : a+(d-c+2) ≤ t
  · let k := t-(a+(d-c+2))
    have hk : k ≤ j-(f+1) := by unfold k; omega
    have ht' := hzr k hk
    rw [Nat.add_sub_of_le hr] at ht'
    rw [ht'] at hmem
    have hle := hx.mono.monotoneOn (by omega : i+2 ≤ j) (by omega : f+1+k ≤ j) (by omega)
    linarith only [hle,he.2.2.1,hmem.2,hD]
  have ht' := hzy (t-(a+1)) (by omega)
  rw [Nat.add_sub_of_le (by omega : a+1 ≤ t)] at ht'
  rw [ht'] at hmem
  exact clear _ (by omega) hmem

private theorem slide_charge {I U : Finset ℕ} {M : ℕ} {W : ℝ → ℝ}
    (hf : (S ∩ Set.Icc 0 r).Finite) (hx : Route S 0 r x j)
    (hy : Route S 0 r y m) (hγ : 0 < γ)
    (h : ∀ i ∈ I, i ∉ U →
      ∃ c d : ℕ, d ≤ m ∧ (∀ t ∈ Ico c d, localSpan x j M i (y t)) ∧
        γ ≤ ∑ t ∈ Ico c d, edgeExcess S 0 (fee W id 0) (y t) (y (t+1))) :
    (I.card:ℝ) ≤ U.card +
      2*(M:ℝ)*(pathCost (fee W id 0) y 0 m - segmentValue S 0 r (fee W id 0))/γ := by
  rw [← card_filter_add_card_filter_not (s := I) (· ∈ U),Nat.cast_add,← hy.edgeExcess_sum]
  refine add_le_add (Nat.cast_le.mpr (card_le_card fun _ hi => (mem_filter.mp hi).2))
    (localSpan_bound (y := y) hx hγ ?_ ?_)
  · intro t ht
    exact edgeExcess_nonneg hf (hy.left ▸ hy.mem 0 (Nat.zero_le _)) (hy.site ht.le)
      (hy.site ht) (hy.inc t ht) _
  intro i hi
  exact h i (mem_filter.mp hi).1 (mem_filter.mp hi).2

theorem slide_return_count_many (hf : (S ∩ Set.Icc 0 r).Finite) (hx : Route S 0 r x j)
    (hb : BestPath S (fee (linePath w) id 0) x j) (hy : Route S 0 r y m)
    (hγ : 0 < γ) (hs : 0 < s) (hD : L ≤ D) (M : ℕ) (I : Finset ℤ) (v : ℕ → (ℝ → ℝ) → ℤ) :
    let budget := 2*(M:ℝ)*(pathCost (fee (linePath w) id 0) y 0 m -
      segmentValue S 0 r (fee (linePath w) id 0))/γ
    ((I.biUnion fun z => slideOpt D h L (fun i W => v i W+z) w H s M x j y m).card:ℝ) ≤
      (I.biUnion fun z => slideKnots S r D (γ+4*H^2/s) h L (fun i W => v i W+z) w x j).card + budget ∧
    ((I.biUnion fun z => slideAlt D h L (fun i W => v i W+z) w H s M x j y m).card:ℝ) ≤
      (I.biUnion fun z => slideKnots S r D (γ+4*H^2/s) h L (fun i W => v i W+z) w y m).card + budget := by
  have hx' := hx.turnNear_of_best hf hb (by positivity : 0 ≤ γ+4*H^2/s)
  constructor
  · refine slide_charge hf hx hy hγ ?_
    intro i hi hn
    obtain ⟨b,hb',hi⟩ := mem_biUnion.mp hi
    obtain ⟨hi,hij,he,hclear,a,f,c,d,⟨ha,hf',hc,hd,hl,hr⟩,hai,hif,hM⟩ := mem_filter.mp hi
    refine ⟨c,d,hd,?_,?_⟩
    · intro t ht
      obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
      have ht' := (ht₂.trans_le hd).le
      exact ⟨a,f+1,hai,by omega,hf',hM,
        (sub_pos.mp (hs.trans_le hl.1)).le.trans (hy.mono.monotoneOn (hc.trans hd) ht' ht₁),
        (hy.mono ht' hd ht₂).trans (sub_pos.mp (hs.trans_le hr.2.1))⟩
    by_contra! hg
    obtain ⟨z,hz,hzy,hzl,hzr⟩ := splice_returns hf hx hb hy ha hf' hc hd hs hl hr hg.le
    exact hn (mem_biUnion.mpr ⟨b,hb',mem_filter.mpr ⟨hi,hij,he,x,z,j,_,i,hx',hz,hij,rfl,rfl,rfl,
      hclear.splice he hx hD hai hif hf' hc hd hzy hzl hzr⟩⟩)
  refine slide_charge hf hy hy hγ ?_
  intro i hi hn
  obtain ⟨b,hb',hi⟩ := mem_biUnion.mp hi
  obtain ⟨hi,him,he,hclear,a,f,c,d,⟨ha,hf',hc,hd,hl,hr⟩,hci,hid,hM⟩ := mem_filter.mp hi
  refine ⟨c,d,hd,?_,?_⟩
  · intro t ht
    obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
    have ht' := (ht₂.trans_le hd).le
    exact ⟨c,d,hci,hid,hd,hM,hy.mono.monotoneOn (hc.trans hd) ht' ht₁,hy.mono ht' hd ht₂⟩
  by_contra! hg
  obtain ⟨z,hz,hzy,_,_⟩ := splice_returns hf hx hb hy ha hf' hc hd hs hl hr hg.le
  have h₀ := hzy (i-c) (by omega)
  have h₁ := hzy (i-c+1) (by omega)
  have h₂ := hzy (i-c+2) (by omega)
  rw [Nat.add_sub_of_le hci] at h₀
  rw [← Nat.add_assoc,← Nat.add_assoc,Nat.add_sub_of_le hci] at h₁ h₂
  exact hn (mem_biUnion.mpr ⟨b,hb',mem_filter.mpr ⟨hi,him,he,z,x,_,j,a+1+(i-c),hz,hx',by omega,h₀,h₁,h₂,hclear⟩⟩)

theorem slide_return_count (hf : (S ∩ Set.Icc 0 r).Finite) (hx : Route S 0 r x j)
    (hb : BestPath S (fee (linePath w) id 0) x j) (hy : Route S 0 r y m)
    (hγ : 0 < γ) (hs : 0 < s) (hD : L ≤ D) (M : ℕ) (v : ℕ → (ℝ → ℝ) → ℤ) :
    let budget := 2*(M:ℝ)*(pathCost (fee (linePath w) id 0) y 0 m -
      segmentValue S 0 r (fee (linePath w) id 0))/γ
    ((slideOpt D h L v w H s M x j y m).card:ℝ) ≤
      (slideKnots S r D (γ+4*H^2/s) h L v w x j).card + budget ∧
    ((slideAlt D h L v w H s M x j y m).card:ℝ) ≤
      (slideKnots S r D (γ+4*H^2/s) h L v w y m).card + budget := by
  simpa using slide_return_count_many (h:=h) (H:=H) hf hx hb hy hγ hs hD M {0} v

end OracleCount.GridCone
