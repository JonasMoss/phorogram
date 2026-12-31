module
public import GridCounts.StableTollSplit
import Mathlib.Tactic

/-! # Remove both ends from the block sum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Retain a prescribed number of complete blocks on each side.
Charge discarded barriers to two monotone parts of the prefix gain.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {u h ε q L t : ℝ} {k K : ℕ} {p : Path × Path}

def tollInterior (S : Set ℝ) (l : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j K P : ℕ) (v H : ℝ) :=
  ∑ i ∈ range (j/K) with P ≤ i ∧ (i+3+P)*K < j, max 0 (tollBarrier S l W x j K i v - H)

theorem tollShort.single {e : ℝ} (h : tollShort S W x j K v e) (hab : a < b)
    (hb : b ≤ j) (hl : b ≤ a + K) : tollLocal S W x a b v ≤ e*|v| := by
  have hi : tollFamily {0} (fun _ : ℕ => a) (fun _ => b) j := by
    simp [tollFamily,hab,hb]
  simpa using h _ _ _ hi (fun _ _ => hl)

theorem Route.toll_interior {H : ℝ} {P : ℕ} (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hK : 0 < K) (hH : 0 ≤ H)
    (ha : a + (3+P)*K < j) (W : ℝ → ℝ) (v : ℝ) :
    let G := tollGain S l x (fee W id v)
    G a - tollInterior S l W x j K P v H ≤
      G ((P+1)*K) + (G j - tollBarrierTail S l W x j K v H) := by
  intro G
  let B := tollBlock j K
  let s := (P+1)*K
  have hj : a ≤ j := by omega
  have hs' : s ≤ j := by
    have : s ≤ (3+P)*K := Nat.mul_le_mul_right K (by omega)
    omega
  let D (i : ℕ) := min (G (B i)) (G s) + max (G (B i)) (G a)
  have hfull : B (j/K) = j := min_eq_right ((Nat.lt_mul_div_succ j hK).le.trans_eq (Nat.mul_comm _ _))
  have h₀ : 0 ≤ G (B 0) := by
    have hh := (hx.tollPrefix_min hs (P:=∅) (by simp [viaSites])
      (show B 0 ≤ j from min_le_right ..) (fee W id v)).2
    rw [tollPrefix_empty] at hh
    exact sub_nonneg.mpr hh
  have hD : D (j/K) - D 0 ≤ G s + G j - G a := by
    unfold D
    rw [hfull,max_eq_left (show G a ≤ G j from hx.toll_gain_mono hs hj le_rfl _)]
    have h₁ : 0 ≤ G s := h₀.trans (hx.toll_gain_mono hs
      ((min_le_left ..).trans (by unfold s; gcongr; omega)) hs' _)
    exact sub_le_sub (add_le_add_left (min_le_right ..) _)
      ((le_add_of_nonneg_left (le_min h₀ h₁)).trans' (le_max_right ..))
  have hsum : tollBarrierTail S l W x j K v H - tollInterior S l W x j K P v H ≤
      D (j/K) - D 0 := by
    unfold tollBarrierTail tollInterior
    rw [sum_filter,← sum_sub_distrib,← sum_range_sub D]
    refine sum_le_sum fun i hi => ?_
    have hstep : B i ≤ B (i+1) := by unfold B tollBlock; gcongr; omega
    have hm : G (B i) ≤ G (B (i+1)) := hx.toll_gain_mono hs hstep (min_le_right ..) _
    have hmin : min (G (B i)) (G s) ≤ min (G (B (i+1))) (G s) := min_le_min hm le_rfl
    have hmax : max (G (B i)) (G a) ≤ max (G (B (i+1))) (G a) := max_le_max hm le_rfl
    split
    · rw [sub_self]
      exact sub_nonneg.mpr (add_le_add hmin hmax)
    rename_i hn
    rw [sub_zero]
    have hb : i*K ≤ B (i+2) := by
      refine le_min (by gcongr; omega) ?_
      exact (Nat.mul_le_mul_right K i.le_succ).trans (tollBlock.start hi hK)
    have hh : 0 ≤ tollLocal S W x (i*K) (B (i+2)) v := sub_nonneg.mpr (hx.slide_segment_part hs hb
      (min_le_right ..) (fun n _ hn => hx.mem _ (hn.trans (min_le_right ..))) _)
    refine (max_le (sub_nonneg.mpr hm)
      ((sub_le_self _ hH).trans (sub_le_self _ hh))).trans ?_
    unfold D
    by_cases hi' : i < P
    · have hle : G (B (i+1)) ≤ G s := hx.toll_gain_mono hs
        ((min_le_left ..).trans (by unfold s; gcongr; omega)) hs' _
      rw [min_eq_left hle,min_eq_left (hm.trans hle)]
      linarith only [hmax]
    · have hout : j ≤ (i+3+P)*K := le_of_not_gt (fun h => hn ⟨by omega,h⟩)
      have hge : G a ≤ G (B i) := by
        refine hx.toll_gain_mono hs (le_min ?_ hj) (min_le_right ..) _
        simp only [Nat.add_mul] at ha hout ⊢
        omega
      rw [max_eq_left hge,max_eq_left (hge.trans hm)]
      linarith only [hmin]
  change G a - _ ≤ G s + _
  linarith only [hsum,hD]

theorem Route.toll_interior_pair {H e : ℝ} {P : ℕ} (hx : Route S l r x j)
    (hs : (S ∩ Icc l r).Finite) (hK : 0 < K) (hH : 0 ≤ H) (hv : 0 < v) (he : 0 ≤ e)
    (ha : a < j)
    (hl : v*(4*e) < tollLocal S W x 0 a (-v) + tollLocal S W x 0 a v)
    (hr : v*(4*e) < tollLocal S W x a j (-v) + tollLocal S W x a j v)
    (h : ∀ w : ℝ, w = -v ∨ w = v →
      tollShort S W x j ((3+P)*K) w (e/2) ∧
      tollGain S l x (fee W id w) j - tollBarrierTail S l W x j K w H ≤ e/2*v) :
    ∃ w : ℝ, (w = -v ∨ w = v) ∧ v*e < tollInterior S l W x j K P w H := by
  have hroom : a + (3+P)*K < j := by
    by_contra! hn
    have h₁ := tollShort.single (h _ (.inl rfl)).1 ha le_rfl hn
    have h₂ := tollShort.single (h _ (.inr rfl)).1 ha le_rfl hn
    rw [abs_neg,abs_of_pos hv] at h₁
    rw [abs_of_pos hv] at h₂
    linarith only [h₁,h₂,hr,mul_nonneg he hv.le]
  have hb (w : ℝ) (hw : w = -v ∨ w = v) :
      tollLocal S W x 0 a w ≤ tollInterior S l W x j K P w H + e*v := by
    have h₁ := hx.toll_interior hs hK hH hroom W w
    have h₂ : (P+1)*K ≤ (3+P)*K := Nat.mul_le_mul_right K (by omega)
    obtain ⟨hs',ht⟩ := h w hw
    have h₃ := tollShort.single hs' (show 0 < (P+1)*K by positivity) (by omega) (by omega)
    rw [show |w| = v by rcases hw with rfl|rfl <;> simp [abs_of_pos hv],tollLocal,hx.left] at h₃
    change tollGain S l x (fee W id w) ((P+1)*K) ≤ _ at h₃
    rw [tollLocal,hx.left]
    change tollGain S l x (fee W id w) a ≤ _
    dsimp only at h₁
    linarith only [h₁,h₃,ht]
  by_cases hh : v*e < tollInterior S l W x j K P (-v) H
  · exact ⟨-v,.inl rfl,hh⟩
  exact ⟨v,.inr rfl,by linarith only [hl,hb _ (.inl rfl),hb _ (.inr rfl),le_of_not_gt hh]⟩

end OracleCount.GridCone
