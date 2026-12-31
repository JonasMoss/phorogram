module
public import GridCounts.StableTollSurges
public import GridCounts.StableVisitCrossJoin
import Mathlib.Tactic

/-! # Bound a return cost by exchanging two overlapping edges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
One exchange goes through the required knot. The other has nonnegative
reduced cost. The edges need only overlap in time.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}
variable {p s : ℕ} {y : ℕ → ℝ}
variable {F : ℝ → ℝ → ℝ} {k : ℕ}

theorem Route.pinToll_edge (hy : Route S l r y m) (hs : (S ∩ Icc l r).Finite)
    (oy : BestPath S F y m) (hk : k ≤ m) {z : ℝ} (hz : z ∈ S ∩ Icc l r) (hlt : z < y k) :
    pinToll S l z r F ≤ edgeExcess S l F z (y k) := by
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc hz.2.1 (le_refl r)))
  have h₁ := segmentValue_triangle hf hz.1 (hy.right ▸ hy.mem m le_rfl)
    ⟨hy.mem _ hk,hlt.le,(hy.site hk).2.2⟩ F
  have hf' := hf.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl z) (hy.site hk).2.2))
  have h₂ : segmentValue S z (y k) F ≤ F z (y k) := by
    let w (i : ℕ) := if i = 0 then z else y k
    have hw : Route S z (y k) w 1 := by
      refine ⟨rfl,rfl,?_,?_⟩
      · intro i _
        unfold w
        split
        · exact hz.1
        · exact hy.mem _ hk
      intro i hi
      have : i = 0 := by omega
      subst i
      exact hlt
    apply (segment_min hf' hz.1 (hy.mem _ hk) hlt.le F).2
    exact mem_routeCosts.mpr ⟨w,1,hw,trivial,by rw [pathCost_single]; rfl⟩
  have h₃ := hy.slide_segment_part hs hk le_rfl (fun n _ hn => hy.mem _ hn) F
  have h₄ := hy.optimum_segment hs oy hk le_rfl
  rw [hy.right] at h₃ h₄
  unfold pinToll edgeExcess
  linarith only [h₁,h₂,h₃,h₄]

theorem Route.pinToll_cross (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hab : a < b) (hb : b ≤ j) (hy : Route S l (x b) y m) (oy : BestPath S F y m)
    (hk : k < m) (h₁ : x a < y (k+1)) (h₂ : y k < x (a+1)) :
    pinToll S l (x a) (x b) F ≤ tollGain S l x F (a+1) - tollGain S l x F a +
      visitCrossFee F (x a) (x (a+1)) (y k) (y (k+1)) := by
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl l) (hx.site hb).2.2))
  have ha := hab.le.trans hb
  have h₃ := hy.pinToll_edge hf oy hk
    ⟨hx.mem _ ha,(hx.site ha).2.1,hx.mono.monotoneOn ha hb hab.le⟩ h₁
  have h₄ := edgeExcess_nonneg hf (hy.left ▸ hy.mem 0 (Nat.zero_le _)) (hy.site hk.le)
    ⟨hx.mem _ (hab.trans_le hb),(hx.site (hab.trans_le hb)).2.1,
      hx.mono.monotoneOn (hab.trans_le hb) hb hab⟩ h₂ F
  have h₅ := hy.edgeExcess_zero hf oy hk
  have h₆ := pathCost_add F x (Nat.zero_le a) a.le_succ
  rw [pathCost_single] at h₆
  unfold edgeExcess at h₃ h₄ h₅
  unfold visitCrossFee tollGain
  linarith only [h₃,h₄,h₅,h₆]

theorem Route.pinToll_later (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hia : i ≤ a) (hab : a ≤ b) (hb : b ≤ j) (W : ℝ → ℝ) (v : ℝ) :
    pinToll S l (x i) (x b) (fee W id v) ≤ pinToll S l (x a) (x b) (fee W id v) +
      (tollGain S l x (fee W id v) a - tollGain S l x (fee W id v) i) := by
  let F := fee W id v
  have h₁ := hx.toll_local_mono hs hia hab le_rfl hb W v
  have h₂ := pathCost_add F x (Nat.zero_le i) (hia.trans hab)
  have h₃ := pathCost_add F x (Nat.zero_le a) hab
  unfold tollLocal at h₁
  unfold F at h₂ h₃
  unfold pinToll tollGain
  linarith only [h₁,h₂,h₃]

theorem Route.toll_cross (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hia : i ≤ a) (hab : a < b) (hb : b ≤ j) (hy : Route S l (x b) y m)
    (oy : BestPath S (fee W id v) y m) (hk : k < m)
    (h₁ : x a < y (k+1)) (h₂ : y k < x (a+1)) :
    pinToll S l (x i) (x b) (fee W id v) ≤
      tollGain S l x (fee W id v) (a+1) - tollGain S l x (fee W id v) i +
      visitCrossFee (fee W id v) (x a) (x (a+1)) (y k) (y (k+1)) := by
  linarith only [hx.pinToll_later hs hia hab.le hb W v,hx.pinToll_cross hs hab hb hy oy hk h₁ h₂]

end OracleCount.GridCone
