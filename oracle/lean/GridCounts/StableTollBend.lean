module
public import GridCounts.StableTollRunHeight
import Mathlib.Tactic

/-! # The second price difference on an arbitrary prefix

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare at twice the price and extend the signed optimizer by the zero-price suffix.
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
variable {ρ M : ℝ}

def tollBend (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (v : ℝ) (b : ℕ) :=
  tollGain S 0 x (fee W id (2*v)) b - 2*tollGain S 0 x (fee W id v) b

theorem Route.toll_bend (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (hb : b ≤ j) (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m) :
    pathCost (fee W id 0) y 0 m - pathCost (fee W id 0) x 0 b ≤ tollBend S W x v b := by
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl 0) (hx.site hb).2.2))
  have hv := (hy.minimum (P:=fun _ _ => True) trivial hf (fee W id (2*v))).2
    (mem_routeCosts.mpr ⟨y,m,hy,trivial,rfl⟩)
  change segmentValue S 0 (x b) _ ≤ pathCost _ y 0 m at hv
  rw [fee_path_price] at hv
  unfold tollBend tollGain
  rw [← hy.optimum_cost hf oy,fee_path_price _ _ (2*v) x,fee_path_price _ _ v x,fee_path_price _ _ v y]
  linarith only [hv]

theorem Route.toll_bend_near (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j)
    (hb : b ≤ j) (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hg : tollBend S W x v b ≤ H) :
    ∃ z, turnNear S 0 r H W z (m+(j-b)) ∧ ∀ k ≤ m, z k = y k := by
  obtain ⟨z,hz,hzy,_,he⟩ := hx.toll_append hy hb le_rfl (fee W id 0)
  rw [hx.right] at hz
  refine ⟨z,⟨hz,?_⟩,hzy⟩
  change _ ≤ segmentValue S 0 r (fee W id 0) + H
  rw [he,← hx.optimum_cost hs ox,← pathCost_add _ _ (Nat.zero_le b) hb]
  linarith only [hg,hx.toll_bend hs hb hy oy]

theorem Route.toll_bend_nonneg (hx : Route S 0 r x j) (hs : (S ∩ Icc 0 r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hb : b ≤ j) (v : ℝ) : 0 ≤ tollBend S W x v b := by
  by_cases h : b = 0
  · subst b
    have h₀ : Route S 0 (x 0) x 0 :=
      ⟨hx.left,rfl,fun _ hn => hx.mem _ (hn.trans (Nat.zero_le _)),by simp⟩
    have o₀ : BestPath S (fee W id v) x 0 := by
      refine ⟨h₀.mem,h₀.inc,?_⟩
      intro y m hl hr hm hi
      have hm₀ : m = 0 := by
        by_contra! hne
        have hy : Route S (x 0) (x 0) y m := ⟨hl,hr,hm,hi⟩
        exact (hy.mono (Nat.zero_le m) (le_refl m) (Nat.pos_of_ne_zero hne)).ne (hl.trans hr.symm)
      simp [hm₀,pathCost]
    simpa using hx.toll_bend hs (Nat.zero_le _) h₀ o₀
  have hf := hs.subset (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc
    (le_refl 0) (hx.site hb).2.2))
  have hlt : 0 < x b := hx.left ▸ hx.mono (Nat.zero_le _) hb (Nat.pos_of_ne_zero h)
  obtain ⟨y,m,hl,hr,oy⟩ := finite_best_path (fee W id v)
    (hx.left ▸ hx.mem 0 (Nat.zero_le j)) (hx.mem _ hb) hlt hf
  have hy := oy.route hl hr
  have ho := ox.segment (Nat.zero_le b) hb y m (hl.trans hx.left.symm) hr oy.mem oy.inc
  exact (sub_nonneg.mpr ho).trans (hx.toll_bend hs hb hy oy)

end OracleCount.GridCone
