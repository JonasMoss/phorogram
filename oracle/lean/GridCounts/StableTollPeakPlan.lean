module
public import GridCounts.StableTollPeakTest
import Mathlib.Tactic

/-! # Read the endpoint on a smaller grid

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
All adjusted savings can only decrease and the winning score stays fixed.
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
variable {L z c : ℝ} {T : Set ℝ} {V : ℝ → ℝ}

theorem tollPeakTest.restrict (ht : T ⊆ S) (hs : (S ∩ Icc 0 L).Finite)
    (hx : Route T 0 L x j) (hv : ∀ z ∈ T ∩ Icc 0 L, V z = W z + c)
    (hy : Route T 0 e y m) (oy : BestPath S (fee W id v) y m)
    (h : tollPeakTest v C S W z e x j) : tollPeakTest v C T V z e x j := by
  obtain ⟨i,b,hi,rfl,hp⟩ := h
  have hf (k : ℕ) (hk : k ≤ j) := hs.subset (Set.inter_subset_inter_right _
    (Set.Icc_subset_Icc (le_refl 0) (hx.site hk).2.2))
  have hf' (k : ℕ) (hk : k ≤ j) := (hf k hk).subset (Set.inter_subset_inter_left _ ht)
  have hc {k n : ℕ} {w : ℕ → ℝ} (hk : k ≤ j) (hw : Route T 0 (x k) w n) :
      pathCost (fee V id v) w 0 n = pathCost (fee W id v) w 0 n := by
    have hu := Set.inter_subset_inter_right T (Set.Icc_subset_Icc (le_refl 0) (hx.site hk).2.2)
    apply hw.cost_eq
    intro a ha d hd _
    simp only [fee,energy,hv _ (hu ha),hv _ (hu hd),add_sub_add_right_eq_sub]
  have he (k : ℕ) (hk : k ≤ j) :
      pathCost (fee V id v) x 0 k = pathCost (fee W id v) x 0 k :=
    hc hk ⟨hx.left,rfl,fun n hn => hx.mem n (hn.trans hk),fun n hn => hx.inc n (hn.trans_le hk)⟩
  have hle (k : ℕ) (_ : i ≤ k) (hk : k ≤ j) :
      tollGain T 0 x (fee V id v) k ≤ tollGain S 0 x (fee W id v) k := by
    unfold tollGain
    rw [he _ hk]
    apply sub_le_sub_left
    have hl : (0:ℝ) ∈ T := hx.left ▸ hx.mem 0 (Nat.zero_le _)
    have hr := hx.mem _ hk
    have hk' := (hx.site hk).2.1
    obtain ⟨w,n,hw,_,hw'⟩ := mem_routeCosts.mp
      (segment_min (hf' _ hk) hl hr hk' (fee V id v)).1
    apply (segment_min (hf _ hk) (ht hl) (ht hr) hk' (fee W id v)).2
    exact mem_routeCosts.mpr ⟨w,n,⟨hw.left,hw.right,fun n hn => ht (hw.mem n hn),hw.inc⟩,
      trivial,by rwa [← hc hk hw]⟩
  refine ⟨i,b,hi,rfl,hp.restrict hle (le_antisymm (hle _ hp.1 hp.2.1) ?_)⟩
  have hy' : Route S 0 (x b) y m := oy.route hy.left hy.right
  unfold tollGain
  rw [he b hp.2.1,← hy'.optimum_cost (hf _ hp.2.1) oy,← hc hp.2.1 hy]
  exact sub_le_sub_left ((hy.minimum (P:=fun _ _ => True) trivial (hf' _ hp.2.1)
    (fee V id v)).2 (mem_routeCosts.mpr ⟨y,m,hy,trivial,rfl⟩)) _

/-- Pick the last maximizer after charging C/8 per reference edge. -/
def tollPeakPlan (v C : ℝ) : RevealPlan v where
  test := tollPeakTest v C
  measurable := fun hs hx => hx.measurableSet_tollPeakTest hs _ _ _ _
  congr := fun he => ⟨tollPeakTest.congr he,tollPeakTest.congr fun i hi => (he i hi).symm⟩
  unique := by
    intro T L z e f W x j hx he hf
    obtain ⟨i,a,hi,rfl,ha⟩ := he
    obtain ⟨k,b,hk,rfl,hb⟩ := hf
    have hik := hx.mono.injOn (ha.1.trans ha.2.1) (hb.1.trans hb.2.1) (hi.trans hk.symm)
    subst k
    exact congrArg x (ha.eq hb)
  restrict := tollPeakTest.restrict

end OracleCount.GridCone
