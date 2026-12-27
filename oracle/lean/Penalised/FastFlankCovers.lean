module
public import Penalised.FastFlankTally
import Mathlib.Tactic

/-! Both retained groups are bounded by their cell tallies. The selected group pays only for pilot-selected cells. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankCovers
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis MeasureTheory RefreshPilot RefreshPlan RefreshBlind SurvivalReject FlankRoute PressureGaussian FlankPlan RefreshNormal SurvivalDyadic SurvivalPilot FlankSite FlankChecks
open scoped Classical

variable {m n N L K J : ℕ} {G : Grid m} {T : System m n K} {M t : ℝ}
  {H : Scale G t M J} {A : Layout G T L N t M} {k : Fin L}

def origin (K : ℕ) (k : Fin L) (i : Fin N) := (k.val*N+i.val)*2^K
def chosen (A : Layout G T L N t M) (k : Fin L) (x : Draw m) :=
  A.cells k (CombRefresh.sample T.R (FlankBlock.fine T (k.val*N) N) x)

theorem retained (ht : Tests A H) (hJ : J ≤ K) (a : Fin 3) (S : Draw m → Finset (Fin N))
    (ha : ∀ x i, tag A.route x i = .inl (k,a) →
      A.owner i = k ∧ x ∈ A.keep i ∧ FlankBlock.slot T (k.val*N) A.size i ∈ S x) :
    Covers G (frame (original m) T.R) H.hm A.plan (.inl (k,a)) (origin K k) S (2^(K-J)) J := by
  intro x
  let I := assigned A.plan (.inl (k,a)) x
  let f := FlankBlock.slot T (k.val*N) A.size
  have hm (i) (hi : i ∈ I) := ha x i (by simpa [I,assigned,show A.plan.tag = tag A.route from rfl] using hi)
  have he : RefreshRetention.number A.plan (.inl (k,a)) x =
      ∑ c ∈ S x, ((I.filter (fun i => f i = c)).card:ℝ) := by
    simpa [RefreshRetention.number,I] using (Finset.sum_fiberwise_of_maps_to (s := I) (t := S x)
      (g := f) (fun i hi => (hm i hi).2.2) (fun _ => (1:ℝ))).symm
  rw [he]
  apply Finset.sum_le_sum
  intro c _
  let d : Fin n := ⟨k.val*N+c.val,lt_of_lt_of_le (Nat.add_lt_add_left c.isLt _) (endpt A k)⟩
  refine FlankTally.tally ht hJ d _ ?_
  intro i hi
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  refine ⟨Fin.ext ?_,(hm i hi).2.1⟩
  change (T.order i).1.val = k.val*N+c.val
  rw [← hc]
  exact (FlankBlock.position T _ A.size ((A.member k i).mp (hm i hi).1)).symm

theorem selected (ht : Tests A H) (hJ : J ≤ K) (k : Fin L) :
    Covers G (frame (original m) T.R) H.hm A.plan (.inl (k,1)) (origin K k)
      (chosen A k) (2^(K-J)) J := by
  refine retained ht hJ _ _ ?_
  intro x i he
  unfold tag at he
  split_ifs at he <;> simp at he
  rename_i h₁ h₂ h₃
  have ho : A.owner i = k := he
  subst k
  have hn : i ∈ FlankBlock.fine T ((A.owner i).val*N) N :=
    ⟨(A.member _ i).mp rfl,h₁⟩
  exact ⟨rfl,h₂,of_not_not fun h => h₃ ⟨hn,h⟩⟩

theorem remaining (ht : Tests A H) (hJ : J ≤ K) (k : Fin L) :
    Covers G (frame (original m) T.R) H.hm A.plan (.inl (k,2)) (origin K k)
      (fun _ => (Finset.univ : Finset (Fin N))) (2^(K-J)) J := by
  refine retained ht hJ _ _ ?_
  intro x i he
  unfold tag at he
  split_ifs at he <;> simp at he
  exact ⟨he,by assumption,Finset.mem_univ _⟩

theorem coarse (A : Layout G T L N t M) (k : Fin L) :
    RefreshRetention.expected A.plan (.inl (k,0)) ≤ N := by
  apply RefreshRetention.uniform
  intro x
  refine Nat.cast_le.mpr (FlankBlock.coarse_count T (k.val*N) N
    (assigned A.plan (.inl (k,0)) x) ?_)
  intro i hi
  have h := A.plan.covers (.inl (k,0)) i x (by simpa [assigned] using hi)
  exact ⟨(A.member _ i).mp h.1,h.2⟩

end OracleCount.Penalised.Extreme.Fast.FlankCovers
