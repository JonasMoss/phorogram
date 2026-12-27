module
public import Penalised.FastFlankCode
import Mathlib.Tactic

/-! The selected-coordinate tally for one cell is bounded by the dyadic second-moment statistic. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankTally
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis MeasureTheory RefreshPilot RefreshPlan RefreshBlind SurvivalReject FlankRoute PressureGaussian FlankPlan RefreshNormal SurvivalDyadic SurvivalPilot FlankSite
open scoped Classical

variable {m n N L K J : ℕ} {G : Grid m} {T : System m n K} {M t : ℝ}
  (H : Scale G t M J) (s : ℕ) (z : Vec m)

def available (K : ℕ) (H : Scale G t M J) (s : ℕ) (z : Vec m) : Option (Fin J) → Finset ℕ
  | none => Finset.range (2*2^(K-J))
  | some l =>
    let R := row G s (2^(K-J)) J H.hm l
    (Finset.range R.N).filter fun j => z ∈ SurvivalGrid.retained G R.P R.x j

theorem capacity (K : ℕ) (l : Option (Fin J)) :
    ((available (K := K) H s z l).card:ℝ) =
    SurvivalCell.part (SurvivalDyadic.cell G s (2^(K-J)) J H.hm) l z := by
  cases l with
  | none => simp [available,SurvivalCell.part,SurvivalDyadic.cell]
  | some i =>
    let R := row G s (2^(K-J)) J H.hm i
    let E := SurvivalGrid.retained G R.P R.x
    change (((Finset.range R.N).filter (fun j => z ∈ E j)).card:ℝ) =
      SurvivalCount.number E R.N z
    unfold SurvivalCount.number
    rw [show (((Finset.range R.N).filter (fun j => z ∈ E j)).card:ℝ) =
        ∑ _j ∈ (Finset.range R.N).filter (fun j => z ∈ E j), (1:ℝ) by simp,Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : z ∈ E j <;> simp [h]

variable {H s z} {A : Layout G T L N t M} {x : Draw m}

theorem place (ht : Tests A H) (hJ : J ≤ K) {i : Fin m} (hi : x ∈ A.keep i) :
    FlankCode.index J (T.order i).2 ∈ available (K := K) H (FlankTree.base K (T.order i).1)
      (SurvivalDiscard.input T.R x) (FlankCode.level J (T.order i).2) := by
  unfold Layout.keep at hi
  rw [ht i] at hi
  generalize he : T.order i = e at *
  rcases e with ⟨c,_|⟨a,b⟩⟩
  · exact Finset.mem_range.mpr (by change 0 < 2*2^(K-J); positivity)
  by_cases h : height a < J
  · simp only [inspect,h,dite_true,mem_preimage] at hi
    simp only [FlankCode.index,FlankCode.level,h,ite_true,dite_true,available,Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr ?_,(site H A.mesh c a b h _).mp hi⟩
    change b.val < 2^(K-J)*steps J (height a)
    rw [FlankCode.sites hJ a h]
    exact b.isLt
  simpa only [FlankCode.index,FlankCode.level,h,ite_false,dite_false,available,Finset.mem_range]
    using FlankCode.bound a b h

theorem tally (ht : Tests A H) (hJ : J ≤ K) (c : Fin n) (S : Finset (Fin m))
    (hs : ∀ i ∈ S, (T.order i).1 = c ∧ x ∈ A.keep i) :
    (S.card:ℝ) ≤ SurvivalCell.total (SurvivalDyadic.cell G (FlankTree.base K c)
      (2^(K-J)) J H.hm) (SurvivalDiscard.input T.R x) := by
  let f := fun i => FlankCode.level J (T.order i).2
  have hsum : (S.card:ℝ) = ∑ l, ((S.filter (fun i => f i = l)).card:ℝ) := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
      (g := f) (fun i _ => Finset.mem_univ _) (fun _ => (1:ℝ))).symm
  rw [hsum,SurvivalCell.total]
  apply Finset.sum_le_sum
  intro l _
  rw [← capacity H _ _ K l]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun i => FlankCode.index J (T.order i).2)
  · intro i hi
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    have he := place ht hJ (hs i hi).2
    change FlankCode.level J (T.order i).2 = l at hl
    rw [(hs i hi).1,hl] at he
    exact he
  intro i hi j hj he
  obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hl'⟩ := Finset.mem_filter.mp hj
  exact T.order.injective (Prod.ext ((hs i hi).1.trans (hs j hj).1.symm)
    (FlankCode.recover (J := J) (hl.trans hl'.symm) he))

end OracleCount.Penalised.Extreme.Fast.FlankTally
