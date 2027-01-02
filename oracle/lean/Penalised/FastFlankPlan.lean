module
public import Penalised.FastFlankRoute
public import Penalised.FastSurvivalMargin
import Mathlib.Tactic

/-! Construct the predictable plan from consecutive equal blocks, measurable pilot selections and optional tests matched to the Haar nodes. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankPlan
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis MeasureTheory RefreshPilot RefreshPlan RefreshBlind SurvivalReject FlankRoute PressureGaussian
open scoped Classical

variable {m n K N L : ℕ} {G : Grid m} {t M : ℝ} {T : System m n K}

structure Layout (G : Grid m) (T : System m n K) (L N : ℕ) (t M : ℝ) where
  mesh : m = n*2^K
  blocks : n = L*N
  size : 0 < N
  cells : Fin L → Vec m → Finset (Fin N)
  measurable : ∀ k i, MeasurableSet {z | i ∈ cells k z}
  test : Fin m → Option (Rule G t M)
  matched : ∀ i D, test i = some D →
    ∃ c a b, T.order i = (c,some ⟨a,b⟩) ∧ FlankTest.At D c a b

variable (A : Layout G T L N t M)

def Layout.owner (i : Fin m) : Fin L :=
  ⟨(T.order i).1.val/N,(Nat.div_lt_iff_lt_mul A.size).mpr (A.blocks ▸ (T.order i).1.isLt)⟩

theorem Layout.member (k : Fin L) (i : Fin m) :
    A.owner i = k ↔ i ∈ FlankBlock.group T (k.val*N) N := by
  rw [Fin.ext_iff]
  change (T.order i).1.val/N = k.val ↔
    k.val*N ≤ (T.order i).1.val ∧ (T.order i).1.val < k.val*N+N
  constructor
  · intro h
    rw [← h,← Nat.succ_mul]
    exact ⟨Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul A.size).mp (Nat.lt_succ_self _)⟩
  exact fun h => Nat.div_eq_of_lt_le h.1 (by rw [Nat.succ_mul]; exact h.2)

def Layout.keep (i : Fin m) : Set (Draw m) :=
  match A.test i with
  | none => univ
  | some D => SurvivalDiscard.input T.R ⁻¹' D.keep

def Layout.outside (k : Fin L) :=
  CombRefresh.policy T.R (FlankBlock.fine T (k.val*N) N) (FlankBlock.slot T (k.val*N) A.size)
    (A.cells k) (A.measurable k)

def Layout.route : Routing m (Fin L) where
  owner := A.owner
  coarse := {i | (T.order i).2 = none}
  keep := A.keep
  meas i := by
    unfold Layout.keep
    split
    · exact MeasurableSet.univ
    next D _ => exact (frame (original m) T.R).meas D.meas
  later i j hij := by
    unfold Layout.keep
    split
    · exact fun _ _ _ => Iff.rfl
    next D h =>
      obtain ⟨_,_,_,hi,hd⟩ := A.matched i D h
      exact FlankTest.predictable T A.mesh hi hij hd
  original i x y hxy := by
    unfold Layout.keep
    split
    · exact Iff.rfl
    next D h =>
      obtain ⟨_,_,_,hi,hd⟩ := A.matched i D h
      exact SurvivalDiscard.blind D T.R (FlankTest.localTo T A.mesh hi hd) x y hxy
  outside := A.outside
  detail i k := by rw [A.member]; rfl

def Layout.plan := FlankRoute.plan A.route

theorem Layout.large (k : Fin L) (a : Fin 3) :
    FlankRefresh.Supported G T.R (A.plan.pilot (.inl (k,a))).allowed
      (FlankBlock.point G K (k.val*N)) (FlankBlock.point G K (k.val*N+N)) := by
  intro i hi
  apply FlankBlock.support T _ G i
  fin_cases a
  · exact (A.member k i).mp hi.1
  · exact hi.1
  exact hi.1

theorem Layout.rejected {i : Fin m} {D : Rule G t M} (h : A.test i = some D)
    (hi : SurvivalDiscard.localTo D T.R i) :
    A.plan.pilot (.inr i) = SurvivalDiscard.pilot D T.R hi := by
  change FlankRoute.reject A.route i = _
  have he : A.route.keep i = SurvivalDiscard.input T.R ⁻¹' D.keep := by
    change A.keep i = _
    simp [Layout.keep,h]
  unfold FlankRoute.reject SurvivalDiscard.pilot
  congr 1
  funext x
  rw [he]
  rfl

end OracleCount.Penalised.Extreme.Fast.FlankPlan
