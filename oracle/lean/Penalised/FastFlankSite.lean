module
public import Penalised.FastFlankChecks
public import Penalised.FastSurvivalSaving
import Mathlib.Tactic

/-! Instantiate each pruning test at the actual parent and identify its index in the dyadic second-moment bound. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankSite
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis MeasureTheory RefreshPilot RefreshPlan RefreshBlind SurvivalReject FlankRoute PressureGaussian FlankPlan RefreshNormal SurvivalDyadic SurvivalPilot
open scoped Classical

variable {m n N L K J : ℕ} {G : Grid m} {T : System m n K} {M t : ℝ}

structure Scale (G : Grid m) (t M : ℝ) (J : ℕ) : Prop where
  hm : 0 ≤ M
  ht : 0 < t
  small : SurvivalDyadic.radius G J ≤ 1/8
  curvature : √6/2 * SurvivalDyadic.radius G J ^ 2 ≤ t*(M*√(SurvivalDyadic.radius G J))
  chord : t*(M*√(3/2)) ≤ 1/8

variable (H : Scale G t M J) (hm : m = n*2^K)

def height (a : Fin K) := K-a.val

def rule (c : Fin n) (a : Fin K) (b : Fin (2^a.val)) (h : height a < J)
    (hm : m = n*2^K) (H : Scale G t M J) : Rule G t M where
  x := (FlankTree.start c a b:ℝ)*G.step
  h := SurvivalDyadic.width G (height a)
  n := steps J (height a)
  a := SurvivalDyadic.radius G J
  start := ⟨_,rfl⟩
  mesh := ⟨_,rfl⟩
  radius := ⟨_,rfl⟩
  pos := width_pos G _
  steps := steps_pos J _
  scale := H.hm
  span := (exact_radius G J ⟨_,h⟩).le
  small := H.small
  endpt := by
    have he := FlankTree.inside c a b hm
    rw [FlankTree.two] at he
    rw [SurvivalDyadic.width,← add_mul,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) G.pos.le
  noise := H.ht
  curvature := H.curvature
  chord := H.chord

def inspect (hm : m = n*2^K) (H : Scale G t M J) (u : Label n K) : Option (Rule G t M) :=
  match u.2 with
  | none => none
  | some ⟨a,b⟩ => if h : height a < J then some (rule u.1 a b h hm H) else none

theorem matched (u : Label n K) {D : Rule G t M} (he : inspect hm H u = some D) :
    ∃ c a b, u = (c,some ⟨a,b⟩) ∧ FlankTest.At D c a b := by
  rcases u with ⟨c,_|⟨a,b⟩⟩
  · simp [inspect] at he
  by_cases h : height a < J
  · simp [inspect,h] at he
    subst D
    exact ⟨c,a,b,rfl,rfl,rfl⟩
  simp [inspect,h] at he

def pack (hm : m = n*2^K) (H : Scale G t M J) (hb : n = L*N) (hn : 0 < N)
    (T : System m n K) (S : Fin L → Vec m → Finset (Fin N))
    (hs : ∀ k i, MeasurableSet {z | i ∈ S k z}) : Layout G T L N t M :=
  ⟨hm,hb,hn,S,hs,fun i => inspect hm H (T.order i),fun i _ => matched H hm (T.order i)⟩

def Tests (A : Layout G T L N t M) (H : Scale G t M J) : Prop :=
  ∀ i, A.test i = inspect A.mesh H (T.order i)

theorem site (c : Fin n) (a : Fin K) (b : Fin (2^a.val)) (h : height a < J) (z : Vec m) :
    z ∈ (rule c a b h hm H).keep ↔
    z ∈ SurvivalGrid.retained G (row G (FlankTree.base K c) (2^(K-J)) J H.hm ⟨height a,h⟩).P
      ((FlankTree.base K c:ℝ)*G.step) b.val := by
  have he : (FlankTree.start c a b:ℝ)*G.step =
      (FlankTree.base K c:ℝ)*G.step + b.val*SurvivalDyadic.width G (height a) := by
    unfold FlankTree.start FlankTree.width SurvivalDyadic.width height
    push_cast
    ring
  unfold Rule.keep SurvivalGrid.retained
  simp only [rule,he]
  rfl

end OracleCount.Penalised.Extreme.Fast.FlankSite
