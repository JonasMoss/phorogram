module
public import Penalised.FastFlankSupport
import Mathlib.Tactic

/-! One rotation gives the required column supports on every block of consecutive whole cells. See oracle/notes/response-tubes.md, Dyadic rotation. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankBlock
open Real Set RefreshFrame RefreshSupport PressureGrid FlankWave FlankTree FlankBasis
open scoped Classical

variable {n m K N : ℕ} {G : Grid m} (T : System m n K) (s : ℕ)

def group (N : ℕ) := {i : Fin m | s ≤ (T.order i).1.val ∧ (T.order i).1.val < s+N}
def fine (N : ℕ) := {i : Fin m | i ∈ group T s N ∧ (T.order i).2 ≠ none}
def coarse (N : ℕ) := {i : Fin m | i ∈ group T s N ∧ (T.order i).2 = none}

def slot (hn : 0 < N) (i : Fin m) : Fin N :=
  ⟨min ((T.order i).1.val-s) (N-1),by omega⟩

theorem position (hn : 0 < N) {i : Fin m} (hi : i ∈ group T s N) :
    s+(slot T s hn i).val = (T.order i).1.val := by
  obtain ⟨hl,hr⟩ := hi
  simp only [slot]
  omega

def point (G : Grid m) (K s : ℕ) := s*CombMesh.step (2^K) G.step

theorem edges (G : Grid m) (K : ℕ) {c : Fin n} :
    (FlankTree.base K c:ℝ)*G.step = point G K c.val ∧
    (↑(FlankTree.base K c+2^K):ℝ)*G.step = point G K (c.val+1) := by
  unfold FlankTree.base point CombMesh.step
  push_cast
  constructor <;> ring

theorem mono (G : Grid m) (K : ℕ) : Monotone (point G K) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (CombMesh.pos (by positivity) G.pos).le

theorem support (G : Grid m) : FlankRefresh.Supported G T.R (group T s N)
    (point G K s) (point G K (s+N)) := by
  intro i hi j hj
  by_contra he
  have hv := FlankSupport.bounds (FlankSupport.cell T i) G.pos he
  rw [(edges G K).1,(edges G K).2] at hv
  exact hj ⟨(mono G K hi.1).trans_lt hv.1,hv.2.trans (mono G K hi.2)⟩

theorem supported (G : Grid m) (hm : m = n*2^K) (hn : 0 < N) :
    CombRefresh.Supported T.R (fine T s N) (slot T s hn) G (2^K)
      (point G K s) (point G K (s+N)) (CombMesh.step (2^K) G.step) := by
  constructor
  · intro i hi
    refine ⟨FlankSupport.bridge (FlankSupport.cell T i) (FlankSupport.zero T i hm hi.2),?_⟩
    intro j hj
    exact of_not_not fun he => hj (support T s G i hi.1 j he)
  intro i hi u hu
  have hv := FlankSupport.visible (FlankSupport.cell T i) (FlankSupport.zero T i hm hi.2) hu
  rw [(edges G K).1,(edges G K).2] at hv
  refine ⟨⟨(mono G K hi.1.1).trans hv.1.le,hv.2.le.trans (mono G K hi.1.2)⟩,?_⟩
  rw [← position T s hn hi.1] at hv
  simpa only [point,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using Ioo_subset_Icc_self hv

theorem coarse_count (N : ℕ) (S : Finset (Fin m)) (hs : ∀ i ∈ S, i ∈ coarse T s N) :
    S.card ≤ N := by
  refine (Finset.card_le_card_of_injOn (fun i => (T.order i).1.val) (t := Finset.Ico s (s+N))
    ?_ ?_).trans (by simp)
  · exact fun i hi => Finset.mem_Ico.mpr (hs i hi).1
  intro i hi j hj he
  exact T.order.injective (Prod.ext (Fin.ext he) ((hs i hi).2.trans (hs j hj).2.symm))

end OracleCount.Penalised.Extreme.Fast.FlankBlock
