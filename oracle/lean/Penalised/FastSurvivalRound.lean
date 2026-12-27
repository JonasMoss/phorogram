module
public import Penalised.FastSurvivalWindow
import Mathlib.Tactic

/-! Tile a long span on a fine dyadic mesh by bins in [1,1+1/1024]. The terminal remainder may be a fraction of 1/1024. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalRound
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local SurvivalGrid SurvivalConfidence SurvivalWindow SurvivalFeasible PressureGrid
open scoped Classical

variable {m k : ℕ} {G : Grid m} {l r : ℝ}

def unit := (1:ℝ)+1/1024

theorem mesh (ha : aligned G (1/1024)) : aligned G 1 ∧ aligned G unit := by
  have h := aligned_add G (x := 0) ⟨0,by simp⟩ ha 1024
  norm_num at h
  exact ⟨h,by simpa [unit] using aligned_add G h ha 1⟩

theorem peel (ha : aligned G (1/1024)) (hl : SurvivalConfidence.vertex G l)
    (hr : SurvivalConfidence.vertex G r)
    (hs : (k:ℝ)+1 ≤ r-l) (ht : r-l ≤ ((k:ℝ)+1)*unit) :
    ∃ y, SurvivalConfidence.vertex G y ∧ y-l ∈ Icc 1 unit ∧
      (k:ℝ) ≤ r-y ∧ r-y ≤ k*unit := by
  obtain ⟨h₁,h₂⟩ := mesh ha
  have hu : 1 ≤ unit := by norm_num [unit]
  have h₀ := (SurvivalSafe.endpoints hl).1
  have hH := (SurvivalSafe.endpoints hr).2
  by_cases hx : r-k-l ≤ unit
  · have hy := aligned_sub G (align hr) h₁ (i := k) (by linarith)
    rw [mul_one] at hy
    refine ⟨r-k, vertex_of_aligned hy (by linarith),⟨by linarith,hx⟩,by linarith,?_⟩
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hy := aligned_add G (align hl) h₂ 1
  rw [Nat.cast_one,one_mul] at hy
  exact ⟨l+unit,vertex_of_aligned hy (by linarith),⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem tile (ha : aligned G (1/1024)) (hl : SurvivalConfidence.vertex G l)
    (hr : SurvivalConfidence.vertex G r) (hs : (k:ℝ) ≤ r-l) (ht : r-l ≤ (k:ℝ)*unit) :
    ∃ D, piece G l r D ∧ ∀ e ∈ D, e.2-e.1 ∈ Icc 1 unit := by
  induction k generalizing l with
  | zero =>
    have he : l = r := by push_cast at hs ht; linarith
    subst r
    refine ⟨∅,⟨⟨by simp,by simp,by simp,by simp⟩,by simp⟩,by simp⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hs ht
    obtain ⟨y,hy,hl',h₁,h₂⟩ := peel ha hl hr hs ht
    obtain ⟨D,hd,he⟩ := ih hy h₁ h₂
    have hly : l < y := by linarith [hl'.1]
    have hw : ∀ e ∈ {(l,y)} ∪ D, e.2-e.1 ∈ Icc 1 unit := by
      intro e h
      rcases Finset.mem_union.mp h with h|h
      · obtain rfl := Finset.mem_singleton.mp h
        exact hl'
      exact he e h
    refine ⟨_,⟨(Patch.singleton hly hl hy).append hd.1 hly.le
      (by linarith [Nat.cast_nonneg (α := ℝ) k]),?_⟩,hw⟩
    intro e h
    have hh := hw e h
    unfold unit at hh
    constructor <;> linarith [hh.1,hh.2]

theorem competitor (ha : aligned G (1/1024)) (hl : SurvivalConfidence.vertex G l)
    (hr : SurvivalConfidence.vertex G r) (hs : 1024 ≤ r-l) :
    ∃ D, piece G l r D ∧ ∀ e ∈ D, e.2-e.1 ∈ Icc 1 unit := by
  have hm : 1024 ≤ ⌊r-l⌋₊ := Nat.le_floor (by norm_num; exact hs)
  have hn : (1024:ℝ) ≤ ⌊r-l⌋₊ := by exact_mod_cast hm
  exact tile ha hl hr (Nat.floor_le (by linarith : 0 ≤ r-l))
    (by unfold unit; linarith [Nat.lt_floor_add_one (r-l)])

end OracleCount.Penalised.Extreme.Fast.SurvivalRound
