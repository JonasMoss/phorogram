module
public import Penalised.FastRigidityLabels
public import Penalised.FastPhasePrediction
import Mathlib.Tactic

/-! Constrained height scores have an attained maximum for every nonempty phase class. A winner in the class realizes its full value. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityClass
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalMenu RigidityLabels RigidityHeight LongResponse.Phase
open scoped Classical

variable {m : ℕ} {G : Grid m} {D : Bins} {Y : ℝ → ℝ} {a : Heights} {x y b w : ℝ}

def clipped (Y : ℝ → ℝ) : Heights :=
  fun e => max (midpoint e-1/4) (min (midpoint e+1/4) (fitted Y e))

theorem allowable (Y : ℝ → ℝ) (D : Bins) : close D (clipped Y) := by
  intro e _
  have hl : midpoint e-1/4 ≤ clipped Y e := le_max_left ..
  have hr : clipped Y e ≤ midpoint e+1/4 :=
    max_le (by linarith) (min_le_left ..)
  exact abs_le.mpr (by constructor <;> linarith)

theorem projection {u v h : ℝ} (hc : |h-u| ≤ 1/4) :
    (v - max (u-1/4) (min (u+1/4) v))^2 ≤ (v-h)^2 := by
  rw [abs_le] at hc
  rcases le_total v (u-1/4) with hv|hv
  · rw [max_eq_left ((min_le_right ..).trans hv)]
    nlinarith
  rcases le_total (u+1/4) v with hv'|hv'
  · rw [min_eq_left hv',max_eq_right (by linarith)]
    nlinarith
  rw [min_eq_right hv',max_eq_right hv,sub_self]
  simpa using sq_nonneg (v-h)

theorem optimize (hd : legal G D) (hc : close D a) (Y : ℝ → ℝ) :
    RigidityHeight.score Y D a ≤ RigidityHeight.score Y D (clipped Y) := by
  apply Finset.sum_le_sum
  intro e he
  have hr : (fitted Y e-clipped Y e)^2 ≤ (fitted Y e-a e)^2 := projection (hc _ he)
  have hs := sub_pos.mpr (hd.1.proper _ he).2.1
  have h : fitted Y e*(e.2-e.1) = Y e.2-Y e.1 := div_mul_cancel₀ _ hs.ne'
  rw [← h]
  linarith only [mul_le_mul_of_nonneg_right hr hs.le]

def menu (G : Grid m) (x y b w : ℝ) :=
  G.menu.filter fun D => narrow D ∧ Fits D x y b w

structure Candidate (G : Grid m) (x y b w : ℝ) where
  bins : Bins
  heights : Heights
  member : bins ∈ menu G x y b w
  allowed : close bins heights

def objective (Y : ℝ → ℝ) (c : Candidate G x y b w) := RigidityHeight.score Y c.bins c.heights

def value (hs : (menu G x y b w).Nonempty) (Y : ℝ → ℝ) :=
  (menu G x y b w).sup' hs (fun D => RigidityHeight.score Y D (clipped Y))

theorem attained (hf : Full G) (hs : (menu G x y b w).Nonempty) (Y : ℝ → ℝ) :
    Best (objective (G := G) (x := x) (y := y) (b := b) (w := w) Y) (value hs Y) := by
  obtain ⟨D,hd,hmax⟩ := Finset.exists_mem_eq_sup' hs (fun D => RigidityHeight.score Y D (clipped Y))
  refine ⟨?_,⟨⟨D,clipped Y,hd,allowable Y D⟩,hmax.symm⟩⟩
  intro c
  exact (optimize ((hf _).mp (Finset.mem_filter.mp c.member).1) c.allowed Y).trans
    (Finset.le_sup' (fun D => RigidityHeight.score Y D (clipped Y)) c.member)

theorem continuous_value (hs : (menu G x y b w).Nonempty) : Continuous (value hs) := by
  unfold value
  apply Continuous.finset_sup'_apply hs (f := fun D Y => RigidityHeight.score Y D (clipped Y))
  intro D _
  unfold RigidityHeight.score clipped fitted
  fun_prop

theorem realizes (hf : Full G) (z : Vec m) (hn : narrow (select G z))
    (hc : close (select G z) (fitted (path G z))) (hs : Fits (select G z) x y b w) :
    Best (objective (G := G) (x := x) (y := y) (b := b) (w := w) (path G z))
      (PressureGrid.gain G z (select G z)) := by
  refine ⟨fun c => ?_,⟨⟨_,_,Finset.mem_filter.mpr ⟨(winner G).mem z,hn,hs⟩,hc⟩,?_⟩⟩
  · have hm := (Finset.mem_filter.mp c.member).1
    exact (RigidityHeight.below ((hf _).mp hm) z c.heights).trans ((winner G).best z _ hm)
  exact equality ((hf _).mp ((winner G).mem z)) z


theorem agrees (hf : Full G) (z : Vec m) (hn : narrow (select G z))
    (hc : close (select G z) (fitted (path G z))) (hs : Fits (select G z) x y b w) :
    ∃ h : (menu G x y b w).Nonempty,
      value h (path G z) = PressureGrid.gain G z (select G z) := by
  have hm : (menu G x y b w).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨(winner G).mem z,hn,hs⟩⟩
  obtain ⟨h₁,c,hc₁⟩ := attained hf hm (path G z)
  obtain ⟨h₂,d,hd₂⟩ := realizes hf z hn hc hs
  exact ⟨hm,le_antisymm (hc₁ ▸ h₂ c) (hd₂ ▸ h₁ d)⟩

end OracleCount.Penalised.Extreme.Fast.RigidityClass
