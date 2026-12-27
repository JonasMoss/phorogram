module
public import Penalised.FastSurvivalMenu
import Mathlib.Tactic

/-! A uniform length margin implies feasibility of every test move on the full menu. The deterministic implication uses no probability or tie assumptions. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SurvivalFeasible
open Real MeasureTheory Set Filter Topology ProbabilityTheory OracleCount.Penalised.Local PressureGrid PressureGaussian SurvivalSafe SurvivalMenu SurvivalGrid SurvivalConfidence RefreshCut
open scoped Classical

variable {m n : ℕ} {G : Grid m} {z : Vec m} {x a h l c r y t M : ℝ}

/-- A fixed margin suffices here. Local rigidity needs a much sharper bound. -/
def regular (D : Bins) := ∀ e ∈ D, e.2-e.1 ∈ Icc (3/4:ℝ) (3/2)

theorem move (hg : Full G) (hd : regular (select G z))
    (hl : (l,c) ∈ select G z) (hr : (c,r) ∈ select G z)
    (hy : aligned G y) (hm : |y-c| ≤ 1/4) : Move G z l c r y := by
  have h₁ : c-l ∈ Icc (3/4:ℝ) (3/2) := hd _ hl
  have h₂ : r-c ∈ Icc (3/4:ℝ) (3/2) := hd _ hr
  have h₃ : r ≤ m*G.step := (((hg _).mp ((winner G).mem z)).1.proper _ hr).2.2
  rw [abs_le] at hm
  apply hg.move hl hr (vertex_of_aligned hy (by linarith [h₂.1]))
  all_goals constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem align (hv : SurvivalConfidence.vertex G c) : aligned G c := by
  obtain ⟨i,rfl⟩ := hv
  exact ⟨i.val,rfl⟩

theorem candidate (hg : Full G) (hd : regular (select G (t • z)))
    (hl : (l,c) ∈ select G (t • z)) (hr : (c,r) ∈ select G (t • z))
    (hx : aligned G x) (hh : aligned G h) (ha : aligned G a)
    (he : |x-c| ≤ h) (hp : 0 < h) (hn : 0 < n) (hb : n*h ≤ a) (hu : a ≤ 1/8) :
    Candidate G z x a h l c r (3/2) t n := by
  have h₁ : c-l ∈ Icc (3/4:ℝ) (3/2) := hd _ hl
  have h₂ : r-c ∈ Icc (3/4:ℝ) (3/2) := hd _ hr
  have hv := ((hg _).mp ((winner G).mem (t • z))).1
  have h₃ : r ≤ m*G.step := (hv.proper _ hr).2.2
  have h₄ : 0 ≤ l := (hv.proper _ hl).1
  have hh' : h ≤ a := (le_mul_of_one_le_left hp.le (by exact_mod_cast hn)).trans hb
  have hA := align (hv.knots _ hl).2
  have he' := abs_le.mp he
  have hc : a ≤ c := by linarith [h₁.1]
  refine ⟨(hv.knots _ hl).1,(hv.knots _ hl).2,(hv.knots _ hr).2,
    vertex_of_aligned hx (by linarith [h₂.1]),ha,he,
    by linarith [h₁.1],by linarith [h₂.1],h₁.2,h₂.2,?_,?_,?_⟩
  · apply move hg hd hl hr
    · simpa using aligned_sub G hA ha (i := 1) (by simpa)
    rw [abs_le]; constructor <;> linarith
  · apply move hg hd hl hr
    · simpa using aligned_add G hA ha 1
    rw [abs_le]; constructor <;> linarith
  intro j hj
  have hj' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hp.le).trans hb
  have hj0 : 0 ≤ j*h := by positivity
  refine ⟨move hg hd hl hr (aligned_sub G hx hh (by linarith [h₁.1])) ?_,
    move hg hd hl hr (aligned_add G hx hh j) ?_⟩
  all_goals rw [abs_le]; constructor <;> linarith

theorem keep (hg : Full G) (hd : regular (select G (t • z)))
    (hl : (l,c) ∈ select G (t • z)) (hr : (c,r) ∈ select G (t • z))
    (hx : aligned G x) (hh : aligned G h) (ha : aligned G a)
    (he : |x-c| ≤ h) (hp : 0 < h) (hn : 0 < n) (hb : n*h ≤ a) (hu : a ≤ 1/8)
    (ht : 0 < t) (hm : 0 ≤ M) (hs : √6/2*a^2 ≤ t*(M*√a)) (hw : t*(M*√(3/2)) ≤ 1/8)
    (hz : z ∉ failure G M) :
    inside G (SurvivalPrune.barrier hp hn hm hb) x ∧ z ∈ pass G (SurvivalPrune.barrier hp hn hm hb) x :=
  safe hp hn hm hb ht (by linarith) hs hw hz (candidate hg hd hl hr hx hh ha he hp hn hb hu)

end OracleCount.Penalised.Extreme.Fast.SurvivalFeasible
