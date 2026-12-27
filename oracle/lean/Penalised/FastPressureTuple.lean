module
public import Penalised.FastPressureSlope
public import Penalised.FastBridgeScore
import Mathlib.Tactic

/-! Minimum over a compact collection of expected cubic, count, linear-noise and squared-noise statistics per unit length. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureTuple
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope LongResponse
open scoped Classical

abbrev Stats := ℝ × ℝ × ℝ × ℝ
def B (s : Stats) := s.1
def N (s : Stats) := s.2.1
def X (s : Stats) := s.2.2.1
def Q (s : Stats) := s.2.2.2
def obj (s : Stats) (t : ℝ) := B s + N s - t*X s - t^2*Q s
def slope (s : Stats) (t : ℝ) := -X s - 2*t*Q s

structure Pool where
  T : Set Stats
  compact : IsCompact T
  unit : ∃ s ∈ T, B s + N s = 3/2
  base : ∀ s ∈ T, 3/2 ≤ B s + N s
  K : ℝ
  one : 1 ≤ K
  bound : ∀ s ∈ T, |B s| ≤ K ∧ |X s| ≤ K ∧ 0 ≤ Q s ∧ Q s ≤ K

variable (R : Pool) {s : Stats} {p t u : ℝ}

theorem exists_min (t : ℝ) : ∃ s ∈ R.T, IsMinOn (fun q => obj q t) R.T s := by
  obtain ⟨s,hs,_⟩ := R.unit
  apply R.compact.exists_isMinOn ⟨s,hs⟩
  unfold obj B N X Q
  fun_prop

def opt (t : ℝ) := (exists_min R t).choose
def F (t : ℝ) := obj (opt R t) t
def j (p : ℝ) := slope (opt R (pos (max 1 p))) (pos (max 1 p))

theorem mem (t : ℝ) : opt R t ∈ R.T := (exists_min R t).choose_spec.1
theorem lower (hs : s ∈ R.T) (t : ℝ) : F R t ≤ obj s t :=
  (exists_min R t).choose_spec.2 hs

theorem origin : F R 0 = 3/2 := by
  obtain ⟨s,hs,h⟩ := R.unit
  apply le_antisymm
  · exact (lower R hs 0).trans_eq (by simp [obj,h])
  simpa [F,obj] using R.base _ (mem R 0)

theorem approx (hs : s ∈ R.T) {e : ℝ} (he : obj s t ≤ F R t + e) (u : ℝ) :
    F R u ≤ F R t + (u-t) * slope s t + e := by
  have hi := lower R hs u
  unfold obj slope at *
  linarith only [hi,he,mul_nonneg (sq_nonneg (u-t)) (R.bound s hs).2.2.1]

theorem tangent (t u : ℝ) : F R u ≤ F R t + (u-t) * slope (opt R t) t := by
  simpa using approx R (mem R t) (t := t) (e := 0) (by simp [F]) u

theorem cont : Continuous (F R) := by
  have hc : ConcaveOn ℝ univ (F R) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    let z := a*x+b*y
    have h := add_le_add (mul_le_mul_of_nonneg_left (tangent R z x) ha)
      (mul_le_mul_of_nonneg_left (tangent R z y) hb)
    refine h.trans ?_
    change _ ≤ F R z
    linear_combination (F R z - z*slope (opt R z) z)*hab
  simpa using hc.continuousOn_interior

theorem support (hp : 1 ≤ p) : NearSupport (F R) (pos p) (j R p) 0 := by
  intro u _
  simpa [j,max_eq_right hp] using tangent R (pos p) u

theorem mono : Monotone (j R) := by
  intro p q hpq
  have h' : max 1 p ≤ max 1 q := max_le_max le_rfl hpq
  rcases h'.eq_or_lt with he|hlt
  · simp [j,he]
  have h₁ : 0 < max 1 p := by positivity
  have h₂ : pos (max 1 q) < pos (max 1 p) :=
    one_div_lt_one_div_of_lt (by positivity) (sqrt_lt_sqrt h₁.le hlt)
  unfold j
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h₂)
  linarith only [tangent R (pos (max 1 p)) (pos (max 1 q)),
    tangent R (pos (max 1 q)) (pos (max 1 p))]

theorem slope_bound (hs : s ∈ R.T) (ht : 0 ≤ t) (hu : t ≤ 1) : |slope s t| ≤ 3*R.K := by
  obtain ⟨_,hx,hq,hk⟩ := R.bound s hs
  have h := mul_le_of_le_one_left hq hu
  unfold slope
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hx,mul_nonneg ht hq])

theorem shape (h : Tendsto (fun p => √p * (j R (p+1) - j R p)) atTop (𝓝 0)) :
    Shape (F R) (j R) := by
  refine ⟨cont R,origin R,mono R,⟨3*R.K,by linarith [R.one],?_⟩,?_,h⟩
  · intro p hp
    unfold j
    apply slope_bound R (mem R _) (by unfold pos; positivity)
    rw [max_eq_right hp,pos]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_sqrt.mpr hp) |>.trans
      (by norm_num)
  intro p hp q hq
  have := zero_lt_one.trans_le hq
  simpa [mul_comm] using support R hp (pos q) (by unfold pos; positivity)

end OracleCount.Penalised.Extreme.Fast.PressureTuple
