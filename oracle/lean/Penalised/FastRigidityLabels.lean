module
public import Penalised.FastRigidityHeight
import Mathlib.Tactic

/-! A deterministic phase grid and the class containing any selected optimum on a short segment. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityLabels
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid RigidityPhase RigidityRates RigidityTheorem
open scoped Classical

def Near (b x y : ℝ) := ∃ a : ℤ, |x-y-a| ≤ b

def size (b : ℝ) := ⌈1/b⌉₊
def label {b : ℝ} (i : Fin (size b)) := ((i.val:ℝ)+1/2)/size b
def index (x : ℝ) (b : ℝ) (hb : 0 < b) : Fin (size b) :=
  ⟨⌊Int.fract x * size b⌋₊,(Nat.floor_lt (mul_nonneg (Int.fract_nonneg x)
    (Nat.cast_nonneg _))).mpr (mul_lt_of_lt_one_left
      (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))) (Int.fract_lt_one _))⟩

def Fits (D : Bins) (x y b w : ℝ) :=
  ∀ u ∈ Icc x y, IsKnot D u → Near b u w

variable {m k : ℕ} {G : Grid m} {D : Bins} {b x y u v w M J : ℝ}

theorem Near.add {c : ℝ} (h : Near b u v) (h' : Near c v w) : Near (b+c) u w := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨d,hd⟩ := h'
  refine ⟨a+d,?_⟩
  rw [Int.cast_add,show u-w-((a:ℝ)+d) = u-v-a+(v-w-d) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hd)

theorem Near.symm (h : Near b u v) : Near b v u := by
  obtain ⟨a,ha⟩ := h
  exact ⟨-a,by rw [Int.cast_neg,show v-u- -(a:ℝ) = -(u-v-a) by ring,abs_neg]; exact ha⟩

theorem spacing (hb : 0 < b) (hb' : b ≤ 1) : 1/(size b:ℝ) ∈ Icc (b/2) b := by
  have hn : 0 < (size b:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have h₁ : 1/b ≤ (size b:ℝ) := Nat.le_ceil _
  have h₂ : (size b:ℝ) < 1/b+1 := Nat.ceil_lt_add_one (by positivity)
  rw [Set.mem_Icc,le_div_iff₀ hn,div_le_iff₀ hn]
  constructor
  · have h := mul_le_mul_of_nonneg_right h₂.le hb.le
    rw [add_mul,div_mul_cancel₀ _ hb.ne'] at h
    linarith
  linarith [(div_le_iff₀ hb).mp h₁]

theorem nearest (hb : 0 < b) (x : ℝ) : Near (b/2) x (label (index x b hb)) := by
  have hn : 0 < (size b:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have h₁ := (div_le_iff₀ hb).mp (show 1/b ≤ (size b:ℝ) from Nat.le_ceil _)
  have h₂ : ((index x b hb).val:ℝ) ≤ Int.fract x * size b :=
    Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hn.le)
  have h₃ : Int.fract x * size b < ((index x b hb).val:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨⌊x⌋,?_⟩
  rw [sub_right_comm,Int.self_sub_floor,label]
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [le_sub_comm,div_le_iff₀ hn]
    linarith
  rw [sub_le_comm,le_div_iff₀ hn]
  linarith

theorem nearby (h : Rigid G D k M) (hx : 0 ≤ x) (hy : y ≤ m*G.step)
    (hJ : 1 ≤ J) (hs : (y-x)*J ≤ k) (hu : u ∈ Icc x y) (hl : IsKnot D u)
    (hb : 0 ≤ b) (hr : 606000*M^4 ≤ J*b^2) : Fits D x y b u := by
  intro v hv hv'
  obtain ⟨a,ha⟩ := arc h hx hy hJ hs hu hv hl hv'
  refine ⟨a,le_of_sq_le_sq ?_ hb⟩
  rw [sq_abs]
  exact le_of_mul_le_mul_left (ha.trans hr) (by linarith : 0 < J)

theorem assigned (h : Rigid G D k M) (hx : 0 ≤ x) (hy : y ≤ m*G.step)
    (hJ : 1 ≤ J) (hs : (y-x)*J ≤ k) (hu : u ∈ Icc x y) (hl : IsKnot D u)
    (hb : 0 < b) (hr : 606000*M^4 ≤ J*(b/2)^2) :
    Fits D x y b (label (index u b hb)) := by
  intro v hv hv'
  simpa only [add_halves] using
    (nearby h hx hy hJ hs hu hl (by positivity : 0 ≤ b/2) hr v hv hv').add (nearest hb u)

end OracleCount.Penalised.Extreme.Fast.RigidityLabels
