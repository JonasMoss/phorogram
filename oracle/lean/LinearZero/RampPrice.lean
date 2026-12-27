module

public import LinearZero.RampCover
public import FreeCuts.SmallPrice

/-!
# Count certificates on the polynomial ramp table

A price (or reward) is an existential variable. The comparison may use
a feasible reference fit of unknown optimality. The same price certifies
a lower and an upper bound, even at an exact tie.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Scan
open FreeCuts

variable {n : ℕ} {X : Fin n → ℝ}

/-- Certify that every optimum has count between `l` and `h`. -/
def Supports (X : Fin n → ℝ) (l h : ℕ) : Prop :=
  ∃ (s : List Knot) (p : ℝ), Feasible X s ∧ 0 < p ∧
    ∀ t, Feasible X t →
      loss ramp n s + p * l ≤ loss ramp n t + p * bins t ∧
      loss ramp n s - p * h ≤ loss ramp n t - p * bins t

/-- Exact test for both outer bounds with no numerical gap assumption. -/
theorem supports_iff (hn : 0 < n) (hX : Function.Injective X)
    (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (l h : ℕ) :
    Supports X l h ↔ l ≤ mMin ramp X ∧ mMax ramp X ≤ h := by
  obtain ⟨u,hu⟩ := exists_optimal ramp_density hn inside
  constructor
  · rintro ⟨s,p,hs,hp,H⟩
    obtain ⟨v,hv,ev⟩ := hu.exists_mMin
    obtain ⟨w,hw,ew⟩ := hu.exists_mMax
    have low := (H v ⟨hv.1, optimal_path hn hX hv⟩).1
    have high := (H w ⟨hw.1, optimal_path hn hX hw⟩).2
    rw [← ev,← ew]
    constructor
    · have : (l : ℝ) ≤ bins v := le_of_mul_le_mul_left (by linarith [hv.2 s hs.1]) hp
      exact_mod_cast this
    · have : (bins w : ℝ) ≤ h := le_of_mul_le_mul_left (by linarith [hw.2 s hs.1]) hp
      exact_mod_cast this
  · rintro ⟨lo,hi⟩
    obtain ⟨ε,hε,H⟩ := hu.small_price ramp_density hn inside
    refine ⟨u, ε, ⟨hu.1, optimal_path hn hX hu⟩, hε, fun t ht => ?_⟩
    obtain ⟨a,b⟩ := H ε hε le_rfl t ht.1
    have l' : (l : ℝ) ≤ mMin ramp X := by exact_mod_cast lo
    have h' : (mMax ramp X : ℝ) ≤ h := by exact_mod_cast hi
    constructor <;> linarith [mul_le_mul_of_nonneg_left l' hε.le, mul_le_mul_of_nonneg_left h' hε.le]

/-- A count interval is sharp if the price test holds and there are
two witness fits at its ends, each attaining the unpriced minimum. -/
def Sharp (X : Fin n → ℝ) (l h : ℕ) : Prop :=
  Supports X l h ∧ ∃ v w, Feasible X v ∧ Feasible X w ∧ bins v = l ∧ bins w = h ∧
    ∀ t, Feasible X t → loss ramp n v ≤ loss ramp n t ∧ loss ramp n w ≤ loss ramp n t

theorem sharp_iff (hn : 0 < n) (hX : Function.Injective X)
    (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) (l h : ℕ) :
    Sharp X l h ↔ l = mMin ramp X ∧ h = mMax ramp X := by
  unfold Sharp
  rw [supports_iff hn hX inside]
  constructor
  · rintro ⟨⟨lo,hi⟩,v,w,hv,hw,rfl,rfl,H⟩
    have bv := (optimal_iff hn hX inside).mpr ⟨hv,fun t ht => (H t ht).1⟩
    have bw := (optimal_iff hn hX inside).mpr ⟨hw,fun t ht => (H t ht).2⟩
    exact ⟨le_antisymm lo bv.mMin_le,le_antisymm bw.le_mMax hi⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨s,hs⟩ := exists_optimal ramp_density hn inside
    obtain ⟨v,hv,ev⟩ := hs.exists_mMin
    obtain ⟨w,hw,ew⟩ := hs.exists_mMax
    exact ⟨⟨le_rfl,le_rfl⟩,v,w,⟨hv.1,optimal_path hn hX hv⟩,⟨hw.1,optimal_path hn hX hw⟩,
      ev,ew,fun t ht => ⟨hv.2 t ht.1,hw.2 t ht.1⟩⟩

/-- Equal count is a single instance of the outer bound test. -/
theorem unique_count_iff (hn : 0 < n) (hX : Function.Injective X)
    (inside : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1) :
    mMin ramp X = mMax ramp X ↔ ∃ k, Supports X k k := by
  obtain ⟨s,hs⟩ := exists_optimal ramp_density hn inside
  constructor
  · intro he
    exact ⟨_, (supports_iff hn hX inside _ _).mpr ⟨le_rfl, he.ge⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨lo,hi⟩ := (supports_iff hn hX inside k k).mp hk
    exact le_antisymm (hs.mMin_le.trans hs.le_mMax) (hi.trans lo)

end LinearZero.Scan
