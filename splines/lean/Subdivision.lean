import PilotLimit

namespace Phorograms.Pilot
open Histogram
noncomputable section

/-- Generic subdivision of each parent into a positive number of children. -/
structure Layout where
  k : ℕ
  hk : 2 ≤ k
  count : ℕ → ℕ
  pos : ∀ i, 0 < count i

namespace Layout
variable (B : Layout)
def start (i : ℕ) := ∑ j ∈ Finset.range i, B.count j
lemma step (i : ℕ) : B.start (i+1) = B.start i + B.count i := Finset.sum_range_succ _ _
lemma strict : StrictMono B.start :=
  strictMono_nat_of_lt_succ fun i => by rw [B.step]; exact Nat.lt_add_of_pos_right (B.pos i)
lemma covers (j : ℕ) : ∃ i, j < B.start (i+1) :=
  ⟨j,lt_of_lt_of_le (Nat.lt_succ_self _) (B.strict.id_le _)⟩
def parent (j : ℕ) := Nat.find (B.covers j)
lemma parent_lt {j i : ℕ} (h : j < B.start i) : B.parent j < i := by
  have hu : j < B.start (B.parent j + 1) := Nat.find_spec (B.covers j)
  have hl : B.start (B.parent j) ≤ j := by
    by_cases he : B.parent j = 0
    · simp [he,start]
    have hs := Nat.find_min (B.covers j) (show B.parent j - 1 < B.parent j by omega)
    rw [Nat.sub_add_cancel (by omega)] at hs
    exact le_of_not_gt hs
  exact B.strict.lt_iff_lt.mp (hl.trans_lt h)
lemma tag {j i : ℕ} (h : j ∈ Finset.Ico (B.start i) (B.start (i+1))) :
    B.parent j = i := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp h
  have he : j < B.start (B.parent j + 1) := Nat.find_spec (B.covers j)
  have := B.strict.lt_iff_lt.mp (hl.trans_lt he)
  have := B.parent_lt hu
  omega

def w (j : ℕ) := (1/(B.k:ℝ))/(B.count (B.parent j):ℝ)
def t (n : ℕ) := ∑ j ∈ Finset.range n, B.w j
lemma diff (j : ℕ) : B.t (j+1) = B.t j+B.w j := Finset.sum_range_succ _ _
lemma kp : 0 < (B.k:ℝ) := by exact_mod_cast (by have := B.hk; omega : 0 < B.k)
lemma increasing : StrictMono B.t := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [B.diff]
  have hp := B.kp
  have hc : (0:ℝ) < B.count (B.parent j) := by exact_mod_cast B.pos _
  unfold w
  exact lt_add_of_pos_right _ (by positivity)

lemma boundary (i : ℕ) : B.t (B.start i) = knot B.k i := by
  induction i with
  | zero => simp [t,start,knot]
  | succ i ih =>
    have h : B.t (B.start (i+1)) - B.t (B.start i) = 1/(B.k:ℝ) := by
      unfold t
      rw [← Finset.sum_Ico_eq_sub _ (B.strict.monotone (Nat.le_succ i))]
      rw [Finset.sum_congr rfl (show ∀ j ∈ Finset.Ico (B.start i) (B.start (i+1)),
          B.w j = 1/(B.k:ℝ)/(B.count i:ℝ) from fun j hj => by unfold w; rw [B.tag hj])]
      rw [Finset.sum_const, Nat.card_Ico, B.step, Nat.add_sub_cancel_left, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (by exact_mod_cast (B.pos i).ne' : (B.count i:ℝ) ≠ 0)
    rw [ih] at h
    unfold knot at *
    push_cast
    rw [add_div]
    linarith

lemma last : B.t (B.start B.k) = 1 := by
  rw [B.boundary, knot, div_self B.kp.ne']

def grid : Grid where
  m := B.start B.k
  t := B.t
  first := by simp [t]
  last := B.last
  ends j hj := ⟨by simpa [t] using B.increasing.monotone (Nat.zero_le j),
    B.increasing (Nat.lt_succ_self _), (B.increasing.monotone hj).trans_eq B.last⟩

end Layout

abbrev Counts (L k : ℕ) := Fin L → Fin k → Bool
variable {L k : ℕ} {r δ : ℝ}
def portion (z : Counts L k) (j : ℕ) :=
  (∑ i : Fin L, if hj : j < k then (if z i ⟨j,hj⟩ then (1:ℝ) else 0) else 0) * (L:ℝ)⁻¹
def ph (z : Counts L k) (j : ℕ) := portion z j / (1/(k:ℝ))
def pd (z : Counts L k) (j : ℕ) :=
  let i := min j (k-2)
  (portion z (i+1) - portion z i)/(1/(k:ℝ))^2

def layout (z : Counts L k) (hk : 2 ≤ k) (hr : 0 < r) (hd : 0 < δ) : Layout where
  k := k
  hk := hk
  count i := splits r (1/k) δ (ph z i) (pd z i)
  pos i := (rounding hr (by have : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
                            positivity) hd).1

def certify (z : Counts L k) (hk : 2 ≤ k) (hr : 0 < r) (hd : 0 < δ) :
    Refinement (layout z hk hr hd).grid r (1/k) δ where
  F j := ph z ((layout z hk hr hd).parent j)
  D j := pd z ((layout z hk hr hd).parent j)
  nonneg j _ := by
    unfold ph portion
    apply div_nonneg _ (by positivity)
    apply mul_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> norm_num
  width j _ := by
    let B := layout z hk hr hd
    change B.t (j+1) - B.t j = B.w j
    rw [B.diff,add_sub_cancel_left]

variable {Ω : Type*} (X : Fin L → Ω → ℝ) (ω : Ω)
lemma portion_eq (j : ℕ) (hj : j < pilotCells L) :
    portion (table X ω) j = freq X (knot (pilotCells L) j) (knot (pilotCells L) (j+1)) ω := by
  unfold portion freq avg
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [hj,table,hit,Set.indicator]

lemma ph_eq (j : ℕ) (hj : j < pilotCells L) :
    ph (table X ω) j = height X (pilotCells L) j ω := by
  unfold ph height
  rw [portion_eq X ω j hj]
  simp [knot, add_div]

lemma pd_eq {i j : ℕ} (hj : j+1 < pilotCells L) (he : min i (pilotCells L-2) = j) :
    pd (table X ω) i = slope X (j*(1/(pilotCells L:ℝ))) (1/pilotCells L) ω := by
  unfold pd
  dsimp only
  rw [he, portion_eq X ω _ hj, portion_eq X ω j (by omega)]
  unfold slope
  simp [knot, add_mul, div_eq_mul_inv]

def aligned (hk : 2 ≤ pilotCells L) (hr : 0 < r) (hd : 0 < δ) :
    Aligned X ω (pilotCells L) (certify (table X ω) hk hr hd) := by
  let k := pilotCells L
  let B := layout (table X ω) hk hr hd
  have hk' : 2 ≤ k := hk
  have be (i : ℕ) : B.grid.t (B.start i) = knot k i := B.boundary i
  constructor
  · refine ⟨B.start,by simp [Layout.start],rfl,?_,?_,?_⟩
    · intro i hi
      exact ⟨B.strict.monotone (Nat.le_succ i), B.strict.monotone hi⟩
    · exact fun i _ => ⟨be i,be (i+1)⟩
    · intro i hi j hj
      change ph (table X ω) (B.parent j) = _
      rw [B.tag hj, ph_eq X ω i hi]
  · let s := fun i => if i = k-1 then B.start k else B.start i
    have hsi (i : ℕ) (hi : i < k-1) : s i = B.start i := ite_eq_right hi.ne
    refine ⟨s, by rw [hsi 0 (by omega)]; simp [Layout.start], ite_eq_left rfl, ?_, ?_, ?_⟩
    · intro i hi
      change i < k-1 at hi
      rw [hsi i hi]
      change _ ≤ _ ∧ _ ≤ B.start k
      unfold s
      split <;> constructor <;> apply B.strict.monotone <;> omega
    · intro i hi
      change i < k-1 at hi
      change B.grid.t (s i) = i*(1/(k:ℝ)) ∧ B.grid.t (s (i+1)) =
        if i+2 = k then i*(1/(k:ℝ))+1/k+1/k else i*(1/(k:ℝ))+1/k
      rw [hsi i hi, be]
      constructor
      · simp [knot,div_eq_mul_inv]
      · by_cases hl : i+2 = k
        · rw [ite_eq_left hl, show s (i+1) = B.start k from ite_eq_left (by omega), be]
          unfold knot
          rw [← hl]
          push_cast
          ring
        · rw [ite_eq_right hl, hsi _ (by omega), be]
          simp [knot,add_mul,div_eq_mul_inv]
    · intro i hi j hj
      change i < k-1 at hi
      change pd (table X ω) (B.parent j) = _
      apply pd_eq X ω (by omega : i+1 < pilotCells L)
      change min (B.parent j) (k-2) = i
      rw [hsi i hi] at hj
      obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hj
      by_cases hl : i+2 = k
      · rw [show s (i+1) = B.start k from ite_eq_left (by omega)] at up
        have hh : B.start i < B.start (B.parent j + 1) :=
          lo.trans_lt (Nat.find_spec (B.covers j))
        have := B.strict.lt_iff_lt.mp hh
        omega
      · rw [hsi _ (by omega)] at up
        rw [B.tag (Finset.mem_Ico.mpr ⟨lo,up⟩)]
        omega


open MeasureTheory ProbabilityTheory Filter Topology

def learned (X : Fin L → Ω → ℝ) (ω : Ω) (hL : 32 ≤ L) (hr : 0 < r) : Grid :=
  (layout (table X ω) (schedule_bounds hL).1 hr (schedule_bounds hL).2.1).grid

/-- No oracle comparison, integrability or alignment hypotheses. -/
theorem histogram_pilot {Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g d : ℝ → ℝ} (H : Density f g) (H2 : Second g d)
    (l n : ℕ → ℕ) (R : ℕ → ℝ)
    (hl : Tendsto l atTop atTop) (h32 : ∀ i, 32 ≤ l i) (hn : ∀ i, l i ≤ n i)
    (hr : ∀ i, 0 < R i) (hc : ∀ i, (R i)^3 = n i)
    (frac : Tendsto (fun i => (l i:ℝ) / n i) atTop (𝓝 0))
    (U : ∀ i, Fin (l i) → Ω → ℝ) (Y : ∀ i, Fin (n i) → Ξ → ℝ)
    (S : ∀ i, Sample μ (U i) f) (T : ∀ i, Sample ν (Y i) f) :
    Tendsto (fun i => ((l i:ℝ)+n i)^((2:ℝ)/3) *
      ∫ ω, ν[(learned (U i) ω (h32 i) (hr i)).error (Y i) f] ∂μ)
      atTop (𝓝 (oracle f g)) :=
  single_pilot H H2 l n R hl h32 hn hr hc frac U Y S T
    (fun i z => (layout z (schedule_bounds (h32 i)).1 (hr i) (schedule_bounds (h32 i)).2.1).grid)
    (fun i w => certify (table (U i) w) (schedule_bounds (h32 i)).1 (hr i)
      (schedule_bounds (h32 i)).2.1)
    (fun i w => aligned (U i) w (schedule_bounds (h32 i)).1 (hr i)
      (schedule_bounds (h32 i)).2.1)
end
end Phorograms.Pilot
