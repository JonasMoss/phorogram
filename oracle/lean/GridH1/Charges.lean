module

public import GridH1.HalfBins
public import GridH1.LevelBound

/-! # Grid points that collect a reward

`lowerBin` is the functional of one bin in the sum over chains: half of the rewards, for one phase
φ, if the bin satisfies a given condition N, and the indicator of the count otherwise. `nearIn`
counts the grid points of one half of a bin at which a reward is collected. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam hi : ℝ} {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {k : ℕ → ℕ}

/-- Rewarded points in one half of a bin, away from its ends and its middle. -/
def nearIn (d : Walker) (dir : Bool) (o q : ℕ) (v : ℝ) (w : Batch) : ℕ :=
  ((Finset.range (q+1)).filter fun y => d.Q ≤ y ∧ 2*(y+d.Q) ≤ q ∧
    d.Near dir o v y (countIn (dirCell d.τ dir o 0 y) w)).card

/-- The rewarded points of one phase. -/
def phaseIn (d : Walker) (φ : ℕ) (dir : Bool) (o q : ℕ) (v : ℝ) (w : Batch) : ℕ :=
  ((Finset.range ((q/2-(φ+d.Q))/d.Q)).filter fun j =>
    d.Near dir o v (φ+d.Q+j*d.Q) (countIn (dirCell d.τ dir o 0 (φ+d.Q+j*d.Q)) w)).card

theorem nearIn_le {d : Walker} (hQ : 0 < d.Q) (dir : Bool) (o q : ℕ) (v : ℝ) (w : Batch) :
    nearIn d dir o q v w ≤ ∑ φ ∈ Finset.range d.Q, phaseIn d φ dir o q v w := by
  unfold nearIn phaseIn
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun y => ⟨y%d.Q, y/d.Q-1⟩) ?_ ?_
  · intro y hy
    obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hy
    have h4 := Nat.div_add_mod y d.Q
    have h5 : 1 ≤ y/d.Q := (Nat.one_le_div_iff hQ).mpr h1
    have e : y%d.Q+d.Q+(y/d.Q-1)*d.Q = y := by
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h5
      rw [hb, Nat.add_sub_cancel_left]
      rw [hb] at h4
      linarith
    refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQ),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩)
    · change y/d.Q-1 < (q/2-(y%d.Q+d.Q))/d.Q
      rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hQ, add_mul, one_mul]
      omega
    · change d.Near _ _ _ (y%d.Q+d.Q+(y/d.Q-1)*d.Q) _
      rw [e]; exact h3
  · intro y hy y' hy' h
    have h1 := (Finset.mem_filter.mp hy).2.1
    have h2 := (Finset.mem_filter.mp hy').2.1
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    have h3 : 1 ≤ y/d.Q := (Nat.one_le_div_iff hQ).mpr h1
    have h4 : 1 ≤ y'/d.Q := (Nat.one_le_div_iff hQ).mpr h2
    rw [← Nat.div_add_mod y d.Q, ← Nat.div_add_mod y' d.Q, h.1, show y/d.Q = y'/d.Q by omega]

/-- The phase φ in a bin with N, and a phase beyond the bin otherwise. In the second case `halfBin`
is the indicator of the count. -/
def phaseOf (N : ℕ → ℕ → Prop) (φ a b : ℕ) : ℕ := if N a b then φ else b

def lowerBin (d : Walker) (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool) (P R : ℕ × ℕ) (w : Batch) :
    ℝ≥0∞ :=
  if P.2 ≤ R.2 then
    halfBin d (phaseOf N φ P.1 R.1) dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2) w
  else 0

theorem dirCell_bin (τ : ℕ → ℝ) (dir : Bool) {a b : ℕ} (hab : a ≤ b) :
    dirCell τ dir (if dir then a else b) 0 (b-a) = Ico (τ a) (τ b) := by
  cases dir
  · change Ico (τ (b-(b-a))) (τ (b-0)) = _
    rw [Nat.sub_sub_self hab, Nat.sub_zero]
  · change Ico (τ (a+0)) (τ (a+(b-a))) = _
    rw [Nat.add_sub_cancel' hab, Nat.add_zero]

theorem lowerBin_meas {d : Walker} (hτ : Monotone d.τ) (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool)
    (P R : ℕ × ℕ) :
    Measurable[regionField (Ico (d.τ P.1) (d.τ R.1))] (lowerBin d N φ dir P R) := by
  unfold lowerBin
  split
  swap
  · exact measurable_const
  have h1 := halfBin_meas (d := d) hτ (phaseOf N φ P.1 R.1) dir (if dir then P.1 else R.1)
    (R.1-P.1) (R.2-P.2)
  rcases le_total P.1 R.1 with h | h
  · rwa [dirCell_bin d.τ dir h] at h1
  · refine h1.mono (region_mono (dirCell_meas _ _ _ _ _) measurableSet_Ico ?_) le_rfl
    have he : dirCell d.τ dir (if dir then P.1 else R.1) 0 (R.1-P.1) = ∅ := by
      rw [Nat.sub_eq_zero_of_le h]
      unfold dirCell
      cases dir <;> simp
    rw [he]; exact empty_subset _

theorem lowerBin_mean : ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : Walker} {lam hi : ℝ}, d.Good lam hi →
    ∀ (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool) (P R : ℕ × ℕ), P.1 < R.1 → R.1 ≤ d.G →
    ∫⁻ w, lowerBin d N φ dir P R w ∂poissonSample uniformTime d.n ≤
      min 1 (ENNReal.ofReal (C/(√(d.n*lam)*√(gridLen d.G P.1 R.1)))) := by
  obtain ⟨C, hC, h⟩ := halfBin_mean
  refine ⟨C, hC, fun {d lam hi} hd N φ dir P R h1 h2 => ?_⟩
  unfold lowerBin
  split
  swap
  · simp
  have hf : Inside d.G dir (if dir then P.1 else R.1) (R.1-P.1) := by
    cases dir
    · exact ⟨Nat.sub_le _ _, h2⟩
    · change P.1+(R.1-P.1) ≤ d.G; omega
  have h3 := h hd (phaseOf N φ P.1 R.1) dir _ (R.1-P.1) (R.2-P.2) (by omega) hf
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hd.clock.gpos
  have hlam := hd.clock.pos
  have hq : (0:ℝ) ≤ (R.1:ℝ)-P.1 := sub_nonneg.mpr (by exact_mod_cast h1.le)
  have e : √lam*(√((d.n:ℝ)/d.G)*√((R.1-P.1:ℕ):ℝ)) = √(d.n*lam)*√(gridLen d.G P.1 R.1) := by
    rw [Nat.cast_sub h1.le, gridLen, ← sqrt_mul (by positivity), ← sqrt_mul hlam.le,
      ← sqrt_mul (by positivity)]
    congr 1; ring
  rwa [e] at h3

/-- The bridge of a bin is n times the chord of the counts minus the count. -/
theorem bridge_fit (hf : PosDens f g lam) (X : Fin n → ℝ) (hn : 0 < n) (hG : 0 < G) (dir : Bool)
    {a b y : ℕ} (h0 : 0 < y) (hy : y < b-a) :
    bridge dir (((gridCum X G b - gridCum X G a : ℕ):ℝ)/((b-a:ℕ):ℝ)) y
      (countIn (dirCell (gridTime f G) dir (if dir then a else b) 0 y) (times f X)) =
    n*(fittedCDF X ((a:ℝ)/G) ((b:ℝ)/G) (((if dir then a+y else b-y : ℕ):ℝ)/G) -
      leftCDF X (((if dir then a+y else b-y : ℕ):ℝ)/G)) := by
  have hab : a < b := by omega
  have hq : (0:ℝ) < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [fitted_grid X hn hG (b := if dir then a+y else b-y) (by split <;> omega)
    (by split <;> omega), Nat.cast_sub (gridCum_mono X G hab.le), Nat.cast_sub hab.le]
  cases dir
  · have h1 := gridTime_count hf X G (show b-y ≤ b by omega)
    have h4 : (countIn (dirCell (gridTime f G) false b 0 y) (times f X):ℝ) =
        gridCum X G b - gridCum X G (b-y) := by
      rw [← h1]; push_cast; exact (add_sub_cancel_left _ _).symm
    simp only [Bool.false_eq_true, ite_false, bridge]
    rw [h4, Nat.cast_sub (by omega : y ≤ b)]
    field_simp
    ring
  · have h1 := gridTime_count hf X G (show a ≤ a+y by omega)
    have h4 : (countIn (dirCell (gridTime f G) true a 0 y) (times f X):ℝ) =
        gridCum X G (a+y) - gridCum X G a := by
      rw [← h1]; push_cast; exact (add_sub_cancel_left _ _).symm
    simp only [ite_true, bridge]
    rw [h4]
    push_cast
    field_simp
    ring

/-- No split of [a/G, b/G] at distance at least Q from both ends is profitable. -/
def SafeBin (d : Walker) (X : Fin n → ℝ) (a b : ℕ) : Prop :=
  ∀ e : ℕ, a+d.Q ≤ e → e+d.Q ≤ b →
    ¬ (0 < d.σ*(d.n*(fittedCDF X ((a:ℝ)/d.G) ((b:ℝ)/d.G) ((e:ℝ)/d.G) - leftCDF X ((e:ℝ)/d.G))) ∧
      d.σ*(d.n*(fittedCDF X ((a:ℝ)/d.G) ((b:ℝ)/d.G) ((e:ℝ)/d.G) - leftCDF X ((e:ℝ)/d.G))) < d.h)

/-- The slope of the counts in a bin. -/
def binRate (X : Fin n → ℝ) (G a b : ℕ) : ℝ :=
  ((gridCum X G b - gridCum X G a : ℕ):ℝ)/((b-a:ℕ):ℝ)

theorem lowerBin_value (hf : PosDens f g lam) {d : Walker} (hd : d.Good lam hi)
    (hτ : d.τ = gridTime f d.G) (X : Fin d.n → ℝ) (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool)
    {a b : ℕ} (hab : a < b) (hs : N a b → SafeBin d X a b) :
    lowerBin d N φ dir (a, gridCum X d.G a) (b, gridCum X d.G b) (times f X) =
      d.c^(if N a b then phaseIn d φ dir (if dir then a else b) (b-a) (binRate X d.G a b)
        (times f X) else 0) := by
  have hcount : countIn (dirCell d.τ dir (if dir then a else b) 0 (b-a)) (times f X) =
      gridCum X d.G b - gridCum X d.G a := by
    rw [dirCell_bin d.τ dir hab.le, hτ]
    have := gridTime_count hf X d.G hab.le
    omega
  unfold lowerBin phaseOf
  dsimp only
  rw [ite_eq_left (gridCum_mono X d.G hab.le)]
  by_cases hN : N a b
  swap
  · rw [ite_eq_right hN, ite_eq_right hN]
    unfold halfBin
    rw [ite_eq_right (by omega), ite_eq_left hcount, pow_zero]
  rw [ite_eq_left hN, ite_eq_left hN]
  unfold halfBin
  split
  · next hφ =>
    have hJ := Nat.div_mul_le_self ((b-a)/2-(φ+d.Q)) d.Q
    refine walk_value hd.clock.mono hcount ?_ hd.qpos _ _ (by omega) (by omega)
    intro y h1 h2 _
    have hQ := hd.qpos
    have hb := bridge_fit (G := d.G) hf X hd.clock.npos hd.clock.gpos dir
      (show 0 < y by omega) (show y < b-a by omega)
    rw [← hτ] at hb
    rw [hb]
    exact hs hN _ (by split <;> omega) (by split <;> omega)
  · next hφ =>
    have h0 : (b-a)/2-(φ+d.Q) = 0 := by omega
    unfold phaseIn
    rw [h0, Nat.zero_div]
    simp

end OracleCount.GridH1
