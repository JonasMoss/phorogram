module

public import GridH1.ChargeBound
public import GridH1.CellSup

/-! # Counts between grid points, for a density with zeros

`Counted f G X` says that the observations between two grid points are counted correctly by their
times F(X_i). This holds almost surely for every density, because no time is the value of F at a
grid point. The functional of a bin is then computed for every clock that agrees with F(a/G) on the
cells of the bin. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {c₁ c₂ : ℝ} {n G : ℕ} {X : Fin n → ℝ}

/-- No time F(X_i) is the time of a grid point. -/
def OffTimes (f : ℝ → ℝ) (G : ℕ) (X : Fin n → ℝ) : Prop :=
  ∀ e i, prim f (X i) ≠ gridTime f G e

theorem offTimes_ae (h : Dens f g) (n G : ℕ) : ∀ᵐ X ∂iidLaw (densLaw f) n, OffTimes f G X := by
  have := h.prob
  refine ae_all_iff.mpr fun e => ?_
  have h1 : ∀ᵐ t ∂(densLaw f).map (prim f), t ≠ gridTime f G e := by
    rw [h.map]
    apply ae_restrict_of_ae
    simp [ae_iff]
  have h2 := ae_of_ae_map (prim_cont h.cont).measurable.aemeasurable h1
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae h2

theorem OffTimes.lt_iff (h : OffTimes f G X) (hf : Dens f g) (e : ℕ) (i : Fin n) :
    prim f (X i) < gridTime f G e ↔ X i < (e:ℝ)/G :=
  ⟨fun h1 => not_le.mp fun h2 => (hf.mono h2).not_gt h1,
    fun h1 => (hf.mono h1.le).lt_of_ne (h e i)⟩

def Counted (f : ℝ → ℝ) (G : ℕ) (X : Fin n → ℝ) : Prop := ∀ a b : ℕ, a ≤ b →
  gridCum X G a + countIn (Ico (gridTime f G a) (gridTime f G b)) (times f X) = gridCum X G b

theorem OffTimes.counted (h : OffTimes f G X) (hf : Dens f g) : Counted f G X := by
  intro a b hab
  have hc : countIn (Ico (gridTime f G a) (gridTime f G b)) (times f X) =
      (Finset.univ.filter fun i => (a:ℝ)/G ≤ X i ∧ X i < (b:ℝ)/G).card := by
    rw [Finset.card_filter, countIn_times]
    have e (i) : prim f (X i) ∈ Ico (gridTime f G a) (gridTime f G b) ↔
        (a:ℝ)/G ≤ X i ∧ X i < (b:ℝ)/G := by
      rw [mem_Ico, h.lt_iff hf, ← not_lt, h.lt_iff hf, not_lt]
    simp only [e]
  rw [hc, gridCum, gridCum, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    have h1 := grid_le G hab
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact h.trans_le h1
      · exact h.2
    · intro h
      rcases lt_or_ge (X i) ((a:ℝ)/G) with h' | h'
      · exact .inl h'
      · exact .inr ⟨h', h⟩
  · refine Finset.disjoint_filter.mpr fun i _ h h' => ?_
    exact h.not_ge h'.1

/-- The clock τ is F(a/G) for the grid points from a₀ to b₀. -/
def Agrees (f : ℝ → ℝ) (G : ℕ) (τ : ℕ → ℝ) (a₀ b₀ : ℕ) : Prop :=
  ∀ a, a₀ ≤ a → a ≤ b₀ → τ a = gridTime f G a

variable {τ : ℕ → ℝ} {a₀ b₀ : ℕ}

theorem Agrees.cell (h : Agrees f G τ a₀ b₀) {a b : ℕ} (ha : a₀ ≤ a) (hb : b ≤ b₀) (dir : Bool)
    {y y' : ℕ} (hy : y ≤ b-a) (hy' : y' ≤ b-a) (hab : a ≤ b) :
    dirCell τ dir (if dir then a else b) y y' =
      dirCell (gridTime f G) dir (if dir then a else b) y y' := by
  cases dir
  · simp only [dirCell, Bool.false_eq_true, ite_false]
    rw [h (b-y') (by omega) (by omega), h (b-y) (by omega) (by omega)]
  · simp only [dirCell, ite_true]
    rw [h (a+y') (by omega) (by omega), h (a+y) (by omega) (by omega)]

/-- The bridge of a bin is n times the chord of the counts minus the count. -/
theorem bridge_counted (hC : Counted f G X) (hn : 0 < n) (hG : 0 < G) (dir : Bool)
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
  · have h1 := hC (b-y) b (by omega)
    have h4 : (countIn (dirCell (gridTime f G) false b 0 y) (times f X):ℝ) =
        gridCum X G b - gridCum X G (b-y) := by
      rw [← h1]; push_cast; exact (add_sub_cancel_left _ _).symm
    simp only [Bool.false_eq_true, ite_false, bridge]
    rw [h4, Nat.cast_sub (by omega : y ≤ b)]
    field_simp
    ring
  · have h1 := hC a (a+y) (by omega)
    have h4 : (countIn (dirCell (gridTime f G) true a 0 y) (times f X):ℝ) =
        gridCum X G (a+y) - gridCum X G a := by
      rw [← h1]; push_cast; exact (add_sub_cancel_left _ _).symm
    simp only [ite_true, bridge]
    rw [h4]
    push_cast
    field_simp
    ring

theorem lowerBin_spot_at {v : ℝ} {d : Walker} (hd : d.GoodAt c₁ c₂ v) {X : Fin d.n → ℝ} (hC : Counted f d.G X)
    (hτ : Agrees f d.G d.τ a₀ b₀) (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool) {a b : ℕ} (hab : a < b)
    (ha : a₀ ≤ a) (hb : b ≤ b₀) (hs : N a b → SafeBin d X a b) :
    lowerBin d N φ dir (a, gridCum X d.G a) (b, gridCum X d.G b) (times f X) =
      d.c^(if N a b then phaseIn d φ dir (if dir then a else b) (b-a) (binRate X d.G a b)
        (times f X) else 0) := by
  have hcount : countIn (dirCell d.τ dir (if dir then a else b) 0 (b-a)) (times f X) =
      gridCum X d.G b - gridCum X d.G a := by
    rw [dirCell_bin d.τ dir hab.le, hτ a ha (by omega), hτ b (by omega) hb]
    have := hC a b hab.le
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
    have hb' := bridge_counted (G := d.G) hC hd.clock.npos hd.clock.gpos dir
      (show 0 < y by omega) (show y < b-a by omega)
    rw [hτ.cell ha hb dir (Nat.zero_le _) (by omega) hab.le, hb']
    exact hs hN _ (by split <;> omega) (by split <;> omega)
  · next hφ =>
    have h0 : (b-a)/2-(φ+d.Q) = 0 := by omega
    unfold phaseIn
    rw [h0, Nat.zero_div]
    simp

theorem lowerBin_spot {d : Walker} (hd : d.Good c₁ c₂) {X : Fin d.n → ℝ} (hC : Counted f d.G X)
    (hτ : Agrees f d.G d.τ a₀ b₀) (N : ℕ → ℕ → Prop) (φ : ℕ) (dir : Bool) {a b : ℕ} (hab : a < b)
    (ha : a₀ ≤ a) (hb : b ≤ b₀) (hs : N a b → SafeBin d X a b) :
    lowerBin d N φ dir (a, gridCum X d.G a) (b, gridCum X d.G b) (times f X) =
      d.c^(if N a b then phaseIn d φ dir (if dir then a else b) (b-a) (binRate X d.G a b)
        (times f X) else 0) :=
  lowerBin_spot_at (hd.atHeight 0) hC hτ N φ dir hab ha hb hs

end OracleCount.GridH1
