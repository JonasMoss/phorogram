module

public import TautString.Merge
public import Mathlib.Data.Fin.Tuple.Sort

/-! # The string exists

For distinct observations in (0,1) and 2nε ≥ 1. Among the paths that are linear between
consecutive observations and stay between the walls there, take one with the smallest integral of
the squared slope. The admissible values form a compact box, and moving one value of the minimizer
shows that the path turns up only at the upper wall and down only at the lower wall. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString

variable {n N : ℕ} {X : Fin n → ℝ} {ε : ℝ} {y V lo hi : ℕ → ℝ}

/-! ### A quadratic problem on a box -/

/-- The integral of the squared slope of the path with the value V i at y i. -/
def slopeEnergy (y : ℕ → ℝ) (N : ℕ) (V : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, (V (i+1) - V i)^2 / (y (i+1) - y i)

/-- The slope on the cell i. -/
def cellSlope (y V : ℕ → ℝ) (i : ℕ) : ℝ := (V (i+1) - V i) / (y (i+1) - y i)

theorem slopeEnergy_update (hy : StrictMono y) {i : ℕ} (hi : i+1 < N) (δ : ℝ) :
    slopeEnergy y N (Function.update V (i+1) (V (i+1) + δ)) - slopeEnergy y N V =
      δ^2 * (1/(y (i+1) - y i) + 1/(y (i+2) - y (i+1))) +
        2*δ*(cellSlope y V i - cellSlope y V (i+1)) := by
  have h1 : (y (i+1) - y i) ≠ 0 := (sub_pos.mpr (hy (Nat.lt_succ_self i))).ne'
  have h2 : (y (i+2) - y (i+1)) ≠ 0 := (sub_pos.mpr (hy (Nat.lt_succ_self (i+1)))).ne'
  unfold slopeEnergy
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (s₁ := {i, i+1}) (by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact Finset.mem_range.mpr (by omega)) fun j _ hj => ?_, Finset.sum_pair (by omega)]
  · have e1 : Function.update V (i+1) (V (i+1) + δ) i = V i :=
      Function.update_of_ne (by omega) _ _
    have e2 : Function.update V (i+1) (V (i+1) + δ) (i+1+1) = V (i+1+1) :=
      Function.update_of_ne (by omega) _ _
    rw [e1, e2, Function.update_self]
    unfold cellSlope
    simp only [show i+1+1 = i+2 from rfl]
    field_simp; ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), sub_self]

/-- The minimizer on a box turns up only at the upper bound and down only at the lower bound. -/
theorem exists_box_min (hy : StrictMono y) (h : ∀ i, lo i ≤ hi i) : ∃ V : ℕ → ℝ,
    (∀ i, V i ∈ Icc (lo i) (hi i)) ∧ ∀ i, i+1 < N →
      (cellSlope y V i < cellSlope y V (i+1) → V (i+1) = hi (i+1)) ∧
      (cellSlope y V (i+1) < cellSlope y V i → V (i+1) = lo (i+1)) := by
  have hK : IsCompact (Set.pi univ fun i => Icc (lo i) (hi i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  have hc : Continuous (slopeEnergy y N) := by unfold slopeEnergy; fun_prop
  obtain ⟨V, hV, hmin⟩ := hK.exists_isMinOn ⟨lo, fun i _ => ⟨le_rfl, h i⟩⟩ hc.continuousOn
  have hV' (i) : V i ∈ Icc (lo i) (hi i) := hV i (mem_univ i)
  refine ⟨V, hV', fun i hi' => ?_⟩
  set c := 1/(y (i+1) - y i) + 1/(y (i+2) - y (i+1)) with hcdef
  have hc0 : 0 < c := by
    have h1 := sub_pos.mpr (hy (Nat.lt_succ_self i))
    have h2 := sub_pos.mpr (hy (Nat.lt_succ_self (i+1)))
    positivity
  have key (δ : ℝ) (hδ : V (i+1) + δ ∈ Icc (lo (i+1)) (hi (i+1))) :
      0 ≤ δ^2 * c + 2*δ*(cellSlope y V i - cellSlope y V (i+1)) := by
    rw [← slopeEnergy_update hy hi']
    refine sub_nonneg.mpr (hmin fun j _ => ?_)
    rcases eq_or_ne j (i+1) with rfl | hj
    · rw [Function.update_self]; exact hδ
    · rw [Function.update_of_ne hj]; exact hV' j
  constructor
  · intro hs
    by_contra hne
    have h1 : 0 < hi (i+1) - V (i+1) := sub_pos.mpr (lt_of_le_of_ne (hV' (i+1)).2 hne)
    set g := cellSlope y V (i+1) - cellSlope y V i with hg
    have hg0 : 0 < g := sub_pos.mpr hs
    let δ := min (hi (i+1) - V (i+1)) (g/c)
    have hδ0 : 0 < δ := lt_min h1 (div_pos hg0 hc0)
    have h2 := key δ ⟨by linarith [(hV' (i+1)).1], by linarith [min_le_left (hi (i+1) - V (i+1)) (g/c)]⟩
    have h3 : δ * c ≤ g := (le_div_iff₀ hc0).mp (min_le_right _ _)
    nlinarith
  · intro hs
    by_contra hne
    have h1 : 0 < V (i+1) - lo (i+1) := sub_pos.mpr (lt_of_le_of_ne (hV' (i+1)).1 (Ne.symm hne))
    set g := cellSlope y V i - cellSlope y V (i+1) with hg
    have hg0 : 0 < g := sub_pos.mpr hs
    let δ := min (V (i+1) - lo (i+1)) (g/c)
    have hδ0 : 0 < δ := lt_min h1 (div_pos hg0 hc0)
    have h2 := key (-δ) ⟨by linarith [min_le_left (V (i+1) - lo (i+1)) (g/c)],
      by linarith [(hV' (i+1)).2]⟩
    have h3 : δ * c ≤ g := (le_div_iff₀ hc0).mp (min_le_right _ _)
    nlinarith

/-! ### The cells between the observations -/

/-- The cells between consecutive terms of y. -/
def cells (y : ℕ → ℝ) (N : ℕ) : Bins := (Finset.range N).image fun i => (y i, y (i+1))

theorem mem_cells {e : ℝ × ℝ} : e ∈ cells y N ↔ ∃ i < N, (y i, y (i+1)) = e := by simp [cells]

theorem cells_partition (hy : StrictMono y) (h0 : y 0 = 0) (h1 : y N = 1) :
    FreePartition (cells y N) := by
  classical
  refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, fun e he d hd => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_cells.mp he
    exact ⟨h0 ▸ hy.monotone (Nat.zero_le i), hy (Nat.lt_succ_self i), h1 ▸ hy.monotone hi⟩
  · obtain ⟨i, hi, rfl⟩ := mem_cells.mp he
    obtain ⟨j, hj, rfl⟩ := mem_cells.mp hd
    rcases lt_trichotomy i j with h | rfl | h
    · exact .inr (.inl (hy.monotone h))
    · exact .inl rfl
    · exact .inr (.inr (hy.monotone h))
  · have hN : 0 < N := Nat.pos_of_ne_zero fun h => by rw [h, h0] at h1; exact zero_ne_one h1
    have hex : ∃ i, x < y (i+1) := ⟨N-1, by rw [Nat.sub_add_cancel hN, h1]; exact hx.2⟩
    have h2 : x < y (Nat.find hex + 1) := Nat.find_spec hex
    have h3 : Nat.find hex ≤ N-1 := Nat.find_min' hex (by rw [Nat.sub_add_cancel hN, h1]; exact hx.2)
    refine ⟨_, mem_cells.mpr ⟨Nat.find hex, by omega, rfl⟩, ?_, h2⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h4 | h4
    · rw [h4, h0]; exact hx.1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel h4] at this; exact not_lt.mp this

/-- The slopes as a function of the cell. -/
def cellFn (y V : ℕ → ℝ) (e : ℝ × ℝ) : ℝ :=
  (Function.extend y V 0 e.2 - Function.extend y V 0 e.1) / (e.2 - e.1)

theorem cellFn_eq (hy : StrictMono y) (i : ℕ) : cellFn y V (y i, y (i+1)) = cellSlope y V i := by
  simp only [cellFn, cellSlope, hy.injective.extend_apply]

theorem path_cells (hy : StrictMono y) (h0 : y 0 = 0) (h1 : y N = 1) (hV : V 0 = 0) {i : ℕ}
    (hi : i ≤ N) : path (cells y N) (cellFn y V) (y i) = V i := by
  induction i with
  | zero => rw [h0, path_zero, hV]
  | succ i ih =>
    have h2 := hy (Nat.lt_succ_self i)
    rw [path_bin (cells_partition hy h0 h1) _ (mem_cells.mpr ⟨i, hi, rfl⟩) ⟨h2.le, le_rfl⟩,
      ih (by omega), cellFn_eq hy, cellSlope]
    have := (sub_pos.mpr h2).ne'
    simp only
    field_simp; ring

/-! ### The observations in order -/

/-- 0, the observations in the order π, 1, 2, … -/
def knot (X : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if h : i-1 < n then X (π ⟨i-1, h⟩) else (i:ℝ) - n

/-- y is 0, the observations in order, 1, 2, … -/
structure Order (X : Fin n → ℝ) (y : ℕ → ℝ) : Prop where
  mono : StrictMono y
  zero : y 0 = 0
  one : y (n+1) = 1
  sum : ∀ φ : ℝ → ℝ, ∑ i, φ (X i) = ∑ j ∈ Finset.range n, φ (y (j+1))
  obs : ∀ i, ∃ j < n, X i = y (j+1)

theorem order_sort (hX : Function.Injective X) (hX1 : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    Order X (knot X (Tuple.sort X)) := by
  let π := Tuple.sort X
  have hm : StrictMono (X ∘ π) := (Tuple.monotone_sort X).strictMono_of_injective
    (hX.comp π.injective)
  let y := knot X π
  have h1 (j) (hj : j < n) : y (j+1) = X (π ⟨j, hj⟩) := by simp [y, knot, hj]
  have h2 (i) (hi : n < i) : y i = (i:ℝ) - n := by
    simp only [y, knot, show i ≠ 0 by omega, show ¬ i-1 < n by omega, ite_false, dite_false]
  refine ⟨strictMono_nat_of_lt_succ fun i => ?_, by simp [knot],
    by change y (n+1) = 1; rw [h2 _ (by omega)]; simp, fun φ => ?_, fun i => ?_⟩
  · change y i < y (i+1)
    rcases Nat.eq_zero_or_pos i with rfl | h3
    · have : y 0 = 0 := by simp [y, knot]
      rw [this]
      rcases Nat.eq_zero_or_pos n with h4 | h4
      · rw [h2 _ (by omega), h4]; simp
      · rw [h1 0 h4]; exact (hX1 _).1
    obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    rcases lt_trichotomy (j+1) n with h4 | h4 | h4
    · rw [h1 j (by omega), h1 (j+1) h4]; exact hm (by simp)
    · rw [h1 j (by omega), h2 _ (by omega)]
      have := (hX1 (π ⟨j, by omega⟩)).2
      have h5 : ((j+1+1:ℕ):ℝ) - n = 1 := by rw [← h4]; push_cast; ring
      rw [h5]; exact this
    · rw [h2 _ h4, h2 _ (by omega)]; push_cast; linarith
  · rw [← Equiv.sum_comp π fun i => φ (X i), Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by change _ = φ (y _); rw [h1 j j.2]
  · exact ⟨π.symm i, (π.symm i).2, by change _ = y _; rw [h1 _ (π.symm i).2]; simp⟩

/-- The box: bounds for the path at the terms of y. -/
def boxLo (n : ℕ) (ε : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else if i ≤ n then i/n - ε else 1
def boxHi (n : ℕ) (ε : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else if i ≤ n then (i:ℝ)/n - 1/n + ε else 1

/-- V is in the box and turns only at its walls. -/
def InBox (n : ℕ) (ε : ℝ) (y V : ℕ → ℝ) : Prop :=
  (∀ i, V i ∈ Icc (boxLo n ε i) (boxHi n ε i)) ∧ ∀ i, i+1 < n+1 →
    (cellSlope y V i < cellSlope y V (i+1) → V (i+1) = boxHi n ε (i+1)) ∧
    (cellSlope y V (i+1) < cellSlope y V i → V (i+1) = boxLo n ε (i+1))

theorem exists_inBox (hy : StrictMono y) (hε : 1/n ≤ 2*ε) : ∃ V, InBox n ε y V :=
  exists_box_min (N := n+1) hy fun i => by
    simp only [boxLo, boxHi]; split_ifs <;> linarith

/-- The path through the points (y i, V i) is a string, after merging bins with equal slopes. -/
theorem InBox.string (hV : InBox n ε y V) (hO : Order X y) (hn : 0 < n) (hε : 1/n ≤ 2*ε) :
    ∃ B v, IsString X ε B v ∧ stepFn B v = stepFn (cells y (n+1)) (cellFn y V) ∧
      ∀ i ≤ n+1, path B v (y i) = V i := by
  classical
  obtain ⟨hy, hy0, hy1, hsum, -⟩ := hO
  obtain ⟨hV, hturn⟩ := hV
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1n : 0 < 1/(n:ℝ) := by positivity
  have hcount (r : ℕ) (hr : r ≤ n) (p : ℕ → Prop) (hp : ∀ j < n, p j ↔ j < r) :
      ∑ j ∈ Finset.range n, (if p j then (1:ℝ) else 0) = r := by
    rw [Finset.sum_congr rfl fun j hj => by rw [if_congr (hp j (Finset.mem_range.mp hj)) rfl rfl],
      Finset.sum_boole, show (Finset.range n).filter (· < r) = Finset.range r by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  -- the walls at and between the observations
  have hlo (x : ℝ) (r : ℕ) (hr : r ≤ n) (h : ∀ j < n, y (j+1) < x ↔ j < r) : loCdf X x = r/n := by
    rw [loCdf, hsum fun z => if z < x then 1 else 0, hcount r hr _ h]
  have hup (x : ℝ) (r : ℕ) (hr : r ≤ n) (h : ∀ j < n, y (j+1) ≤ x ↔ j < r) : upCdf X x = r/n := by
    rw [upCdf, hsum fun z => if z ≤ x then 1 else 0, hcount r hr _ h]
  have hloy (i) (hi : i < n) : loCdf X (y (i+1)) = i/n :=
    hlo _ _ hi.le fun j _ => by rw [hy.lt_iff_lt]; omega
  have hupy (i) (hi : i < n) : upCdf X (y (i+1)) = i/n + 1/n := by
    rw [hup _ (i+1) hi fun j _ => by rw [hy.le_iff_le]; omega]; push_cast; ring
  have hin (i) (hi : i ≤ n) (x) (hx : x ∈ Ioo (y i) (y (i+1))) : loCdf X x = i/n ∧ upCdf X x = i/n := by
    constructor
    · refine hlo _ _ hi fun j _ => ⟨fun h => ?_, fun h => (hy.monotone (by omega)).trans_lt hx.1⟩
      have := hy.lt_iff_lt.mp (h.trans hx.2); omega
    · refine hup _ _ hi fun j _ => ⟨fun h => ?_, fun h => ((hy.monotone (by omega)).trans_lt hx.1).le⟩
      have := hy.lt_iff_lt.mp (h.trans_lt hx.2); omega
  have hV0 : V 0 = 0 := by
    have := hV 0; simp only [boxLo, boxHi, ite_true] at this; exact le_antisymm this.2 this.1
  have hV1 : V (n+1) = 1 := by
    have := hV (n+1)
    simp only [boxLo, boxHi, Nat.succ_ne_zero, show ¬ n+1 ≤ n by omega, ite_false] at this
    exact le_antisymm this.2 this.1
  have hVi (i) (hi' : i < n) : V (i+1) ∈ Icc ((i:ℝ)/n + 1/n - ε) (i/n + ε) := by
    have := hV (i+1)
    simp only [boxLo, boxHi, Nat.succ_ne_zero, show i+1 ≤ n by omega, ite_false, ite_true] at this
    rw [show (i:ℝ)/n + 1/n = ((i+1:ℕ):ℝ)/n by push_cast; ring,
      show (i:ℝ)/n + ε = ((i+1:ℕ):ℝ)/n - 1/n + ε by push_cast; ring]
    exact this
  have hP := cells_partition hy hy0 hy1
  have hpath {i : ℕ} (hi : i ≤ n+1) := path_cells (V := V) hy hy0 hy1 hV0 hi
  set B₀ := cells y (n+1) with hB₀
  set v₀ := cellFn y V with hv₀
  -- the turns
  have ht : ∀ e ∈ B₀, ∀ e' ∈ B₀, e.2 = e'.1 →
      (v₀ e < v₀ e' → path B₀ v₀ e.2 = loCdf X e.2 + ε) ∧
      (v₀ e' < v₀ e → path B₀ v₀ e.2 = upCdf X e.2 - ε) := by
    intro e he e' he' hee
    obtain ⟨i, hi1, rfl⟩ := mem_cells.mp he
    obtain ⟨j, hj1, rfl⟩ := mem_cells.mp he'
    have hij : i+1 = j := hy.injective hee
    subst hij
    have hi2 : i < n := by omega
    rw [hv₀, cellFn_eq hy, cellFn_eq hy]
    simp only
    rw [hpath hi1, hloy i hi2, hupy i hi2]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(hturn i hj1).1 h]
      simp only [boxHi, Nat.succ_ne_zero, show i+1 ≤ n by omega, ite_false, ite_true]
      push_cast; ring
    · rw [(hturn i hj1).2 h]
      simp only [boxLo, Nat.succ_ne_zero, show i+1 ≤ n by omega, ite_false, ite_true]
      push_cast; ring
  -- the walls
  have hwall : ∀ x ∈ Ioo (0:ℝ) 1, upCdf X x - ε ≤ path B₀ v₀ x ∧ path B₀ v₀ x ≤ loCdf X x + ε := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := hP.covers x ⟨hx.1.le, hx.2⟩
    obtain ⟨i, hi1, rfl⟩ := mem_cells.mp he
    rcases hxe.1.eq_or_lt with h2 | h2
    · simp only at h2
      obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by
        have : i ≠ 0 := fun h => by rw [h, hy0] at h2; linarith [hx.1]
        omega⟩
      have hj : j < n := by omega
      rw [← h2, hpath (by omega), hloy j hj, hupy j hj]
      have := hVi j hj
      constructor <;> linarith [this.1, this.2]
    · have hi2 : i ≤ n := by omega
      obtain ⟨h3, h4⟩ := hin i hi2 x ⟨h2, hxe.2⟩
      rw [h3, h4, path_bin hP v₀ he (x := x) ⟨hxe.1, hxe.2.le⟩]
      simp only
      rw [hpath (by omega), hv₀, cellFn_eq hy, cellSlope]
      have hl : 0 < y (i+1) - y i := sub_pos.mpr (hy (Nat.lt_succ_self i))
      -- both end values are in the interval
      have a1 : V i ∈ Icc ((i:ℝ)/n - ε) (i/n + ε) := by
        rcases Nat.eq_zero_or_pos i with rfl | h5
        · rw [hV0]; constructor <;> simp <;> linarith
        · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
          have := hVi j (by omega)
          push_cast; rw [add_div]
          constructor <;> linarith [this.1, this.2]
      have a2 : V (i+1) ∈ Icc ((i:ℝ)/n - ε) (i/n + ε) := by
        rcases hi2.eq_or_lt with rfl | h5
        · rw [hV1, div_self hn'.ne']; constructor <;> linarith
        · have := hVi i h5
          constructor <;> linarith [this.1, this.2]
      set θ := (x - y i)/(y (i+1) - y i) with hθ
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hl.le
      have hθ1 : θ ≤ 1 := (div_le_one hl).mpr (by linarith [hxe.2])
      rw [show V i + (V (i+1) - V i)/(y (i+1) - y i) * (x - y i) = (1-θ) * V i + θ * V (i+1) by
        rw [hθ]; field_simp; ring]
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
  obtain ⟨C, u, h1, h2, h3⟩ := merge_all hP (up := fun x => path B₀ v₀ x = loCdf X x + ε)
    (lo := fun x => path B₀ v₀ x = upCdf X x - ε) ht
  have h4 : path C u = path B₀ v₀ := by funext x; rw [path, path, h2]
  refine ⟨C, u, ⟨h1, ?_, fun x hx => ?_, fun x hx => ?_, fun e he e' he' hee => ?_⟩, h2,
    fun i hi => by rw [h4, hpath hi]⟩
  · rw [h4, ← hy1, hpath le_rfl, hV1, hy1]
  · rw [h4]; exact (hwall x hx).1
  · rw [h4]; exact (hwall x hx).2
  · rw [h4]; exact h3 e he e' he' hee

/-- **The string exists**, for distinct observations in (0,1) and ε ≥ 1/(2n). -/
theorem string_exists' (hn : 0 < n) (hX : Function.Injective X) (hX1 : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hε : 1/n ≤ 2*ε) : ∃ B v, IsString X ε B v := by
  have hO := order_sort hX hX1
  obtain ⟨V, hV⟩ := exists_inBox hO.mono hε
  obtain ⟨B, v, h, -⟩ := hV.string hO hn hε
  exact ⟨B, v, h⟩

/-- **Target (A), existence.** For distinct observations in (0,1) and ε > 1/n there is a string. -/
theorem string_exists (hn : 0 < n) (hX : Function.Injective X) (hX1 : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hε : 1/n < ε) : ∃ B v, IsString X ε B v :=
  string_exists' hn hX hX1 (by
    have : (0:ℝ) < 1/n := by positivity
    linarith)

end OracleCount.TautString
