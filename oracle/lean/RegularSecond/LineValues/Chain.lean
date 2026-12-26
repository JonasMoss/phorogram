module

public import RegularSecond.LineValues.Low

/-! # The sequence of stages

The function g of a state is constant on [-1,ρ], and all later increments live on [0,ρ/2]. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineValues

variable {g g' : ℝ → ℝ} {c : ℝ}

/-- The start. -/
structure Base (g g' : ℝ → ℝ) (c : ℝ) : Prop where
  smooth : Smooth g g'
  energy : 0 < ∫ x, g' x ^ 2
  flat : ∀ x ∈ Icc (-1:ℝ) 1, g x = c
  pos : 0 < c

/-- What is known after some stages. -/
structure State (c : ℝ) where
  g : ℝ → ℝ
  g' : ℝ → ℝ
  ρ : ℝ
  tol : ℝ
  smooth : Smooth g g'
  energy : 0 < ∫ x, g' x ^ 2
  flat : ∀ x ∈ Icc (-1:ℝ) ρ, g x = c
  ρ0 : 0 < ρ
  ρ1 : ρ ≤ 1
  tol0 : 0 < tol
  tol1 : tol ≤ 1 / 4

/-- What a stage adds. -/
structure Link (P : (ℝ → ℝ → ℝ) → ℝ → ℕ → Prop) (s t : State c) (r r' : ℝ → ℝ) (p : ℝ) (N n : ℕ) :
    Prop where
  stage : Stage (∫ x, s.g' x ^ 2) s.ρ s.tol r r' p N n
  prop : P (fun h a => rough s.g n h a + bias r h a) s.tol N
  next : t.g = fun x => s.g x + r x
  next' : t.g' = fun x => s.g' x + r' x
  nextρ : t.ρ = p / 2
  half : t.tol ≤ s.tol / 2
  tiny : t.tol ≤ s.tol * scale N / 4

theorem scale_pos {N : ℕ} (hN : 2 ≤ N) : 0 < scale N := by
  have h1 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have := log_pos (by linarith : (1:ℝ) < N)
  unfold scale; positivity

theorem Smooth.add {u u' v v' : ℝ → ℝ} (H : Smooth u u') (K : Smooth v v') :
    Smooth (fun x => u x + v x) fun x => u' x + v' x := by
  obtain ⟨L, hL0, hL⟩ := H.lip
  obtain ⟨M, hM0, hM⟩ := K.lip
  obtain ⟨R, hR0, hR⟩ := H.supp
  obtain ⟨S, hS0, hS⟩ := K.supp
  refine ⟨fun x => (H.deriv x).add (K.deriv x), ⟨L + M, by positivity, fun x y => ?_⟩, R + S,
    by positivity, fun x hx => ?_⟩
  · rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hL x y) (hM x y))
  · rw [hR x (by linarith), hS x (by linarith), add_zero]

/-- The slope of a state vanishes where the next increments live. -/
theorem State.flat' (s : State c) {x : ℝ} (hx : x ∈ Icc (-(1 / 2)) (s.ρ / 2)) : s.g' x = 0 := by
  have := s.ρ0
  refine (s.smooth.deriv x).unique ((hasDerivAt_const x c).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < x by linarith [hx.1]) (show x < s.ρ by linarith [hx.2])]
    with y hy using s.flat y ⟨hy.1.le, hy.2.le⟩

variable {B ρ δ p : ℝ} {r r' : ℝ → ℝ} {N n : ℕ}

theorem Stage.supp' (S : Stage B ρ δ r r' p N n) : ∀ x ∉ Icc p (ρ / 2), r' x = 0 :=
  deriv_zero S.smooth.deriv S.supp

theorem State.disjoint (s : State c) (S : Stage B s.ρ δ r r' p N n) (x : ℝ) : s.g' x * r' x = 0 := by
  by_cases hx : x ∈ Icc p (s.ρ / 2)
  · rw [s.flat' ⟨by linarith [S.p0, hx.1], hx.2⟩, zero_mul]
  · rw [S.supp' x hx, mul_zero]

/-- The energy adds up. -/
theorem State.energy_add (s : State c) (S : Stage B s.ρ δ r r' p N n) :
    ∫ x, (s.g' x + r' x) ^ 2 = (∫ x, s.g' x ^ 2) + ∫ x, r' x ^ 2 := by
  obtain ⟨R, _, h1⟩ := s.smooth.supp
  obtain ⟨R', _, h2⟩ := S.smooth.supp
  rw [← integral_add (memLp_of_supp s.smooth.cont' h1).integrable_sq
    (memLp_of_supp S.smooth.cont' h2).integrable_sq]
  congr 1; ext x
  linear_combination 2 * s.disjoint S x

theorem State.next (s : State c) {P : (ℝ → ℝ → ℝ) → ℝ → ℕ → Prop}
    (hP : ∃ (r r' : ℝ → ℝ) (p : ℝ) (N n : ℕ), Stage (∫ x, s.g' x ^ 2) s.ρ s.tol r r' p N n ∧
      P (fun h a => rough s.g n h a + bias r h a) s.tol N) :
    ∃ (t : State c) (r r' : ℝ → ℝ) (p : ℝ) (N n : ℕ), Link P s t r r' p N n := by
  obtain ⟨r, r', p, N, n, S, hk⟩ := hP
  have hs := scale_pos S.two
  have h0 := s.tol0
  have p0 := S.p0
  have pρ := S.pρ
  refine ⟨⟨fun x => s.g x + r x, fun x => s.g' x + r' x, p / 2, min (s.tol / 2) (s.tol * scale N / 4),
    s.smooth.add S.smooth, ?_, fun x hx => ?_, by positivity, by linarith [s.ρ1], by positivity,
    (min_le_left _ _).trans (by linarith [s.tol1])⟩, r, r', p, N, n, S, hk, rfl, rfl, rfl,
    min_le_left _ _, min_le_right _ _⟩
  · rw [s.energy_add S]
    exact add_pos_of_pos_of_nonneg s.energy (integral_nonneg fun _ => sq_nonneg _)
  · rw [s.flat x ⟨hx.1, by linarith [hx.2, s.ρ0]⟩, S.supp x fun hc => by linarith [hc.1, hx.2], add_zero]

/-- Low at even stages and High at odd ones. -/
def Kind (i : ℕ) : (ℝ → ℝ → ℝ) → ℝ → ℕ → Prop := if Even i then Low else High

/-- All stages. -/
structure Chain (c : ℝ) (s : ℕ → State c) (r r' : ℕ → ℝ → ℝ) (p : ℕ → ℝ) (N n : ℕ → ℕ) : Prop where
  link : ∀ i, Link (Kind i) (s i) (s (i + 1)) (r i) (r' i) (p i) (N i) (n i)

theorem exists_chain (H : Base g g' c) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 4) :
    ∃ (s : ℕ → State c) (r r' : ℕ → ℝ → ℝ) (p : ℕ → ℝ) (N n : ℕ → ℕ), Chain c s r r' p N n ∧
      (s 0).g = g ∧ (s 0).g' = g' ∧ (s 0).tol = τ := by
  have st (i : ℕ) (s : State c) : ∃ (t : State c) (r r' : ℝ → ℝ) (p : ℝ) (N n : ℕ),
      Link (Kind i) s t r r' p N n := by
    refine s.next ?_
    unfold Kind
    split_ifs
    · exact low_stage s.smooth s.energy s.tol0 s.ρ0 s.ρ1
    · exact high_stage s.smooth s.energy s.tol0 s.ρ0
  choose t r r' p N n h using st
  let s : ℕ → State c := fun i => Nat.rec ⟨g, g', 1, τ, H.smooth, H.energy, H.flat, one_pos, le_rfl,
    h0, h1⟩ (fun i s => t i s) i
  exact ⟨s, fun i => r i (s i), fun i => r' i (s i), fun i => p i (s i), fun i => N i (s i),
    fun i => n i (s i), ⟨fun i => h i (s i)⟩, rfl, rfl, rfl⟩

end OracleCount.RegularSecond.LineValues
