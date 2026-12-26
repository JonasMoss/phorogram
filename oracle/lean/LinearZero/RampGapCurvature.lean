module

public import LinearZero.RampGapMove
public import LinearZero.RampForce

/-!
# A bound for symmetric second differences

Transport from a single minimizing placement in two opposite directions.
All forces at unobserved inner knots vanish. Thus the two linear terms
cancel even when the increasing extensions between observations are unrelated.
-/

open Set
noncomputable section
@[expose] public section
namespace LinearZero.GapMove
open FreeCuts Rigid

variable {n : ℕ} {X Y Z : Fin n → ℝ} {P Q R : List Knot} {f g : ℝ → ℝ} {s : ℝ}

/-- Sum of forces against a displacement function on the observations. -/
def work (n : ℕ) (g : ℝ → ℝ) : List Knot → ℝ
  | a :: b :: c :: v => force ramp n a b c * g b.1 + work n g (b :: c :: v)
  | _ => 0

/-- Only knots on the sample may have a nonzero force. This property
does not impose a sign on the force at a splice. -/
def StationaryOff (X : Fin n → ℝ) (P : List Knot) : Prop :=
  ∀ u a b c v, P = u ++ a :: b :: c :: v → (∀ i, X i ≠ b.1) →
    force ramp n a b c = 0

theorem stationaryOff (hn : 0 < n) (h : IsOptimal ramp X P) : StationaryOff X P := by
  rintro u a b c v rfl hfree
  have hmem := inner_mem h.1
  exact force_zero ramp_density hn h
    (ramp_continuousOn.continuousAt (Icc_mem_nhds hmem.1 hmem.2)) hfree

private theorem variation_tail (hf : Move X Y s f) (hg : ∀ i, g (X i) = Y i - X i)
    (a b : Knot) (v : List Knot) (hc : StationaryOff X (a :: b :: v))
    (hl : (a :: b :: v).getLast? = some (1,n)) :
    variation n f (a :: b :: v) =
      edge ramp n a b a.1 * (f a.1-a.1) + work n g (a :: b :: v) := by
  induction v generalizing a b with
  | nil =>
    have hb : b = (1,n) := by simpa using hl
    simp [hb,variation,linear,work,hf.one]
  | cons c v ih =>
    have hc' : StationaryOff X (b :: c :: v) := by
      intro u x y z t h
      exact hc (a :: u) x y z t (by rw [h]; rfl)
    have e : force ramp n a b c * g b.1 = force ramp n a b c * (f b.1-b.1) := by
      by_cases hb : ∃ i, X i = b.1
      · obtain ⟨i,hi⟩ := hb
        rw [← hi, hg i, hf.samples]
      · rw [hc [] a b c v rfl (not_exists.mp hb),zero_mul,zero_mul]
    rw [variation, ih b c hc' (by simpa using hl), work, e, linear, force]
    ring

/-- Only the values of `g` at observations enter the first variation. -/
theorem variation_eq (h : IsPartition X P) (hc : StationaryOff X P)
    (hf : Move X Y s f) (hg : ∀ i, g (X i) = Y i - X i) :
    variation n f P = work n g P := by
  match P with
  | [] | [_] => rfl
  | a :: b :: v =>
    have ha : a = (0,0) := by simpa using h.first
    rw [variation_tail hf hg a b v hc h.last]
    simp [ha,hf.zero]

/-- A quadratic upper model from any feasible, low-loss placement
stationary away from the observations. -/
theorem quadratic (hn : 0 < n) (h : IsPartition X P) (hl : loss ramp n P ≤ 0)
    (hc : StationaryOff X P) (h' : IsOptimal ramp Y Q)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hy : ∀ i, Y i ∈ Ioo (0:ℝ) 1)
    (ord : ∀ i j, X i < X j ↔ Y i < Y j) (hs : ∀ i, |Y i - X i| ≤ s)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) (hg : ∀ i, g (X i) = Y i - X i) :
    loss ramp n Q ≤ loss ramp n P + work n g P + 4096*(n:ℝ)^5*s^2 := by
  obtain ⟨f,hf⟩ := exists_move hn hx hy ord hs
  rw [← variation_eq h hc hf hg]
  exact (h'.2 _ (hf.partition h)).trans (move_bounds hn h hl hf hsmall).1

theorem work_smul (n : ℕ) (s : ℝ) (g : ℝ → ℝ) (P : List Knot) :
    work n (fun t => s*g t) P = s * work n g P := by
  induction P with
  | nil => simp [work]
  | cons a P ih =>
    match P with
    | [] | [_] => simp [work]
    | b :: c :: v =>
      rw [work,work,ih]
      ring

/-- Symmetric second differences along any direction, including one
labelled observation. The two side samples must have the same ordering
as the centre. Minimizers need not be unique. -/
theorem curvature (hn : 0 < n) (h : IsOptimal ramp X P)
    (hplus : IsOptimal ramp Y Q) (hminus : IsOptimal ramp Z R)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hy : ∀ i, Y i ∈ Ioo (0:ℝ) 1)
    (hz : ∀ i, Z i ∈ Ioo (0:ℝ) 1)
    (oy : ∀ i j, X i < X j ↔ Y i < Y j) (oz : ∀ i j, X i < X j ↔ Z i < Z j)
    (hs : ∀ i, |Y i - X i| ≤ s) (mid : ∀ i, Y i + Z i = 2*X i)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) :
    loss ramp n Q + loss ramp n R - 2*loss ramp n P ≤ 2*(4096*(n:ℝ)^5)*s^2 := by
  obtain ⟨f,hf⟩ := exists_move hn hx hy oy hs
  let g (t : ℝ) := f t - t
  have hp : ∀ i, g (X i) = Y i - X i := fun i => by simp [g,hf.samples]
  have hm : ∀ i, -1 * g (X i) = Z i - X i := fun i => by linarith [hp i,mid i]
  have sz : ∀ i, |Z i - X i| ≤ s := fun i => by
    rw [show Z i - X i = X i - Y i by linarith [mid i], abs_sub_comm]
    exact hs i
  have hc := stationaryOff hn h
  have hl : loss ramp n P ≤ 0 := by linarith [uniform_bound hn h]
  have up := quadratic hn h.1 hl hc hplus hx hy oy hs hsmall hp
  have um := quadratic (g := fun t => -1*g t) hn h.1 hl hc hminus hx hz oz sz hsmall hm
  rw [work_smul] at um
  linarith

end LinearZero.GapMove

