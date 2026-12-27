module

public import LinearZero.RampExpectedRead

/-!
# Expected work of rational loss queries

Each rational query passed to the solver has a common denominator with
at most 2b+1 bits. We charge the actual query arguments at each reached
round. A price can be the encoded length, a count of operations in a
particular routine, or a bound on the full work of an implementation.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section
@[expose] public section
namespace LinearZero.Adaptive
open GapIntegral FreeCuts

variable {n : ℕ} {S : Solver n} {X : Fin n → ℝ} {p : ℝ → ℝ} {M : ℝ}
  {Y : Fin n → ℚ} {j b D : ℕ}

/-- Parameters on which we require a bound for a loss call. -/
structure Query (Y : Fin n → ℚ) (D : ℕ) : Prop where
  pos : 0 < D
  grid : ∀ i, (Y i).den ∣ D
  inside : ∀ i, Y i ∈ Ioo (0:ℚ) 1
  inj : Function.Injective Y

theorem Query.num_den (h : Query Y D) (i : Fin n) :
    (Y i).num.natAbs.size ≤ D.size ∧ (Y i).den.size ≤ D.size := by
  have hden := Nat.le_of_dvd h.pos (h.grid i)
  have hnum : (Y i).num.natAbs ≤ (Y i).den := by
    have hq : |Y i| ≤ 1 := by rw [abs_of_pos (h.inside i).1]; exact (h.inside i).2.le
    conv_lhs at hq => rw [← (Y i).num_div_den]
    rw [abs_div, abs_of_pos (by positivity : (0:ℚ) < (Y i).den),
      div_le_iff₀ (by positivity), one_mul, ← Int.cast_abs] at hq
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact_mod_cast hq
  exact ⟨Nat.size_le_size (hnum.trans hden),Nat.size_le_size hden⟩

private theorem den_of_mul {x : ℚ} (hd : 0 < D) (h : ∃ z : ℤ, x * D = z) : x.den ∣ D := by
  obtain ⟨z,hz⟩ := h
  have he : x = Rat.divInt z D := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by positivity)]
    exact hz
  rw [he]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z D)

theorem query (hn : 0 < n) (h : spaced (sample X j) (stepQ n j)) (i : Fin n)
    {t : ℚ} (ht : t = 0 ∨ t = stepQ n j ∨ t = -stepQ n j) :
    Query (shift (sample X j) i t) (denom n j) := by
  have hs : 0 < (stepQ n j : ℝ) := (step_real hn j).symm ▸ probe_pos hn (forceScale_pos hn) j
  have room : Room (Scan.Q.real (sample X j)) (stepQ n j) := by
    unfold spaced at h
    unfold Room Scan.Q.real
    exact_mod_cast h
  have le : |(t:ℝ)| ≤ (stepQ n j:ℝ) := by
    rcases ht with rfl|rfl|rfl <;> simp [hs.le, abs_of_pos hs]
  obtain ⟨hi,hj,_⟩ := shifted room hs i le
  rw [← real_shift] at hi hj
  refine ⟨denom_pos hn _, fun k => den_of_mul (denom_pos hn _) (query_grid hn _ i ht k),?_,?_⟩
  · intro k
    specialize hi k
    simp only [Scan.Q.real, mem_Ioo] at hi
    exact_mod_cast hi
  intro k l eq
  exact hj (congrArg (fun q : ℚ => (q:ℝ)) eq)

theorem centre_query (hn : 0 < n) (h : spaced (sample X j) (stepQ n j)) :
    Query (sample X j) (denom n j) := by
  simpa [shift] using query hn h ⟨0,hn⟩ (.inl rfl)

theorem denom_size (hn : 0 < n) (j : ℕ) : (denom n j).size ≤ 2*bits n j+1 := by
  rw [← Nat.size_pow]
  exact Nat.size_le_size (denom_le hn j)

/-- A complete batch. Sharing the value at the centre leaves just two
shifted queries per coordinate. The spacing check suppresses all calls. -/
def batch (price : ℕ → (Fin n → ℚ) → ℕ) (X : Fin n → ℝ) (j : ℕ) : ℕ :=
  let Y := sample X j
  let f := price (bits n j)
  let s := stepQ n j
  if spaced Y s then f Y + ∑ i, (f (shift Y i s) + f (shift Y i (-s))) else 0

theorem batch_le (hn : 0 < n) (price : ℕ → (Fin n → ℚ) → ℕ) {B : ℕ}
    (h : ∀ Y, Query Y (denom n j) → price (bits n j) Y ≤ B) :
    batch price X j ≤ (2*n+1)*B := by
  simp only [batch]
  split
  next hs =>
    have ht := h _ (centre_query hn hs)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      fun i _ => Nat.add_le_add (h _ (query hn hs i (.inr (.inl rfl))))
        (h _ (query hn hs i (.inr (.inr rfl))))
    refine (Nat.add_le_add ht hsum).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  exact Nat.zero_le _

/-- Sum of prices for all complete batches up to and including acceptance.
Infinite runs are allowed and charged in the extended nonnegative reals. -/
def totalPrice (S : Solver n) (price : ℕ → (Fin n → ℚ) → ℕ) (X : Fin n → ℝ) : ℝ≥0∞ :=
  spent S (fun j => ↑(batch price X j)) X

theorem measurable_totalPrice (S : Solver n) (price : ℕ → (Fin n → ℚ) → ℕ) :
    Measurable (totalPrice S price) := by
  have hm (j : ℕ) : Measurable (fun X : Fin n → ℝ => (batch price X j : ℝ≥0∞)) := by
    let f := price (bits n j)
    let s := stepQ n j
    let cost : (Fin n → ℕ) → ℝ≥0∞ := fun w =>
      let Y := centre (bits n j) w
      ↑(if spaced Y s then f Y + ∑ i, (f (shift Y i s) + f (shift Y i (-s))) else 0 : ℕ)
    have md : Measurable (fun X : Fin n → ℝ => digits X (bits n j)) :=
      Measurable.of_eval fun i => ((measurable_pi_apply i).mul_const _).nat_floor
    exact (measurable_of_countable cost).comp md
  have h : Measurable (fun X => (batch price X 0:ℝ≥0∞) + ∑' j : ℕ,
      (reached S (j+1)).indicator (fun Z => (batch price Z (j+1):ℝ≥0∞)) X) :=
    (hm 0).add (Measurable.tsum fun j => (hm (j+1)).indicator (measurable_reached S (j+1)))
  convert h using 1
  funext X
  unfold totalPrice spent charges
  congr 1

theorem totalPrice_le (hn : 0 < n) (price : ℕ → (Fin n → ℚ) → ℕ) (B : ℕ → ℕ)
    (h : ∀ j Y, Query Y (denom n j) → price (bits n j) Y ≤ B j) :
    totalPrice S price X ≤ spent S (fun j => ↑((2*n+1)*B j)) X := by
  have hb (j : ℕ) : batch price X j ≤ (2*n+1)*B j := batch_le hn price (h j)
  unfold totalPrice spent charges
  apply add_le_add (Nat.cast_le.mpr (hb 0))
  refine tsum_le_tsum fun j => ?_
  by_cases hx : X ∈ reached S (j+1)
  · simp only [indicator_of_mem hx]
    exact Nat.cast_le.mpr (hb _)
  simp [hx]

/-- A polynomial price per query, in the sample size, requested precision
and denominator bit length. Only distinct, interior queries need a bound. -/
def PriceBound (price : ℕ → (Fin n → ℚ) → ℕ) (C d : ℕ) : Prop :=
  ∀ b Y D, Query Y D → price b Y ≤ C * (n + b + D.size + 1)^d

def base (n : ℕ) := n + bits n 0 + 2
def factor (n C d : ℕ) := (2*n+1)*C*3^d

private theorem size_le (hn : 0 < n) (j : ℕ) :
    n + bits n j + (denom n j).size + 1 ≤ 3 * (base n + j) := by
  have h := denom_size hn j
  unfold base
  unfold bits at *
  omega

/-- Transfer a bound on individual rational calls to expected cost on
random real input. No uniformity of the call price over samples is needed. -/
theorem expected_price (hn : 0 < n) (hS : Sound S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) {J : ℕ} (hJ : 2*n*M ≤ (2:ℝ)^J)
    {price : ℕ → (Fin n → ℚ) → ℕ} {C d : ℕ} (h : PriceBound price C d) :
    (∫⁻ X, totalPrice S price X ∂sampleLaw p n) ≤
      ENNReal.ofReal ((factor n C d:ℝ) * (base n + 1 + (J:ℝ))^d * (1+J+moment d)) := by
  let B := fun j => C * (3*(base n+j))^d
  let F := (factor n C d:ℝ)
  let A := (base n:ℝ) + 1
  have hA : 1 ≤ A := by unfold A; simp
  have hF : 0 ≤ F := by unfold F; positivity
  have eq (j : ℕ) : (↑((2*n+1)*B j) : ℝ≥0∞) =
      ENNReal.ofReal (F * ((base n:ℝ)+j)^d) := by
    unfold B F factor
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rw [mul_pow]
    ring_nf
  have maj (X : Fin n → ℝ) := totalPrice_le (X := X) (S := S) hn price B (fun j Y hY =>
    (h _ _ _ hY).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (size_le hn j) _)))
  refine (lintegral_mono maj).trans ?_
  have t := expected_spent hn hS hp hM hden hJ hF hA d (fun j => ↑((2*n+1)*B j))
    (fun j => by rw [eq]; unfold A; push_cast; exact le_of_eq (by ring_nf))
  apply t.trans
  rw [eq, Nat.cast_zero, add_zero, ← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (by positivity) (add_nonneg (by positivity) (show 0 ≤ moment d from
      tsum_nonneg fun _ => by positivity)))]
  apply ENNReal.ofReal_le_ofReal
  change F * (base n:ℝ)^d + _ ≤ F * (A+J)^d * _
  calc
    _ ≤ F * (A+J)^d + F * (A+J)^d * (J + moment d) := by
      gcongr
      unfold A
      linarith [Nat.cast_nonneg (α := ℝ) J]
    _ = _ := by ring

end LinearZero.Adaptive
